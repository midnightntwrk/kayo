#![forbid(unsafe_code)]
//! Static `linear`/`affine` type checker for `fn`, `rule`, `test`, and `compose`.

use crate::lang::ast::{
    BinOp, BitField, Expr, FieldDecl, FieldPat, GenericParam, HookBind, Linearity, Param, Pat, StructDecl,
    TypeExpr, VariantKind,
};
use crate::lang::instantiate::{MAX_INSTANCES, visit_named};
use crate::lang::resolve::{Declarations, substitute, unknown_type};
use crate::lang::span::{LangError, Span};
use crate::lang::typed_ir::{Ty, machine_repr_name, pool_repr_name};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// Compute the effective linearity of a [`TypeExpr`] from declared `linear struct` / `affine struct`
/// declarations.
#[must_use]
pub fn type_linearity(ty: &TypeExpr, struct_lin: &BTreeMap<String, Linearity>) -> Linearity {
    match ty {
        TypeExpr::Named(name, args) => {
            let own = struct_lin.get(name).copied().unwrap_or(Linearity::Copyable);
            args.iter().fold(own, |acc, a| {
                max_linearity(acc, type_linearity(a, struct_lin))
            })
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => type_linearity(t, struct_lin),
        TypeExpr::Map(a, b) | TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) => {
            max_linearity(type_linearity(a, struct_lin), type_linearity(b, struct_lin))
        }
        // `Trace<M>` is a read-only historical log that cannot be destructured to consume a
        // linear tape; extracting linear fields from `t.last.tapes` is already blocked by
        // `linear-field-borrow`.
        TypeExpr::Trace(_)
        | TypeExpr::ConstNat(_)
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::I64
        | TypeExpr::Int
        | TypeExpr::Unit
        | TypeExpr::Str
        | TypeExpr::Bytes => Linearity::Copyable,
    }
}

pub(super) const fn max_linearity(a: Linearity, b: Linearity) -> Linearity {
    match (a, b) {
        (Linearity::Linear, _) | (_, Linearity::Linear) => Linearity::Linear,
        (Linearity::Affine, _) | (_, Linearity::Affine) => Linearity::Affine,
        (Linearity::Copyable, Linearity::Copyable) => Linearity::Copyable,
    }
}

/// Propagate field linearity into a fixed-point `struct_linearity` table (a struct containing a
/// `linear` field is itself `Linear`, etc.).
#[must_use]
pub fn compute_struct_linearities(structs: &[StructDecl]) -> BTreeMap<String, Linearity> {
    data_linearities(structs, &Declarations::default())
}

pub(crate) fn data_linearities(
    structs: &[StructDecl],
    decls: &Declarations<'_>,
) -> BTreeMap<String, Linearity> {
    let mut map: BTreeMap<String, Linearity> = structs
        .iter()
        .map(|s| (s.name.clone(), s.linearity))
        .collect();
    loop {
        let mut changed = false;
        for s in structs {
            let mut lin = map.get(&s.name).copied().unwrap_or(Linearity::Copyable);
            for f in &s.fields {
                lin = max_linearity(lin, type_linearity(&f.ty, &map));
            }
            if map.get(&s.name).copied() != Some(lin) {
                map.insert(s.name.clone(), lin);
                changed = true;
            }
        }
        for (&name, variants) in &decls.variants {
            let mut lin = map.get(name).copied().unwrap_or(Linearity::Copyable);
            let mut add = |t: &TypeExpr| lin = max_linearity(lin, type_linearity(t, &map));
            for v in *variants {
                match &v.kind {
                    VariantKind::Unit => {}
                    VariantKind::Tuple(ts) => ts.iter().for_each(&mut add),
                    VariantKind::Struct(fs) => fs.iter().for_each(|f| add(&f.ty)),
                }
            }
            if map.get(name).copied() != Some(lin) {
                map.insert(name.to_owned(), lin);
                changed = true;
            }
        }
        for (&(mname, _), tape_ty) in &decls.tapes {
            let prev = map.get(mname).copied().unwrap_or(Linearity::Copyable);
            let lin = max_linearity(prev, type_linearity(tape_ty, &map));
            if lin != prev {
                map.insert(mname.to_owned(), lin);
                changed = true;
            }
        }
        for &mname in &decls.machines {
            let lin = map.get(mname).copied().unwrap_or(Linearity::Copyable);
            for derived in [machine_repr_name(mname), pool_repr_name(mname)] {
                let dprev = map.get(&derived).copied().unwrap_or(Linearity::Copyable);
                let dlin = max_linearity(dprev, lin);
                if dlin != dprev {
                    map.insert(derived, dlin);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    map
}

/// Refuse a `Pool<M>` whose members carry a resource: a pool prunes terminal members and copies
/// members into `Pool::entries`, so a member must be copyable.
///
/// # Errors
///
/// Returns `pool-member-not-copyable` for the first such pool type in a declaration.
pub(crate) fn check_pool_members(
    program: &crate::lang::ast::Program,
    struct_lin: &BTreeMap<String, Linearity>,
) -> Result<(), LangError> {
    use crate::lang::ast::{MachineItem, TapeDecl, TopItem};
    let check = |ty: &TypeExpr, span: Span| refuse_resource_pool(ty, struct_lin, span);
    let check_tapes = |decls: &[TapeDecl]| {
        decls.iter().try_for_each(|d| match d {
            TapeDecl::Field { ty, span, .. } => check(ty, *span),
            TapeDecl::Spread { .. } => Ok(()),
        })
    };
    for item in &program.items {
        match item {
            TopItem::Const { ty, span, .. } => check(ty, *span)?,
            TopItem::Struct(s) => s.fields.iter().try_for_each(|f| check(&f.ty, s.span))?,
            TopItem::Enum(e) => {
                for v in &e.variants {
                    match &v.kind {
                        VariantKind::Unit => {}
                        VariantKind::Tuple(ts) => ts.iter().try_for_each(|t| check(t, e.span))?,
                        VariantKind::Struct(fs) => {
                            fs.iter().try_for_each(|f| check(&f.ty, e.span))?;
                        }
                    }
                }
            }
            TopItem::Fn(f) => {
                f.params.iter().try_for_each(|p| check(&p.ty, p.span))?;
                check(&f.ret_ty, f.span)?;
            }
            TopItem::TapesGroup { decls, .. } => check_tapes(decls)?,
            TopItem::Machine(m) => {
                for it in &m.items {
                    match it {
                        MachineItem::Tapes(decls, _) => check_tapes(decls)?,
                        MachineItem::States(vs, sp) => {
                            for v in vs {
                                match &v.kind {
                                    VariantKind::Unit => {}
                                    VariantKind::Tuple(ts) => {
                                        ts.iter().try_for_each(|t| check(t, *sp))?;
                                    }
                                    VariantKind::Struct(fs) => {
                                        fs.iter().try_for_each(|f| check(&f.ty, *sp))?;
                                    }
                                }
                            }
                        }
                        MachineItem::Rule(r) => {
                            r.input
                                .iter()
                                .chain(&r.extra_inputs)
                                .try_for_each(|(_, t)| check(t, r.span))?;
                        }
                    }
                }
            }
            TopItem::Import { .. }
            | TopItem::Effect(_)
            | TopItem::Abi(_)
            | TopItem::LawGroup(_)
            | TopItem::UseLawGroup(_)
            | TopItem::Relation(_)
            | TopItem::Refinement(_)
            | TopItem::Law(_)
            | TopItem::Mapping(_)
            | TopItem::TokensGroup { .. }
            | TopItem::Grammar(_)
            | TopItem::Query(_) => {}
        }
    }
    Ok(())
}

fn refuse_resource_pool(
    ty: &TypeExpr,
    struct_lin: &BTreeMap<String, Linearity>,
    span: Span,
) -> Result<(), LangError> {
    match ty {
        TypeExpr::Pool(member) => {
            let lin = type_linearity(member, struct_lin);
            if lin != Linearity::Copyable {
                return Err(LangError::refusal(
                    "pool-member-not-copyable",
                    span,
                    format!(
                        "`Pool<{member:?}>` would prune or copy {lin:?} members; pool members must be copyable"
                    ),
                ));
            }
            refuse_resource_pool(member, struct_lin, span)
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::MachineStates(t, _) => refuse_resource_pool(t, struct_lin, span),
        TypeExpr::Map(a, b) | TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) => {
            refuse_resource_pool(a, struct_lin, span)?;
            refuse_resource_pool(b, struct_lin, span)
        }
        TypeExpr::Named(_, args) => args
            .iter()
            .try_for_each(|a| refuse_resource_pool(a, struct_lin, span)),
        TypeExpr::Bool
        | TypeExpr::ConstNat(_)
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::I64
        | TypeExpr::Int
        | TypeExpr::Unit
        | TypeExpr::Str
        | TypeExpr::Bytes => Ok(()),
    }
}

// =================================================================================================
// 1. Static Linearity Checker (for `fn`, `rule`, `test`, and `compose`)
// =================================================================================================

#[derive(Debug, Clone)]
pub(super) struct LinEntry {
    pub(super) lin: Linearity,
    pub(super) consumed: bool,
    pub(super) span: Span,
}

#[derive(Debug, Clone, Default)]
pub(super) struct LinEnv {
    pub(super) vars: BTreeMap<String, LinEntry>,
    pub(super) var_types: BTreeMap<String, TypeExpr>,
    /// Rule-head binders of tapes and the source state: a rule that does not fire leaves them on
    /// the machine, so an escaping `?` does not drop them.
    pub(super) rollback: BTreeSet<String>,
    /// Resources already produced by earlier operands of the n-ary nodes being evaluated; an
    /// escaping `?` in a later operand would drop them.
    pub(super) inflight: Vec<(Linearity, Span)>,
}

/// Generic callees already being checked, keyed by callee name and the linearity rank of each type
/// argument, so a recursive call that permutes type parameters is still checked.
pub(super) type GenericVisits = BTreeSet<(String, Vec<u8>)>;

/// Generic-instantiation state shared by every callee check under one root linearity check.
pub(super) struct GenericChecks<'a> {
    /// Linearity table of the root check; a callee instantiation extends it with only the callee's
    /// own type arguments, so the outcome depends on the [`GenericVisits`] key alone.
    base_lin: &'a BTreeMap<String, Linearity>,
    /// Instantiations whose callee body already passed, so repeated polymorphic calls cost one
    /// body check per key instead of one per call path.
    verified: RefCell<GenericVisits>,
}

impl<'a> GenericChecks<'a> {
    pub(super) fn new(base_lin: &'a BTreeMap<String, Linearity>) -> Self {
        Self {
            base_lin,
            verified: RefCell::new(GenericVisits::new()),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct LinCtx<'a> {
    pub(super) struct_lin: &'a BTreeMap<String, Linearity>,
    pub(super) decls: &'a Declarations<'a>,
    pub(super) visiting_generics: &'a GenericVisits,
    pub(super) generics: &'a GenericChecks<'a>,
}

const fn lin_rank(lin: Linearity) -> u8 {
    match lin {
        Linearity::Copyable => 0,
        Linearity::Affine => 1,
        Linearity::Linear => 2,
    }
}

/// Refuse silently dropping a value of the given linearity.
fn refuse_drop(
    lin: Linearity,
    span: Span,
    what: std::fmt::Arguments<'_>,
) -> Result<(), LangError> {
    match lin {
        Linearity::Copyable => Ok(()),
        Linearity::Linear => Err(LangError::refusal(
            "linear-cannot-discard",
            span,
            format!("{what} would drop a `linear` value"),
        )),
        Linearity::Affine => Err(LangError::refusal(
            "affine-unconsumed",
            span,
            format!("{what} would drop an `affine` value"),
        )),
    }
}

type BinderVisitor<'a> = dyn FnMut(Option<&str>, bool, Option<&TypeExpr>, Span) + 'a;

#[expect(clippy::too_many_lines, reason = "exhaustive surface pattern binder traversal")]
pub(crate) fn collect_pat_binders(
    pat: &Pat,
    ty: Option<&TypeExpr>,
    decls: &Declarations<'_>,
    visit: &mut BinderVisitor<'_>,
) {
    let checked = decls.types.pat(pat).map(crate::lang::typed_ir::Ty::surface);
    let ty = checked.as_ref().or(ty);
    match pat {
        Pat::Wild(sp) => visit(None, false, ty, *sp),
        Pat::Var(n, sp) => visit(Some(n), false, ty, *sp),
        Pat::At(n, p, sp) => {
            visit(Some(n), true, ty, *sp);
            collect_pat_binders(p, ty, decls, visit);
        }
        Pat::Or(a, b, _) => {
            collect_pat_binders(a, ty, decls, visit);
            collect_pat_binders(b, ty, decls, visit);
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            let inner = match ty {
                Some(TypeExpr::Option(t) | TypeExpr::List(t)) => Some(t.as_ref()),
                Some(TypeExpr::Result(a, b)) => Some(if matches!(pat, Pat::Ok(..)) {
                    a.as_ref()
                } else {
                    b.as_ref()
                }),
                _ => None,
            };
            collect_pat_binders(p, inner, decls, visit);
        }
        Pat::Neg(p, _) => collect_pat_binders(p, ty, decls, visit),
        Pat::TupleList(es, _) => {
            for p in es {
                collect_pat_binders(p, None, decls, visit);
            }
        }
        Pat::Tuple(a, b, _, _) => {
            let (x, y) = if let Some(TypeExpr::Tuple(x, y, ..)) = ty {
                (Some(x.as_ref()), Some(y.as_ref()))
            } else {
                (None, None)
            };
            collect_pat_binders(a, x, decls, visit);
            collect_pat_binders(b, y, decls, visit);
        }
        Pat::ListCons { head, tail, .. } => {
            let elem = if let Some(TypeExpr::List(t)) = ty {
                Some(t.as_ref())
            } else {
                None
            };
            collect_pat_binders(head, elem, decls, visit);
            collect_pat_binders(tail, ty, decls, visit);
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => {
            let ts = if let Some(VariantKind::Tuple(ts)) = decls.variant(enum_name, variant) {
                ts.as_slice()
            } else {
                &[]
            };
            for (i, p) in args.iter().enumerate() {
                let payload = ts.get(i).map(|t| decls.member_type(ty, t));
                collect_pat_binders(p, payload.as_ref(), decls, visit);
            }
        }
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => {
            let ds = if let Some(VariantKind::Struct(ds)) = decls.variant(enum_name, variant) {
                ds.as_slice()
            } else {
                &[]
            };
            collect_fields(fields, ds, ty, *span, decls, visit);
        }
        Pat::Struct { name, fields, span } => {
            let n = name.as_deref().or(if let Some(TypeExpr::Named(n, _)) = ty {
                Some(n.as_str())
            } else {
                None
            });
            let ds = n
                .and_then(|n| decls.records.get(n))
                .copied()
                .unwrap_or_default();
            collect_fields(fields, ds, ty, *span, decls, visit);
        }
        Pat::Bits(bs, sp) => {
            for b in bs {
                if let BitField::Var { name, .. } = b {
                    visit(Some(name), false, Some(&TypeExpr::U8), *sp);
                }
            }
        }
        Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
}

fn collect_fields(
    fields: &[FieldPat],
    ds: &[FieldDecl],
    owner: Option<&TypeExpr>,
    span: Span,
    decls: &Declarations<'_>,
    visit: &mut BinderVisitor<'_>,
) {
    let mut seen = BTreeSet::new();
    for field in fields {
        let (FieldPat::Named(n, _) | FieldPat::Shorthand(n)) = field else {
            continue;
        };
        seen.insert(n);
        let field_ty = ds
            .iter()
            .find(|d| d.name == *n)
            .map(|f| decls.member_type(owner, &f.ty));
        let t = field_ty.as_ref();
        if let FieldPat::Named(_, p) = field {
            collect_pat_binders(p, t, decls, visit);
        } else {
            visit(Some(n), false, t, span);
        }
    }
    for d in ds {
        if !seen.contains(&d.name) {
            visit(None, false, Some(&decls.member_type(owner, &d.ty)), span);
        }
    }
}

impl LinEnv {
    pub(super) fn check_binding(&self, pat: &Pat, span: Span) -> Result<(), LangError> {
        if self.vars.is_empty() {
            return Ok(());
        }
        let mut names = Vec::new();
        crate::lang::usefulness::collect_binders(pat, &mut names, &mut false, &|_| Ok(()))?;
        if let Some(name) = names.iter().find(|k| self.vars.contains_key(*k)) {
            return Err(LangError::refusal(
                "linear-shadowing",
                span,
                format!("cannot shadow resource `{name}`"),
            ));
        }
        Ok(())
    }

    pub(super) fn bind_pat_typed(
        &mut self,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        fallback: Linearity,
        struct_lin: &BTreeMap<String, Linearity>,
        decls: &Declarations<'_>,
    ) -> Result<(), LangError> {
        let mut error = None;
        let declared = ty.map_or(Linearity::Copyable, |t| type_linearity(t, struct_lin));
        let floor = if declared == fallback {
            Linearity::Copyable
        } else {
            fallback
        };
        collect_pat_binders(pat, ty, decls, &mut |name, alias, ty, span| {
            let lin = ty.filter(|t| **t != unknown_type()).map_or_else(
                || fallback,
                |t| max_linearity(floor, type_linearity(t, struct_lin)),
            );

            if alias && lin != Linearity::Copyable {
                error = Some(LangError::refusal(
                    "linear-at-alias",
                    span,
                    format!("cannot alias a {lin:?} value as `{}`", name.unwrap_or("_")),
                ));
                return;
            }
            if let (Some(n), Some(t)) = (name, ty) {
                self.var_types.insert(n.to_owned(), t.clone());
            }
            if lin != Linearity::Copyable {
                let key = name.map_or_else(
                    || format!("__omitted_{}_{}", span.start, self.vars.len()),
                    str::to_owned,
                );
                self.vars.insert(
                    key,
                    LinEntry {
                        lin,
                        consumed: false,
                        span,
                    },
                );
            }
        });
        error.map_or(Ok(()), Err)
    }

    pub(super) fn consume_var(&mut self, name: &str, sp: Span) -> Result<Linearity, LangError> {
        if let Some(entry) = self.vars.get_mut(name) {
            if entry.consumed {
                return Err(LangError::refusal(
                    "linear-already-consumed",
                    sp,
                    format!("resource `{name}` was already consumed"),
                ));
            }
            entry.consumed = true;
            return Ok(entry.lin);
        }
        Ok(Linearity::Copyable)
    }

    pub(super) fn ensure_all_consumed_since(
        &self,
        outer_keys: &BTreeSet<String>,
        sp: Span,
    ) -> Result<(), LangError> {
        for (name, entry) in &self.vars {
            if !outer_keys.contains(name) && !entry.consumed {
                let code = match entry.lin {
                    Linearity::Linear => "linear-unconsumed",
                    Linearity::Affine => "affine-unconsumed",
                    Linearity::Copyable => continue,
                };
                return Err(LangError::refusal(
                    code,
                    entry.span.merge(sp),
                    format!(
                        "{} value `{name}` was not consumed before leaving scope",
                        if entry.lin == Linearity::Linear {
                            "linear"
                        } else {
                            "affine"
                        }
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Static linearity check for a standalone expression (`fn` body, `test` body, etc.).
///
/// # Errors
///
/// Returns [`LangError::Refusal`] on linear/affine consumption or `discard(...)` violations.
pub(crate) fn check_fn_linearity(
    params: &[Param],
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    check_body_linearity(params, std::iter::empty(), body, struct_lin, decls)
}

pub(crate) fn check_body_linearity<'a>(
    params: &[Param],
    guards: impl Iterator<Item = &'a Expr>,
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    let visiting = GenericVisits::new();
    let generics = GenericChecks::new(struct_lin);
    check_body_linearity_with_visiting(
        params,
        guards,
        body,
        struct_lin,
        decls,
        &visiting,
        &generics,
    )
}

fn check_body_linearity_with_visiting<'a>(
    params: &[Param],
    guards: impl Iterator<Item = &'a Expr>,
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
    visiting_generics: &GenericVisits,
    generics: &GenericChecks<'_>,
) -> Result<(), LangError> {
    if struct_lin.values().all(|&l| l == Linearity::Copyable) {
        return Ok(());
    }
    let mut env = LinEnv::default();
    for p in params {
        let lin = type_linearity(&p.ty, struct_lin);
        env.var_types.insert(p.name.clone(), p.ty.clone());
        if lin != Linearity::Copyable {
            env.vars.insert(
                p.name.clone(),
                LinEntry {
                    lin,
                    consumed: false,
                    span: p.span,
                },
            );
        }
    }
    let lctx = LinCtx {
        struct_lin,
        decls,
        visiting_generics,
        generics,
    };
    for guard in guards {
        check_expr_lin(guard, &mut env, lctx)?;
    }
    check_expr_lin(body, &mut env, lctx)?;
    env.ensure_all_consumed_since(&BTreeSet::new(), body.span())
}

/// Bind a rule's inputs, source state and tape binders. The binders of a tape that
/// `updated` rejects start consumed: its old value stays on the tape.
fn bind_rule_head(
    machine: &crate::lang::stage::StageMachine,
    rule: &crate::lang::ast::RuleDecl,
    updated: &dyn Fn(&str) -> bool,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<LinEnv, LangError> {
    let mut env = LinEnv::default();
    for (name, ty) in rule.input.iter().chain(&rule.extra_inputs) {
        env.bind_pat_typed(
            &Pat::Var(name.clone(), rule.span),
            Some(ty),
            Linearity::Copyable,
            struct_lin,
            decls,
        )?;
    }
    let inputs: BTreeSet<String> = env.vars.keys().cloned().collect();
    if let Some(st) = &rule.state_trans {
        let p = super::synth::state_pat_to_pat(&machine.name, &st.from, st.span);
        env.check_binding(&p, st.span)?;
        env.bind_pat_typed(&p, None, Linearity::Copyable, struct_lin, decls)?;
    }
    for tape in &machine.tapes {
        let diff = rule.diffs.iter().find(|d| d.tape == tape.name);
        let name = Pat::Var(tape.name.clone(), rule.span);
        let pat = diff.map_or(&name, |d| {
            if matches!(d.pat, Pat::Wild(_)) {
                &name
            } else {
                &d.pat
            }
        });
        env.check_binding(pat, rule.span)?;
        env.bind_pat_typed(pat, Some(&tape.ty), Linearity::Copyable, struct_lin, decls)?;
        if !updated(&tape.name) {
            collect_pat_binders(pat, Some(&tape.ty), decls, &mut |id, _, _, _| {
                if let Some(entry) = id.and_then(|n| env.vars.get_mut(n)) {
                    entry.consumed = true;
                }
            });
        }
    }
    env.rollback = env
        .vars
        .keys()
        .filter(|k| !inputs.contains(*k))
        .cloned()
        .collect();
    Ok(env)
}

/// Check a `where` clause as the rule itself runs it: an else clause guards with its condition
/// or binds its pattern.
fn check_clause_lin(
    clause: &crate::lang::ast::WhereClause,
    env: &mut LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    use crate::lang::ast::WhereClause;
    match clause {
        WhereClause::Let(p, v, span) | WhereClause::LetElse(p, v, _, span) => {
            let (lin, ty) = check_expr_lin(v, env, ctx)?;
            env.check_binding(p, *span)?;
            env.bind_pat_typed(p, ty.as_ref(), lin, ctx.struct_lin, ctx.decls)?;
        }
        WhereClause::Emit(e, _)
        | WhereClause::Requires(e, _)
        | WhereClause::RequiresElse(e, _, _) => {
            check_expr_lin(e, env, ctx)?;
        }
    }
    Ok(())
}

/// Linearity of the values of type `ty` that do not match `p`.
fn unmatched_linearity(
    p: &Pat,
    ty: &TypeExpr,
    struct_lin: &BTreeMap<String, Linearity>,
) -> Linearity {
    if super::pat_is_irrefutable(p) {
        return Linearity::Copyable;
    }
    match (p, ty) {
        (Pat::Some(q, _), TypeExpr::Option(t)) => unmatched_linearity(q, t, struct_lin),
        (Pat::Ok(q, _), TypeExpr::Result(a, e)) | (Pat::Err(q, _), TypeExpr::Result(e, a)) => {
            max_linearity(type_linearity(e, struct_lin), unmatched_linearity(q, a, struct_lin))
        }
        _ => type_linearity(ty, struct_lin),
    }
}

/// Linearity of the value the else twin of `let p = v else { … }` drops when it fires: the
/// operand of `v` (with one top-level `?` stripped) did not match `p`.
fn let_else_dropped_linearity(
    p: &Pat,
    v: &Expr,
    env: &mut LinEnv,
    ctx: LinCtx<'_>,
) -> Result<Linearity, LangError> {
    let (root, tried) = match v {
        Expr::Try(inner, _) => (inner.as_ref(), true),
        _ => (v, false),
    };
    let (lin, ty) = check_expr_lin(root, env, ctx)?;
    let Some(ty) = ty else {
        return Ok(lin);
    };
    Ok(match (tried, &ty) {
        (false, _) => unmatched_linearity(p, &ty, ctx.struct_lin),
        (true, TypeExpr::Option(t)) => unmatched_linearity(p, t, ctx.struct_lin),
        (true, TypeExpr::Result(a, e)) => max_linearity(
            type_linearity(e, ctx.struct_lin),
            unmatched_linearity(p, a, ctx.struct_lin),
        ),
        (true, _) => lin,
    })
}

/// Linearity of the else twin of where clause `k`: the rule head with the tapes the arm updates,
/// the shared prefix (whose `emit`s the twin discards), the failing condition, then the arm.
fn check_else_twin_lin(
    machine: &crate::lang::stage::StageMachine,
    rule: &crate::lang::ast::RuleDecl,
    k: usize,
    arm: &crate::lang::ast::ElseArm,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    use crate::lang::ast::{ElseItem, WhereClause};
    let arm_updates = |t: &str| {
        arm.items
            .iter()
            .any(|i| matches!(i, ElseItem::Update(n, ..) if n == t))
    };
    let mut env = bind_rule_head(machine, rule, &arm_updates, ctx.struct_lin, ctx.decls)?;
    for clause in &rule.where_clauses[..k] {
        if let WhereClause::Emit(e, sp) = clause {
            let (lin, _) = check_expr_lin(e, &mut env, ctx)?;
            if lin == Linearity::Linear {
                refuse_drop(lin, *sp, format_args!("the else twin discarding this `emit`"))?;
            }
        } else {
            check_clause_lin(clause, &mut env, ctx)?;
        }
    }
    match &rule.where_clauses[k] {
        WhereClause::LetElse(p, v, _, sp) => {
            let dropped = let_else_dropped_linearity(p, v, &mut env, ctx)?;
            if dropped == Linearity::Linear {
                refuse_drop(
                    dropped,
                    *sp,
                    format_args!("the else arm firing on an unmatched `let … else` operand"),
                )?;
            }
        }
        clause => check_clause_lin(clause, &mut env, ctx)?,
    }
    for item in &arm.items {
        match item {
            ElseItem::Let(p, v, span) => {
                let (lin, ty) = check_expr_lin(v, &mut env, ctx)?;
                env.check_binding(p, *span)?;
                env.bind_pat_typed(p, ty.as_ref(), lin, ctx.struct_lin, ctx.decls)?;
            }
            ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => {
                check_expr_lin(e, &mut env, ctx)?;
            }
            ElseItem::Goto(st, span) => check_state(st, &mut env, ctx, *span)?,
        }
    }
    env.ensure_all_consumed_since(&BTreeSet::new(), arm.span)
}

/// `error`, found in a generic declaration for the arguments of its instance `instance`.
pub(crate) fn in_instance(instance: &str, error: LangError) -> LangError {
    if error.refusal_code() == Some("linear-generic-violation") {
        return error;
    }
    let message = format!("cannot instantiate `{instance}`: {error}");
    LangError::refusal("linear-generic-violation", error.span().unwrap_or_default(), message)
}

/// Linearities of the arguments of every instance of the machine `name` that a value of the
/// program holds, without those whose arguments are all copyable.
fn instance_linearities(
    name: &str,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Vec<Vec<Linearity>> {
    let mut out: Vec<Vec<Linearity>> = Vec::new();
    let mut seen = BTreeSet::new();
    let mut waiting: Vec<TypeExpr> = decls.types.expression_types().map(Ty::surface).collect();
    while let Some(t) = waiting.pop() {
        let mut held = Vec::new();
        visit_named(&t, &mut |n, args| {
            if !args.is_empty() && decls.machines.contains(n) && seen.len() < MAX_INSTANCES {
                held.push((n.to_owned(), args.to_vec()));
            }
        });
        for (n, args) in held {
            if !seen.insert(format!("{n}{args:?}")) {
                continue;
            }
            let lins: Vec<_> = args.iter().map(|a| type_linearity(a, struct_lin)).collect();
            if lins.iter().all(|&l| l == Linearity::Copyable) {
                continue;
            }
            let params = decls.machine_generics.get(n.as_str()).copied().unwrap_or_default();
            let params = GenericParam::names(params);
            for (_, tape) in decls.tapes.range((n.as_str(), "")..).take_while(|((m, _), _)| *m == n) {
                let mut tape = (*tape).clone();
                if substitute(&mut tape, &params, &args).is_ok() {
                    waiting.push(tape);
                }
            }
            if n == name && !out.contains(&lins) {
                out.push(lins);
            }
        }
    }
    // Expression types come in no fixed order.
    out.sort_by_key(|lins| lins.iter().map(|l| lin_rank(*l)).collect::<Vec<_>>());
    out
}

/// Checks the rules of a generic machine again for the linear and affine arguments that the
/// program gives it.
///
/// # Errors
///
/// Returns `linear-generic-violation` when a rule duplicates or drops such a value.
pub(crate) fn check_machine_instances(
    machine: &crate::lang::stage::StageMachine,
    source: &crate::lang::ast::MachineDecl,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    if source.generic_params.is_empty() || struct_lin.values().all(|&l| l == Linearity::Copyable) {
        return Ok(());
    }
    for lins in instance_linearities(&source.name, struct_lin, decls) {
        let mut lin = struct_lin.clone();
        lin.extend(source.generic_params.iter().map(|p| p.name().to_owned()).zip(lins));
        check_machine_linearity(machine, source, &lin, decls)
            .map_err(|e| in_instance(&source.name, e))?;
    }
    Ok(())
}

pub(crate) fn check_machine_linearity(
    machine: &crate::lang::stage::StageMachine,
    source: &crate::lang::ast::MachineDecl,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    if struct_lin.values().all(|&l| l == Linearity::Copyable) {
        return Ok(());
    }
    let visiting = GenericVisits::new();
    let generics = GenericChecks::new(struct_lin);
    let ctx = LinCtx {
        struct_lin,
        decls,
        visiting_generics: &visiting,
        generics: &generics,
    };
    for item in &source.items {
        let crate::lang::ast::MachineItem::Rule(rule) = item else {
            continue;
        };
        if super::rule_may_skip(rule)
            && let Some((name, ty)) = rule
                .input
                .iter()
                .chain(&rule.extra_inputs)
                .find(|(_, ty)| type_linearity(ty, struct_lin) != Linearity::Copyable)
        {
            return Err(LangError::refusal(
                "guarded-rule-owned-input",
                rule.span,
                format!(
                    "rule `{}` may not fire, which would drop its {:?} input `{name}`",
                    rule.name,
                    type_linearity(ty, struct_lin)
                ),
            ));
        }
        let main_updates = |t: &str| rule.diffs.iter().any(|d| d.tape == t && d.after.is_some());
        let mut env = bind_rule_head(machine, rule, &main_updates, struct_lin, decls)?;
        for (k, clause) in rule.where_clauses.iter().enumerate() {
            check_clause_lin(clause, &mut env, ctx)?;
            if let Some(arm) = clause.else_arm() {
                check_else_twin_lin(machine, rule, k, arm, ctx)?;
            }
        }
        if let Some(st) = &rule.state_trans {
            check_state(&st.to, &mut env, ctx, st.span)?;
        }
        for expr in rule
            .diffs
            .iter()
            .filter_map(|d| d.after.as_ref())
            .chain(&rule.ret_expr)
        {
            check_expr_lin(expr, &mut env, ctx)?;
        }
        env.ensure_all_consumed_since(&BTreeSet::new(), rule.span)?;
    }
    Ok(())
}

// Keep the identity of state payloads and predicates when reading their types.
fn check_state(
    state: &crate::lang::ast::StateExpr,
    env: &mut LinEnv,
    ctx: LinCtx<'_>,
    sp: Span,
) -> Result<(), LangError> {
    use crate::lang::ast::StateExpr;
    match state {
        StateExpr::Unit(_) => {}
        StateExpr::Tuple(_, xs) => check_args(xs, env, ctx)?,
        StateExpr::Struct(_, fs) => {
            for (_, x) in fs {
                check_expr_lin(x, env, ctx)?;
            }
        }
        StateExpr::Match { scrutinee, arms } => {
            let (lin, ty) = check_expr_lin(scrutinee, env, ctx)?;
            let outer = env.vars.keys().cloned().collect();
            let mut branches = Vec::with_capacity(arms.len());
            for (pat, st) in arms {
                let mut branch = env.clone();
                branch.check_binding(pat, sp)?;
                branch.bind_pat_typed(pat, ty.as_ref(), lin, ctx.struct_lin, ctx.decls)?;
                check_state(st, &mut branch, ctx, sp)?;
                branch.ensure_all_consumed_since(&outer, sp)?;
                branch.vars.retain(|k, _| outer.contains(k));
                branches.push(branch);
            }
            reconcile_branch_envs(env, &branches, sp)?;
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            check_expr_lin(cond, env, ctx)?;
            let mut left = env.clone();
            let mut right = env.clone();
            check_state(then_st, &mut left, ctx, sp)?;
            check_state(else_st, &mut right, ctx, sp)?;
            reconcile_branch_envs(env, &[left, right], sp)?;
        }
    }
    Ok(())
}

fn check_predicate(
    var: &str,
    list_id: &str,
    pred: &Expr,
    span: Span,
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    if env.vars.get(list_id).is_some_and(|e| e.consumed) {
        return Err(LangError::refusal(
            "linear-already-consumed",
            span,
            format!("resource `{list_id}` was already consumed"),
        ));
    }
    let ty = if let Some(TypeExpr::List(t)) = env.var_types.get(list_id) {
        *t.clone()
    } else {
        unknown_type()
    };
    let param = Pat::Var(var.to_owned(), span);
    let mut inner = env.clone();
    inner.inflight.clear();
    for entry in inner.vars.values_mut() {
        entry.consumed = true;
    }
    inner.check_binding(&param, span)?;
    inner.bind_pat_typed(
        &param,
        Some(&ty),
        Linearity::Copyable,
        ctx.struct_lin,
        ctx.decls,
    )?;
    check_expr_lin(pred, &mut inner, ctx)?;
    if inner.vars.get(var).is_some_and(|e| e.consumed) {
        return Err(LangError::refusal(
            "linear-already-consumed",
            pred.span(),
            format!("element `{var}` of `{list_id}` is borrowed and cannot be consumed"),
        ));
    }
    let mut outer: BTreeSet<String> = env.vars.keys().cloned().collect();
    outer.insert(var.to_owned());
    inner.ensure_all_consumed_since(&outer, pred.span())
}

fn check_callback(
    params: &[Pat],
    types: &[TypeExpr],
    body: &Expr,
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    check_frozen_callback(params, types, 0, body, env, ctx)
}

/// A callback whose first `borrows` parameters borrow values that stay owned elsewhere (kept
/// container elements, map keys, a running machine's state payload): the body may read them but
/// never consume them. The remaining parameters are owned and must be consumed.
fn check_frozen_callback(
    params: &[Pat],
    types: &[TypeExpr],
    borrows: usize,
    body: &Expr,
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let mut inner = env.clone();
    inner.inflight.clear();
    for entry in inner.vars.values_mut() {
        entry.consumed = true;
    }
    let mut borrowed = BTreeSet::new();
    for (i, p) in params.iter().enumerate() {
        inner.check_binding(p, body.span())?;
        let before: BTreeSet<String> = inner.vars.keys().cloned().collect();
        inner.bind_pat_typed(
            p,
            types.get(i),
            Linearity::Copyable,
            ctx.struct_lin,
            ctx.decls,
        )?;
        if i < borrows {
            borrowed.extend(inner.vars.keys().filter(|k| !before.contains(*k)).cloned());
        }
    }
    check_expr_lin(body, &mut inner, ctx)?;
    if let Some(name) = borrowed
        .iter()
        .find(|n| inner.vars.get(n.as_str()).is_some_and(|e| e.consumed))
    {
        return Err(LangError::refusal(
            "linear-already-consumed",
            body.span(),
            format!("`{name}` is only borrowed here and cannot be consumed"),
        ));
    }
    let mut outer: BTreeSet<String> = env.vars.keys().cloned().collect();
    outer.extend(borrowed);
    inner.ensure_all_consumed_since(&outer, body.span())
}

/// A `handle` arm reads the payload of the running machine's current state, which the machine
/// keeps: its binders are borrowed.
fn check_handle_arm(
    machine: &str,
    arm: &crate::lang::ast::HandleArm,
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let pat = super::synth::state_pat_to_pat(machine, &arm.state_pat, arm.span);
    check_frozen_callback(std::slice::from_ref(&pat), &[], 1, &arm.arg, env, ctx)
}

/// An effect mock answers every matching call, so its arguments and result can neither capture
/// an outer resource nor yield one.
fn check_hook_binds_lin(
    hook_binds: &[HookBind],
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    for hook in hook_binds {
        for e in hook.args.iter().chain(std::iter::once(&hook.result)) {
            let mut inner = env.clone();
            inner.inflight.clear();
            for entry in inner.vars.values_mut() {
                entry.consumed = true;
            }
            let (lin, _) = check_expr_lin(e, &mut inner, ctx)?;
            if lin != Linearity::Copyable {
                return Err(LangError::refusal(
                    "linear-already-consumed",
                    e.span(),
                    format!(
                        "effect mock `{}::{}` answers every matching call and cannot yield a {lin:?} value",
                        hook.hook, hook.op
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// Static linearity check for a `test` body and its `with { ... }` effect mocks.
///
/// # Errors
///
/// Returns [`LangError::Refusal`] on linear/affine consumption violations.
pub(crate) fn check_test_linearity(
    hook_binds: &[HookBind],
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    if struct_lin.values().all(|&l| l == Linearity::Copyable) {
        return Ok(());
    }
    let visiting = GenericVisits::new();
    let generics = GenericChecks::new(struct_lin);
    let lctx = LinCtx {
        struct_lin,
        decls,
        visiting_generics: &visiting,
        generics: &generics,
    };
    check_hook_binds_lin(hook_binds, &LinEnv::default(), lctx)?;
    check_fn_linearity(&[], body, struct_lin, decls)
}

fn check_args(args: &[Expr], env: &mut LinEnv, ctx: LinCtx<'_>) -> Result<(), LangError> {
    check_operands(args, env, ctx)
}

/// Check the operands of an n-ary node left to right; each resource an operand yields stays in
/// flight (see [`LinEnv::inflight`]) until the node itself completes.
fn check_operands<'e>(
    operands: impl IntoIterator<Item = &'e Expr>,
    env: &mut LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let base = env.inflight.len();
    for operand in operands {
        let (lin, _) = check_expr_lin(operand, env, ctx)?;
        if lin != Linearity::Copyable {
            env.inflight.push((lin, operand.span()));
        }
    }
    env.inflight.truncate(base);
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "linearity checker over full Expr AST"
)]
pub(super) fn check_expr_lin(
    expr: &Expr,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(Linearity, Option<TypeExpr>), LangError> {
    let struct_lin = lctx.struct_lin;
    let decls = lctx.decls;
    match expr {
        Expr::Pipe { lhs, rhs, .. } => {
            check_operands([lhs.as_ref(), rhs.as_ref()], env, lctx)?;
        }
        Expr::TupleList(es, _) => {
            check_operands(es, env, lctx)?;
        }
        Expr::Var(name, sp) => {
            env.consume_var(name, *sp)?;
        }
        Expr::Field { base, field, span } => {
            // Reading a copyable field on a linear/affine struct borrows it without consuming the struct,
            // while rejecting reads after consumption (`linear-already-consumed`) AND rejecting borrowing
            // a linear/affine field (`linear-field-borrow`; must destructure the enclosing struct instead).
            let mut root = base.as_ref();
            while let Expr::Field { base, .. } = root {
                root = base;
            }
            if let Expr::Var(name, sp) = root
                && let Some(entry) = env.vars.get(name)
                && entry.consumed
            {
                return Err(LangError::refusal(
                    "linear-already-consumed",
                    *sp,
                    format!("resource `{name}` was already consumed"),
                ));
            }
            let root_lin = if matches!(root, Expr::Var(..)) {
                Linearity::Copyable
            } else {
                check_expr_lin(root, env, lctx)?.0
            };
            let ty = decls.types.surface(expr);
            if ty
                .as_ref()
                .is_some_and(|t| type_linearity(t, struct_lin) != Linearity::Copyable)
            {
                return Err(LangError::refusal(
                    "linear-field-borrow",
                    *span,
                    format!(
                        "cannot borrow linear/affine field `{field}`; destructure the enclosing value instead"
                    ),
                ));
            }
            refuse_drop(
                root_lin,
                *span,
                format_args!("reading `{field}` from a temporary"),
            )?;
        }
        Expr::Discard(inner, sp) => {
            let (lin, _) = check_expr_lin(inner, env, lctx)?;
            if lin == Linearity::Linear {
                return Err(LangError::refusal(
                    "linear-cannot-discard",
                    *sp,
                    "cannot `discard(...)` a `linear` value; it must be consumed exactly once",
                ));
            }
        }
        Expr::Binary {
            op: BinOp::And | BinOp::Or | BinOp::Implies,
            lhs,
            rhs,
            span,
        } => {
            check_expr_lin(lhs, env, lctx)?;
            let mut taken = env.clone();
            check_expr_lin(rhs, &mut taken, lctx)?;
            let skipped = env.clone();
            reconcile_branch_envs(env, &[taken, skipped], *span)?;
        }
        Expr::Binary {
            op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
            lhs,
            rhs,
            span,
        } => {
            let (left, _) = check_expr_lin(lhs, env, lctx)?;
            let base = env.inflight.len();
            if left != Linearity::Copyable {
                env.inflight.push((left, lhs.span()));
            }
            let (right, _) = check_expr_lin(rhs, env, lctx)?;
            env.inflight.truncate(base);
            refuse_drop(
                max_linearity(left, right),
                *span,
                format_args!("comparing operands"),
            )?;
        }
        Expr::Tuple(a, b, _, _)
        | Expr::ListCons {
            head: a, tail: b, ..
        }
        | Expr::Binary { lhs: a, rhs: b, .. } => {
            check_operands([a.as_ref(), b.as_ref()], env, lctx)?;
        }
        Expr::IsPat { expr: x, .. } => {
            check_borrow_arg(x, "`is`", env, lctx)?;
        }
        Expr::Try(x, sp) => {
            check_expr_lin(x, env, lctx)?;
            if let Some(&(lin, at)) = env.inflight.iter().max_by_key(|(lin, _)| lin_rank(*lin)) {
                refuse_drop(
                    lin,
                    at.merge(*sp),
                    format_args!("a `?` escaping while an earlier operand is still in flight"),
                )?;
            }
            env.ensure_all_consumed_since(&env.rollback.clone(), *sp)?;
        }
        Expr::Some(x, _) | Expr::Ok(x, _) | Expr::Err(x, _) | Expr::Unary { expr: x, .. } => {
            check_expr_lin(x, env, lctx)?;
        }
        Expr::MachineInit {
            fields, hook_binds, ..
        }
        | Expr::MachineRun {
            fields, hook_binds, ..
        } => {
            check_hook_binds_lin(hook_binds, env, lctx)?;
            if let Expr::MachineRun {
                machine,
                handle_arms,
                ..
            } = expr
            {
                for arm in handle_arms {
                    check_handle_arm(machine, arm, env, lctx)?;
                }
            }
            check_operands(fields.iter().map(|(_, v)| v), env, lctx)?;
        }
        Expr::StructLit { fields, .. } | Expr::CtorStruct { fields, .. } => {
            let base = match expr {
                Expr::StructLit {
                    base: Some(b),
                    span,
                    ..
                } => {
                    check_overridden_fields(expr, fields, *span, lctx)?;
                    Some(b.as_ref())
                }
                _ => None,
            };
            check_operands(base.into_iter().chain(fields.iter().map(|(_, v)| v)), env, lctx)?;
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
            ..
        } => {
            if matches!(
                decls.types.expr(expr),
                Some(crate::lang::typed_ir::Ty::Discarded)
            ) {
                let mut lin = Linearity::Copyable;
                for arg in args {
                    lin = max_linearity(lin, check_expr_lin(arg, env, lctx)?.0);
                }
                return Ok((lin, None));
            }
            check_builtin_linearity(ns, op, args, *span, env, lctx)?;
            if ns == "Map" && op == "reduce_by_key" {
                check_reduce_by_key(args, expr, *span, lctx)?;
            }
        }
        Expr::List(args, _) => {
            if matches!(
                decls.types.expr(expr),
                Some(crate::lang::typed_ir::Ty::Discarded)
            ) {
                let mut lin = Linearity::Copyable;
                for arg in args {
                    lin = max_linearity(lin, check_expr_lin(arg, env, lctx)?.0);
                }
                return Ok((lin, None));
            }
            check_args(args, env, lctx)?;
        }
        Expr::Call {
            callee, args, span, ..
        } => {
            if matches!(
                decls.types.expr(expr),
                Some(crate::lang::typed_ir::Ty::Discarded)
            ) {
                let mut lin = Linearity::Copyable;
                for arg in args {
                    lin = max_linearity(lin, check_expr_lin(arg, env, lctx)?.0);
                }
                return Ok((lin, None));
            }
            check_generic_call_linearity(callee, args, expr, *span, lctx)?;
            check_args(args, env, lctx)?;
        }
        Expr::MethodCall { base, args, .. } => {
            check_operands(std::iter::once(base.as_ref()).chain(args), env, lctx)?;
        }
        Expr::HandleEffect {
            expr: inner,
            handlers,
            ..
        } => {
            check_expr_lin(inner, env, lctx)?;
            for (_, h) in handlers {
                check_expr_lin(h, env, lctx)?;
            }
        }
        Expr::Assert { cond, rest, .. } => {
            check_expr_lin(cond, env, lctx)?;
            if let Some(r) = rest {
                check_expr_lin(r, env, lctx)?;
            }
        }
        Expr::Unconstrained(..)
        | Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::QualCall { args: None, .. } => {}
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            explicit_type_args: _,
            span,
            ..
        } => {
            use crate::lang::typed_ir::Ty;
            check_expr_lin(list, env, lctx)?;
            check_expr_lin(init, env, lctx)?;
            let Some(Ty::Fn(args, _)) = decls.types.callback(expr) else {
                return Err(LangError::refusal(
                    "type-mismatch",
                    *span,
                    "missing fold callback type",
                ));
            };
            let types = args.iter().map(Ty::surface).collect::<Vec<_>>();
            let params = [
                Pat::Var(acc_var.clone(), *span),
                Pat::Var(elem_var.clone(), *span),
            ];
            check_callback(&params, &types, body, env, lctx)?;
        }
        Expr::Lambda { params, body, .. } => {
            check_callback(params, &[], body, env, lctx)?;
        }
        Expr::Forall {
            var,
            list_id,
            pred,
            span,
        }
        | Expr::Exists {
            var,
            list_id,
            pred,
            span,
        } => {
            check_predicate(var, list_id, pred, *span, env, lctx)?;
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            span,
            ..
        } => {
            use crate::lang::ast::QueryClause;
            check_expr_lin(trace, env, lctx)?;
            let mut branch = env.clone();
            for clause in clauses {
                match clause {
                    QueryClause::Let(p, v, sp) => {
                        let (lin, ty) = check_expr_lin(v, &mut branch, lctx)?;
                        branch.check_binding(p, *sp)?;
                        branch.bind_pat_typed(p, ty.as_ref(), lin, struct_lin, decls)?;
                    }
                    QueryClause::Requires(e, _) => {
                        check_expr_lin(e, &mut branch, lctx)?;
                    }
                    QueryClause::RequiresForall {
                        var,
                        list_id,
                        pred,
                        span,
                    } => {
                        check_predicate(var, list_id, pred, *span, &branch, lctx)?;
                    }
                }
            }
            check_expr_lin(then_br, &mut branch, lctx)?;
            branch.ensure_all_consumed_since(&env.vars.keys().cloned().collect(), *span)?;
            let mut other = env.clone();
            check_expr_lin(else_br, &mut other, lctx)?;
            reconcile_branch_envs(env, &[branch, other], *span)?;
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let (vlin, vty) = check_expr_lin(value, env, lctx)?;
            let eff_ty = ty.as_deref().or(vty.as_ref());
            env.check_binding(pat, *span)?;
            let saved = env.var_types.clone();
            env.bind_pat_typed(pat, eff_ty, vlin, struct_lin, decls)?;
            check_expr_lin(body, env, lctx)?;
            env.ensure_all_consumed_since(&outer_keys, *span)?;
            env.var_types = saved;
            env.vars.retain(|k, _| outer_keys.contains(k));
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => {
            check_expr_lin(cond, env, lctx)?;
            let mut env_then = env.clone();
            let mut env_else = env.clone();
            check_expr_lin(then_br, &mut env_then, lctx)?;
            check_expr_lin(else_br, &mut env_else, lctx)?;
            reconcile_branch_envs(env, &[env_then, env_else], *span)?;
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            let (slin, sty) = check_expr_lin(scrutinee, env, lctx)?;
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let mut arm_envs = Vec::with_capacity(arms.len());
            for (pat, body) in arms {
                let mut aenv = env.clone();
                aenv.check_binding(pat, *span)?;
                aenv.bind_pat_typed(pat, sty.as_ref(), slin, struct_lin, decls)?;
                check_expr_lin(body, &mut aenv, lctx)?;
                aenv.ensure_all_consumed_since(&outer_keys, *span)?;
                aenv.vars.retain(|k, _| outer_keys.contains(k));
                arm_envs.push(aenv);
            }
            reconcile_branch_envs(env, &arm_envs, *span)?;
        }
    }
    let ty = decls.types.surface(expr).ok_or_else(|| {
        LangError::refusal(
            "type-mismatch",
            expr.span(),
            "untyped expression in linearity check",
        )
    })?;
    Ok((type_linearity(&ty, struct_lin), Some(ty)))
}

pub(super) fn reconcile_branch_envs(
    target: &mut LinEnv,
    branches: &[LinEnv],
    sp: Span,
) -> Result<(), LangError> {
    if branches.is_empty() {
        return Ok(());
    }
    for (name, entry) in &mut target.vars {
        let any_consumed = branches
            .iter()
            .any(|b| b.vars.get(name).is_some_and(|e| e.consumed));
        let all_consumed = branches
            .iter()
            .all(|b| b.vars.get(name).is_some_and(|e| e.consumed));
        if any_consumed && !all_consumed {
            let code = if entry.lin == Linearity::Linear {
                "linear-unconsumed"
            } else {
                "affine-unconsumed"
            };
            return Err(LangError::refusal(
                code,
                sp,
                format!("resource `{name}` consumed in some branches but not others"),
            ));
        }
        entry.consumed = all_consumed;
    }
    Ok(())
}

/// Borrow an argument without consuming it (for read-only inspection builtins such as `List::len`,
/// `Map::contains`, `Set::contains`, `Pool::len`, `Option::is_some`) and `expr is pat` tests.
fn check_borrow_arg(
    arg: &Expr,
    what: &str,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    if let Expr::Var(name, sp) = arg {
        if let Some(entry) = env.vars.get(name)
            && entry.consumed
        {
            return Err(LangError::refusal(
                "linear-already-consumed",
                *sp,
                format!("resource `{name}` was already consumed"),
            ));
        }
        return Ok(());
    }
    let (lin, _) = check_expr_lin(arg, env, lctx)?;
    refuse_drop(
        lin,
        arg.span(),
        format_args!("{what} borrows its argument and"),
    )
}

/// Refuse a struct update `new S { ..base, f: e }` that overwrites (and so drops) a resource
/// field of `base`.
fn check_overridden_fields(
    lit: &Expr,
    fields: &[(String, Expr)],
    span: Span,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let Some(owner) = lctx.decls.types.surface(lit) else {
        return Ok(());
    };
    let TypeExpr::Named(name, _) = &owner else {
        return Ok(());
    };
    let Some(record) = lctx.decls.records.get(name.as_str()) else {
        return Ok(());
    };
    for (field, _) in fields {
        if let Some(d) = record.iter().find(|d| d.name == *field) {
            let ty = lctx.decls.member_type(Some(&owner), &d.ty);
            refuse_drop(
                type_linearity(&ty, lctx.struct_lin),
                span,
                format_args!("overriding field `{field}` of the update base"),
            )?;
        }
    }
    Ok(())
}

/// `Map::reduce_by_key` copies `init` once per distinct key (or drops it when there are none),
/// merges equal keys, and in its four-argument form passes each element to both callbacks.
fn check_reduce_by_key(
    args: &[Expr],
    call: &Expr,
    span: Span,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let lin_of = |e: &Expr| {
        lctx.decls
            .types
            .surface(e)
            .map_or(Linearity::Copyable, |t| type_linearity(&t, lctx.struct_lin))
    };
    let init = if args.len() == 4 {
        args.get(2)
    } else {
        args.get(1)
    };
    if let Some(init) = init {
        refuse_drop(
            lin_of(init),
            init.span(),
            format_args!("`Map::reduce_by_key` initial value"),
        )?;
    }
    if let Some(TypeExpr::Map(key, _)) = lctx.decls.types.surface(call) {
        refuse_drop(
            type_linearity(&key, lctx.struct_lin),
            span,
            format_args!("`Map::reduce_by_key` merging equal keys"),
        )?;
    }
    let elems = args.first().and_then(|xs| lctx.decls.types.surface(xs));
    if args.len() == 4
        && let Some(TypeExpr::List(elem)) = elems
        && type_linearity(&elem, lctx.struct_lin) != Linearity::Copyable
    {
        return Err(LangError::refusal(
            "linear-already-consumed",
            span,
            "`Map::reduce_by_key` passes each element to both the key and the combine callbacks",
        ));
    }
    Ok(())
}

/// Part of a container a lossy builtin may drop or overwrite.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Part {
    /// List, set or pool element.
    Elem,
    /// Map key.
    Key,
    /// Map value.
    Value,
}

/// How a qualified call treats ownership of its arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ownership {
    /// Reads every argument and keeps none.
    Borrow,
    /// Moves every argument into its result.
    Consume,
    /// Moves its arguments but may drop or overwrite the listed parts of the first argument
    /// (`overwrites`: only when that argument is not a fresh `empty()`). Its callback, if any,
    /// borrows its first `borrows` parameters.
    Lossy {
        parts: &'static [Part],
        overwrites: bool,
        borrows: usize,
    },
    /// Moves its arguments; its callback borrows its first `borrows` parameters.
    Callback { borrows: usize },
    /// An operation without an ownership contract: no argument may carry a resource.
    Opaque,
}

const ELEM: &[Part] = &[Part::Elem];
const ENTRY: &[Part] = &[Part::Key, Part::Value];

const fn lossy(parts: &'static [Part], borrows: usize) -> Ownership {
    Ownership::Lossy {
        parts,
        overwrites: false,
        borrows,
    }
}

const fn overwriting(parts: &'static [Part]) -> Ownership {
    Ownership::Lossy {
        parts,
        overwrites: true,
        borrows: 0,
    }
}

/// Ownership contract of every operation of the builtin container namespaces; any other
/// qualified call is a constructor, an effect operation or a scalar builtin.
fn builtin_ownership(ns: &str, op: &str, arity: usize, decls: &Declarations<'_>) -> Ownership {
    use Ownership::{Borrow, Callback, Consume, Opaque};
    match (ns, op) {
        ("List" | "Pool", "len") | ("Map" | "Set", "contains") => Borrow,
        ("List", "concat" | "push" | "reverse")
        | ("Option", "Some" | "None")
        | ("Result", "Ok" | "Err")
        | ("Map", "empty" | "entries")
        | ("Set", "empty")
        | ("Pool", "empty" | "entries" | "spawn") => Consume,
        ("List", "first" | "head" | "last" | "get" | "get_or" | "take" | "drop") => lossy(ELEM, 0),
        ("List", "filter" | "all" | "any" | "find") => lossy(ELEM, 1),
        ("List", "set") | ("Set", "insert") => overwriting(ELEM),
        ("Map", "insert") => overwriting(ENTRY),
        ("Map", "get" | "get_or" | "remove") => lossy(ENTRY, 0),
        ("Map", "retain") => lossy(ENTRY, 2),
        ("List", "map" | "filter_map" | "flat_map" | "fold")
        | ("Option" | "Result", "map" | "and_then")
        | ("Map", "reduce_by_key")
        | ("Pool", "map_step") => Callback { borrows: 0 },
        ("Map", "map_step") => Callback { borrows: 1 },
        ("List", "sort_by") => Callback { borrows: 2 },
        ("List" | "Option" | "Result" | "Map" | "Set" | "Pool", _) => Opaque,
        (ns, op) => {
            let ctor = decls
                .variants
                .get(ns)
                .is_some_and(|vs| vs.iter().any(|v| v.name == op));
            if ctor
                || decls.effects.contains_key(ns)
                || crate::lang::typecheck::signature(ns, op, arity).is_some()
            {
                Consume
            } else {
                Opaque
            }
        }
    }
}

/// Linearity of the parts of a container type a lossy builtin may drop.
fn parts_linearity(
    parts: &[Part],
    container: &TypeExpr,
    struct_lin: &BTreeMap<String, Linearity>,
) -> Linearity {
    parts.iter().fold(Linearity::Copyable, |acc, part| {
        let ty = match (part, container) {
            (Part::Elem, TypeExpr::List(t) | TypeExpr::Set(t) | TypeExpr::Pool(t))
            | (Part::Key, TypeExpr::Map(t, _))
            | (Part::Value, TypeExpr::Map(_, t)) => t.as_ref(),
            _ => return acc,
        };
        max_linearity(acc, type_linearity(ty, struct_lin))
    })
}

/// Check the arguments of a builtin whose callback borrows its first `borrows` parameters.
fn check_builtin_args(
    args: &[Expr],
    borrows: usize,
    what: &str,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    use crate::lang::typed_ir::Ty;
    let base = env.inflight.len();
    for arg in args {
        let callback = match lctx.decls.types.expr(arg) {
            Some(Ty::Fn(ps, _)) => Some(ps.iter().map(Ty::surface).collect::<Vec<_>>()),
            _ => None,
        };
        match (arg, callback) {
            (Expr::Lambda { params, body, .. }, Some(types)) => {
                check_frozen_callback(params, &types, borrows, body, env, lctx)?;
            }
            (_, Some(types))
                if types
                    .iter()
                    .take(borrows)
                    .any(|t| type_linearity(t, lctx.struct_lin) != Linearity::Copyable) =>
            {
                return Err(LangError::refusal(
                    "linear-already-consumed",
                    arg.span(),
                    format!("{what} lends its callback values it keeps; pass a closure that only reads them"),
                ));
            }
            _ => {
                let (lin, _) = check_expr_lin(arg, env, lctx)?;
                if lin != Linearity::Copyable {
                    env.inflight.push((lin, arg.span()));
                }
            }
        }
    }
    env.inflight.truncate(base);
    Ok(())
}

/// Enforce the ownership contract ([`builtin_ownership`]) of a qualified call.
fn check_builtin_linearity(
    ns: &str,
    op: &str,
    args: &[Expr],
    span: Span,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let what = format!("`{ns}::{op}`");
    match builtin_ownership(ns, op, args.len(), lctx.decls) {
        Ownership::Borrow => {
            for arg in args {
                check_borrow_arg(arg, &what, env, lctx)?;
            }
            Ok(())
        }
        Ownership::Consume => check_builtin_args(args, 0, &what, env, lctx),
        Ownership::Callback { borrows } => check_builtin_args(args, borrows, &what, env, lctx),
        Ownership::Lossy {
            parts,
            overwrites,
            borrows,
        } => {
            if let Some(first) = args.first()
                && let Some(container) = lctx.decls.types.surface(first)
            {
                let fresh = matches!(
                    first,
                    Expr::QualCall { ns: fns, op: fop, args: Some(empty_args), .. }
                        if fns == ns && fop == "empty" && empty_args.is_empty()
                );
                if !(overwrites && fresh)
                    && parts_linearity(parts, &container, lctx.struct_lin) == Linearity::Linear
                {
                    return Err(LangError::refusal(
                        "linear-cannot-discard",
                        span,
                        format!(
                            "{what} may overwrite or drop `linear` values inside `{container:?}`"
                        ),
                    ));
                }
            }
            check_builtin_args(args, borrows, &what, env, lctx)
        }
        Ownership::Opaque => {
            for arg in args {
                let (lin, _) = check_expr_lin(arg, env, lctx)?;
                if lin != Linearity::Copyable {
                    return Err(LangError::refusal(
                        "linear-cannot-discard",
                        arg.span(),
                        format!("{what} has no ownership contract and cannot take a {lin:?} value"),
                    ));
                }
            }
            Ok(())
        }
    }
}

/// Check call-site type-parameter instantiations of generic functions so linear/affine arguments
/// cannot be duplicated or dropped by polymorphic callees (`fn dup<T>(x: T) -> (T, T)` etc.).
///
/// Each `(callee, linearity ranks)` instantiation body is checked at most once per root check:
/// a key on the current call path is assumed to pass (its own check reports any failure), and a
/// key that already passed is not checked again.
fn check_generic_call_linearity(
    callee: &str,
    args: &[Expr],
    call_expr: &Expr,
    span: Span,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let Some(f) = lctx.decls.functions.get(callee) else {
        return Ok(());
    };
    if f.generic_params.is_empty() {
        return Ok(());
    }
    let type_params = f.generic_param_names();

    let mut subst = BTreeMap::new();
    for (param, arg) in f.params.iter().zip(args) {
        if let Some(arg_ty) = lctx.decls.types.surface(arg) {
            match_type_params(&param.ty, &arg_ty, &type_params, &mut subst);
        }
    }
    if let Some(ret_ty) = lctx.decls.types.surface(call_expr) {
        match_type_params(&f.ret_ty, &ret_ty, &type_params, &mut subst);
    }

    let inst: Vec<(&String, Linearity)> = type_params
        .iter()
        .map(|tp| {
            let lin = subst
                .get(tp)
                .map_or(Linearity::Copyable, |t| type_linearity(t, lctx.struct_lin));
            (tp, lin)
        })
        .collect();
    if inst.iter().all(|(_, lin)| *lin == Linearity::Copyable) {
        return Ok(());
    }
    let key = (
        callee.to_owned(),
        inst.iter().map(|(_, lin)| lin_rank(*lin)).collect::<Vec<_>>(),
    );
    if lctx.visiting_generics.contains(&key) || lctx.generics.verified.borrow().contains(&key) {
        return Ok(());
    }
    let mut test_lin = lctx.generics.base_lin.clone();
    for (tp, lin) in &inst {
        test_lin.insert((*tp).clone(), *lin);
    }
    let mut next_visiting = lctx.visiting_generics.clone();
    next_visiting.insert(key.clone());
    if let Err(err) = check_body_linearity_with_visiting(
        &f.params,
        f.decreases.iter().chain(&f.requires),
        &f.body,
        &test_lin,
        lctx.decls,
        &next_visiting,
        lctx.generics,
    ) {
        let shown = inst
            .iter()
            .map(|(tp, lin)| format!("{tp} = {lin:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(LangError::refusal(
            "linear-generic-violation",
            span,
            format!("cannot instantiate `{callee}` with [{shown}]: {err}"),
        ));
    }
    lctx.generics.verified.borrow_mut().insert(key);
    Ok(())
}

fn match_type_params(
    pattern: &TypeExpr,
    actual: &TypeExpr,
    type_params: &[String],
    subst: &mut BTreeMap<String, TypeExpr>,
) {
    match (pattern, actual) {
        (TypeExpr::MachineStates(p, _), a) => match_type_params(p, a, type_params, subst),
        (p, TypeExpr::MachineStates(a, _)) => match_type_params(p, a, type_params, subst),
        (TypeExpr::Named(name, args), act)
            if args.is_empty() && type_params.iter().any(|tp| tp == name) =>
        {
            subst.entry(name.clone()).or_insert_with(|| act.clone());
        }
        (TypeExpr::Named(n1, a1), TypeExpr::Named(n2, a2)) if n1 == n2 => {
            for (p, a) in a1.iter().zip(a2) {
                match_type_params(p, a, type_params, subst);
            }
        }
        (TypeExpr::Option(p), TypeExpr::Option(a))
        | (TypeExpr::List(p), TypeExpr::List(a))
        | (TypeExpr::Set(p), TypeExpr::Set(a))
        | (TypeExpr::Pool(p), TypeExpr::Pool(a)) => match_type_params(p, a, type_params, subst),
        (TypeExpr::Map(pk, pv), TypeExpr::Map(ak, av))
        | (TypeExpr::Result(pk, pv), TypeExpr::Result(ak, av))
        | (TypeExpr::Tuple(pk, pv, ..), TypeExpr::Tuple(ak, av, ..)) => {
            match_type_params(pk, ak, type_params, subst);
            match_type_params(pv, av, type_params, subst);
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use crate::lang::elaborate_spec;

    const TICKET: &str = "linear struct Ticket { id: Int }
        fn spend(t: Ticket) -> Bool { let Ticket { id } = t; id > 0 }
        fn pass(t: Ticket) -> Ticket { t }\n";

    fn code(src: &str) -> Option<&'static str> {
        elaborate_spec(src).err().and_then(|e| e.refusal_code())
    }

    fn with_ticket(src: &str) -> Option<&'static str> {
        code(&format!("{TICKET}{src}"))
    }

    #[test]
    fn comparing_resources_is_refused() {
        assert_eq!(
            with_ticket("fn same(a: Ticket, b: Ticket) -> Bool { a == b }"),
            Some("linear-cannot-discard")
        );
        assert_eq!(
            code("affine struct Pass { id: Int } fn same(a: Pass, b: Pass) -> Bool { a != b }"),
            Some("affine-unconsumed")
        );
        assert_eq!(
            with_ticket("fn dup(t: Ticket) -> Bool { t == t }"),
            Some("linear-already-consumed")
        );
    }

    #[test]
    fn short_circuit_rhs_is_a_branch() {
        assert_eq!(
            with_ticket("fn leak(flag: Bool, t: Ticket) -> Bool { flag && spend(t) }"),
            Some("linear-unconsumed")
        );
        assert_eq!(
            with_ticket("fn leak(flag: Bool, t: Ticket) -> Bool { flag || spend(t) }"),
            Some("linear-unconsumed")
        );
        assert_eq!(
            with_ticket("fn keep(flag: Bool, t: Ticket) -> Bool { spend(t) && flag }"),
            None
        );
    }

    #[test]
    fn field_of_temporary_resource_is_refused() {
        assert_eq!(
            with_ticket("fn peek(t: Ticket) -> Int { pass(t).id }"),
            Some("linear-cannot-discard")
        );
    }

    #[test]
    fn is_pattern_borrows_its_subject() {
        assert_eq!(
            with_ticket(
                "fn probe(o: Option<Ticket>) -> (Bool, Option<Ticket>) { (o is Option::Some(_), o) }"
            ),
            None
        );
    }

    #[test]
    fn try_cannot_leak_live_resources() {
        assert_eq!(
            with_ticket(
                "fn give(t: Ticket, o: Option<Int>) -> Option<(Int, Ticket)> { Option::Some((o?, t)) }"
            ),
            Some("linear-unconsumed")
        );
    }

    #[test]
    fn struct_update_cannot_overwrite_resource_field() {
        let holder = "struct Holder { tag: Int, tok: Ticket }\n";
        assert_eq!(
            with_ticket(&format!(
                "{holder}fn swap(h: Holder, t: Ticket) -> Holder {{ new Holder {{ ..h, tok: t }} }}"
            )),
            Some("linear-cannot-discard")
        );
        assert_eq!(
            with_ticket(&format!(
                "{holder}fn retag(h: Holder) -> Holder {{ new Holder {{ ..h, tag: 2 }} }}"
            )),
            None
        );
    }

    #[test]
    fn polymorphic_recursion_rechecks_permuted_instantiation() {
        let src = "affine struct Pass { id: Int }
            partial fn sneak<T, U>(n: Int, x: T, y: U) -> Int {
                if n <= 0 { let p = (y, y); discard(x); discard(p); 0 } else { sneak(n - 1, y, x) }
            }
            fn use_it(t: Pass) -> Int { sneak(1, t, 0) }";
        assert_eq!(code(src), Some("linear-generic-violation"));
    }

    /// `c0` .. `c{depth - 1}` each call the next level three times, so an unmemoized
    /// instantiation check visits `3^depth` call paths.
    fn polymorphic_chain(depth: usize, leaf_body: &str) -> String {
        use std::fmt::Write as _;
        let mut src = format!("fn c{depth}<T>(x: T) -> T {{ {leaf_body} }}\n");
        for level in (0..depth).rev() {
            let next = level + 1;
            writeln!(src, "fn c{level}<T>(x: T) -> T {{ c{next}(c{next}(c{next}(x))) }}")
                .expect("writing to a String cannot fail");
        }
        src.push_str("fn use_it(t: Ticket) -> Ticket { c0(t) }\n");
        src
    }

    #[test]
    fn deep_polymorphic_call_chain_checks_each_instantiation_once() {
        let started = std::time::Instant::now();
        let (accepted, refused) = kayo_par::install(|| {
            (
                with_ticket(&polymorphic_chain(20, "x")),
                with_ticket(&polymorphic_chain(20, "discard(x); x")),
            )
        });
        assert_eq!(accepted, None);
        assert_eq!(refused, Some("linear-generic-violation"));
        assert!(
            started.elapsed() < std::time::Duration::from_secs(10),
            "3^20 call paths must collapse to one check per instantiation, took {:?}",
            started.elapsed()
        );
    }

    #[test]
    fn map_insert_and_retain_cannot_drop_linear_keys_or_entries() {
        assert_eq!(
            with_ticket(
                "fn put(m: Map<Ticket, Int>, k: Ticket) -> Map<Ticket, Int> { Map::insert(m, k, 1) }"
            ),
            Some("linear-cannot-discard")
        );
        assert_eq!(
            with_ticket(
                "fn keep(m: Map<Int, Ticket>) -> Map<Int, Ticket> { Map::retain(m, |k, v| spend(v)) }"
            ),
            Some("linear-cannot-discard")
        );
    }

    #[test]
    fn quantifier_elements_are_borrowed() {
        assert_eq!(
            with_ticket(
                "fn all_spent(xs: List<Ticket>) -> (Bool, List<Ticket>) { ((forall t in xs. spend(t)), xs) }"
            ),
            Some("linear-already-consumed")
        );
        assert_eq!(
            with_ticket(
                "fn all_valid(xs: List<Ticket>) -> (Bool, List<Ticket>) { ((exists t in xs. t.id > 0), xs) }"
            ),
            None
        );
        assert_eq!(
            with_ticket(
                "fn after(xs: List<Ticket>) -> (List<Ticket>, Bool) { (xs, (forall t in xs. t.id > 0)) }"
            ),
            Some("linear-already-consumed")
        );
    }

    #[test]
    fn reduce_by_key_cannot_copy_resource_init() {
        assert_eq!(
            with_ticket(
                "fn tally(xs: List<(Int, Int)>, t: Ticket) -> Map<Int, Ticket> { Map::reduce_by_key(xs, t, |acc, d| acc) }"
            ),
            Some("linear-cannot-discard")
        );
        assert_eq!(
            with_ticket(
                "fn tally(xs: List<(Int, Int)>) -> Map<Int, Int> { Map::reduce_by_key(xs, 0, |acc, d| acc + d) }"
            ),
            None
        );
    }

    #[test]
    fn try_cannot_escape_past_an_inflight_operand() {
        assert_eq!(
            with_ticket(
                "fn give(t: Ticket, o: Option<Int>) -> Option<(Ticket, Int)> { Option::Some((t, o?)) }"
            ),
            Some("linear-cannot-discard")
        );
        assert_eq!(
            with_ticket(
                "fn give(t: Ticket, o: Option<Int>) -> Option<(Ticket, Int)> { let n = o?; Option::Some((t, n)) }"
            ),
            Some("linear-unconsumed")
        );
    }

    #[test]
    fn kept_elements_are_lent_to_callbacks() {
        let pass = "affine struct Pass { id: Int }
            fn burn(p: Pass) -> Bool { let Pass { id } = p; id > 0 }\n";
        assert_eq!(
            code(&format!(
                "{pass}fn keep(xs: List<Pass>) -> List<Pass> {{ List::filter(xs, |p| burn(p)) }}"
            )),
            Some("linear-already-consumed")
        );
        assert_eq!(
            code(&format!(
                "{pass}fn keep(xs: List<Pass>) -> List<Pass> {{ List::filter(xs, |p| p.id > 0) }}"
            )),
            None
        );
    }

    #[test]
    fn builtin_ownership_table_fails_closed() {
        use super::{Ownership, builtin_ownership};
        let decls = crate::lang::resolve::Declarations::default();
        for (ns, op) in [("List", "tail"), ("Map", "keys"), ("Set", "remove"), ("Nope", "op")] {
            assert_eq!(builtin_ownership(ns, op, 1, &decls), Ownership::Opaque, "{ns}::{op}");
        }
        assert_eq!(builtin_ownership("Pool", "spawn", 2, &decls), Ownership::Consume);
        assert_eq!(builtin_ownership("U8", "wrapping_add", 2, &decls), Ownership::Consume);
        assert_eq!(builtin_ownership("Map", "contains", 2, &decls), Ownership::Borrow);
        assert_eq!(
            builtin_ownership("Map", "map_step", 2, &decls),
            Ownership::Callback { borrows: 1 }
        );
        assert_eq!(
            builtin_ownership("List", "sort_by", 2, &decls),
            Ownership::Callback { borrows: 2 }
        );
        assert!(matches!(
            builtin_ownership("List", "filter", 2, &decls),
            Ownership::Lossy { borrows: 1, .. }
        ));
    }

    #[test]
    fn pool_members_must_be_copyable() {
        let holder = "machine Holder { tapes { slot: Option<Ticket>, done: Bool }
            rule finish { done: false => true, } }\n";
        assert_eq!(
            with_ticket(&format!(
                "{holder}machine Farm {{ tapes {{ members: Pool<Holder>, n: Int }}
                    rule tick {{ n: k => k + 1, }} }}"
            )),
            Some("pool-member-not-copyable")
        );
    }

    #[test]
    fn guarded_rule_cannot_take_an_owned_input() {
        let vault = |guard: &str| {
            format!(
                "machine Vault {{ tapes {{ total: Int }}
                    rule deposit(t: Ticket) {{ total: n => if spend(t) {{ n + 1 }} else {{ n }}, }} {guard} }}"
            )
        };
        assert_eq!(
            with_ticket(&vault("where { requires t.id > 0; }")),
            Some("guarded-rule-owned-input")
        );
        assert_ne!(with_ticket(&vault("")), Some("guarded-rule-owned-input"));
    }

    #[test]
    fn handle_arm_state_payload_is_borrowed() {
        let waiter = "fn id_of(t: Ticket) -> Int { let Ticket { id } = t; id }
            machine W {
                tapes { a: Int }
                states { Run, Wait { tk: Ticket }, terminal Done }
                rule ask: Run -> Wait { tk: new Ticket { id: 1 } } { a: av => av, }
                rule feed(x: Int): Wait { tk } -> Done { a: av => av + x + id_of(tk), }
            }\n";
        let run = |arm: &str| {
            with_ticket(&format!(
                "{waiter}test t {{ let r = W::run({{ a: 1 }}) handle {{ Wait {{ tk }} => {arm}, }}; r.last.tapes.a }}"
            ))
        };
        assert_eq!(run("feed(id_of(tk))"), Some("linear-already-consumed"));
        assert_eq!(run("feed(tk.id)"), None);
    }
}
