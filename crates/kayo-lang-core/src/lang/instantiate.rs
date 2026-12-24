#![forbid(unsafe_code)]
//! Monomorphization of generic and const-`Nat` machines and functions.
//!
//! [`CoreProgram::instantiate`] copies each requested template `Decl<args>` into a concrete
//! declaration named by [`InstantiationSpec::mangled_name`], substitutes the arguments for the
//! template's generic parameters, rewrites every closed reference `Decl<args>` to the instance,
//! drops instantiated machine templates, and reseals the result for the Native and Z3 backends.
//! The polymorphic [`CoreProgram`] itself is left untouched for Lean.

use super::ast::{ConstNatExpr, DeclNamespace, TypeExpr};
use super::core_ir::{
    CoreFieldPat, CoreGenericArg, CoreGenericParam, CoreLaw, CoreMachine, CoreProgram, CoreProgramData, CoreTy,
    MachineRef,
    CtorOwner, Expr, FnDecl, GrammarItem, LawBody, Pat, QualTarget, VariantKind, WhereClause,
};
use super::kinds;
use super::span::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

/// Upper bound on the machine instances one [`CoreProgram::instantiate`] call may create.
///
/// The `polymorphic-const-recursion` check makes the reachable instance set finite; the bound
/// turns any residual unbounded chain into a refusal instead of a hang.
pub const MAX_INSTANCES: usize = 4096;

/// One requested instantiation `name<args>` of a generic declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstantiationSpec {
    /// Namespace of the template: [`DeclNamespace::Machine`] or [`DeclNamespace::Value`].
    pub ns: DeclNamespace,
    /// Template name.
    pub name: String,
    /// Closed generic arguments, one per template parameter.
    pub args: Vec<TypeExpr>,
}

impl InstantiationSpec {
    /// `machine name<args>`.
    #[must_use]
    pub fn machine(name: impl Into<String>, args: Vec<TypeExpr>) -> Self {
        Self {
            ns: DeclNamespace::Machine,
            name: name.into(),
            args,
        }
    }

    /// `fn name<args>`.
    #[must_use]
    pub fn function(name: impl Into<String>, args: Vec<TypeExpr>) -> Self {
        Self {
            ns: DeclNamespace::Value,
            name: name.into(),
            args,
        }
    }

    /// Identifier of the concrete instance: `ZkBatchedGb<2>` becomes `ZkBatchedGb__2`.
    #[must_use]
    pub fn mangled_name(&self) -> String {
        let mut out = self.name.clone();
        for a in &self.args {
            out.push_str("__");
            mangle_ty(a, &mut out);
        }
        out
    }

    /// Every closed instantiation of a generic machine named by a type in `program` outside the
    /// generic templates themselves, in declaration order.
    #[must_use]
    pub fn closed_uses(program: &CoreProgramData) -> Vec<Self> {
        let generic: BTreeSet<&str> = program
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty())
            .map(|m| m.name.as_str())
            .collect();
        if generic.is_empty() {
            return Vec::new();
        }
        let mut out: Vec<Self> = Vec::new();
        for (t, params) in declared_types_mut(&mut program.clone()) {
            let params = CoreGenericParam::names(params);
            visit_named(t, &mut |n, args| {
                let spec = Self::machine(n, args.to_vec());
                if generic.contains(n)
                    && !args.is_empty()
                    && args.iter().all(|a| is_closed(a, &params))
                    && !out.contains(&spec)
                {
                    out.push(spec);
                }
            });
        }
        out
    }
}

/// `true` when [`CoreProgram::instantiate`] changes `program` even without a requested instance:
/// some `struct` or `enum` has a parameter that index erasure removes.
///
/// [`InstantiationSpec::closed_uses`] reports only generic machines, so an empty result does not
/// imply that a backend can compile `program` as it is.
#[must_use]
pub fn has_index_params(program: &CoreProgramData) -> bool {
    !index_params(program).is_empty()
}

/// Appends an injective identifier spelling of `t`.
///
/// Every `_` of a declared name is written `_u`; `_o`, `_c` and `_e` open, separate and close the
/// arguments of an applied type, so nesting is recoverable and `M<B<C>>` never meets `M<B_C>`.
fn mangle_ty(t: &TypeExpr, out: &mut String) {
    match t {
        TypeExpr::ConstNat(e) => match e.is_lit() {
            Some(n) => out.push_str(&n.to_string()),
            None => out.push_str(&e.to_string().replace(' ', "")),
        },
        TypeExpr::Named(n, args) => {
            let head = n.replace('_', "_u");
            if args.is_empty() {
                out.push_str(&head);
            } else {
                wrap(&head, args, out);
            }
        }
        TypeExpr::Option(x) => wrap("Option", [&**x], out),
        TypeExpr::List(x) => wrap("List", [&**x], out),
        TypeExpr::Set(x) => wrap("Set", [&**x], out),
        TypeExpr::Pool(x) => wrap("Pool", [&**x], out),
        TypeExpr::Trace(x) => wrap("Trace", [&**x], out),
        TypeExpr::Result(a, b) => wrap("Result", [&**a, &**b], out),
        TypeExpr::Map(a, b) => wrap("Map", [&**a, &**b], out),
        TypeExpr::Tuple(..) => {
            let mut elems = Vec::new();
            let mut cur = t;
            while let TypeExpr::Tuple(a, b, flat) = cur {
                elems.push(&**a);
                cur = b;
                if !flat {
                    break;
                }
            }
            elems.push(cur);
            wrap("Tuple", elems, out);
        }
        TypeExpr::Unit => out.push_str("Unit"),
        TypeExpr::Bool => out.push_str("Bool"),
        TypeExpr::U8 => out.push_str("U8"),
        TypeExpr::U16 => out.push_str("U16"),
        TypeExpr::U32 => out.push_str("U32"),
        TypeExpr::U64 => out.push_str("U64"),
        TypeExpr::I64 => out.push_str("I64"),
        TypeExpr::U256 => out.push_str("U256"),
        TypeExpr::F32 => out.push_str("F32"),
        TypeExpr::F64 => out.push_str("F64"),
        TypeExpr::Int => out.push_str("Int"),
        TypeExpr::Str => out.push_str("Str"),
        TypeExpr::Bytes => out.push_str("Bytes"),
    }
}

fn wrap<'t>(head: &str, args: impl IntoIterator<Item = &'t TypeExpr>, out: &mut String) {
    out.push_str(head);
    for (i, a) in args.into_iter().enumerate() {
        out.push_str(if i == 0 { "_o" } else { "_c" });
        mangle_ty(a, out);
    }
    out.push_str("_e");
}

/// `true` when `t` mentions no const-`Nat` variable and none of the type parameters `params`.
pub(super) fn is_closed(t: &TypeExpr, params: &[String]) -> bool {
    match t {
        TypeExpr::ConstNat(e) => e.is_closed(),
        TypeExpr::Named(n, args) => {
            !params.contains(n) && args.iter().all(|a| is_closed(a, params))
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => is_closed(x, params),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            is_closed(a, params) && is_closed(b, params)
        }
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes => true,
    }
}

fn visit_named(t: &TypeExpr, f: &mut dyn FnMut(&str, &[TypeExpr])) {
    match t {
        TypeExpr::Named(n, args) => {
            f(n, args);
            for a in args {
                visit_named(a, f);
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => visit_named(x, f),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            visit_named(a, f);
            visit_named(b, f);
        }
        TypeExpr::ConstNat(_)
        | TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes => {}
    }
}

/// Substitutes generic parameters in a surface type and evaluates closed const-`Nat` forms.
struct Subst {
    names: Vec<String>,
    args: Vec<TypeExpr>,
    nats: BTreeMap<String, u64>,
}

impl Subst {
    fn new(
        template: &str,
        params: &[CoreGenericParam],
        args: &[TypeExpr],
    ) -> Result<Self, LangError> {
        if params.len() != args.len() {
            return Err(malformed(format!(
                "`{template}` expects {} generic argument(s), found {}",
                params.len(),
                args.len()
            )));
        }
        let mut nats = BTreeMap::new();
        for (p, a) in params.iter().zip(args) {
            match (p, a) {
                (CoreGenericParam::ConstNat { name, .. }, TypeExpr::ConstNat(e)) => {
                    super::resolve::check_closed_nat(e).map_err(|x| x.at(Span::default()))?;
                    let n = e.is_lit().ok_or_else(|| {
                        malformed(format!(
                            "`{template}` const argument `{name}` = `{e}` is not closed"
                        ))
                    })?;
                    nats.insert(name.clone(), n);
                }
                (CoreGenericParam::Type { .. }, a) if !matches!(a, TypeExpr::ConstNat(_)) => {}
                (p, a) => {
                    return Err(malformed(format!(
                        "`{template}` parameter `{}` cannot take argument `{a:?}`",
                        p.name()
                    )));
                }
            }
        }
        Ok(Self {
            names: params.iter().map(|p| p.name().to_owned()).collect(),
            args: args.to_vec(),
            nats,
        })
    }

    fn ty(&self, t: &mut TypeExpr) -> Result<(), LangError> {
        super::resolve::substitute(t, &self.names, &self.args).map_err(|e| e.at(Span::default()))
    }

    /// Instantiated spelling of a rigid const-`Nat` index rendered as `CoreTy::TypeParam`.
    fn nat_param(&self, rendered: &str, forms: &BTreeMap<String, ConstNatExpr>) -> Option<String> {
        let form = forms.get(rendered)?;
        form.eval(&self.nats).map(|n| n.to_string())
    }
}

/// Converts a closed surface type argument into the Core type the checker assigns to it.
fn core_ty(t: &TypeExpr, data: &CoreProgramData) -> CoreTy {
    let bx = |t: &TypeExpr| Box::new(core_ty(t, data));
    match t {
        TypeExpr::Unit => CoreTy::Unit,
        TypeExpr::Bool => CoreTy::Bool,
        TypeExpr::Str => CoreTy::Str,
        TypeExpr::Bytes => CoreTy::Bytes,
        TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::Int
        | TypeExpr::U256 => CoreTy::Int(super::core_ir::IntWidth::from_type(t)),
        TypeExpr::F32 => CoreTy::Float(super::core_ir::FloatWidth::F32),
        TypeExpr::F64 => CoreTy::Float(super::core_ir::FloatWidth::F64),
        TypeExpr::Option(x) => CoreTy::Option(bx(x)),
        TypeExpr::List(x) => CoreTy::List(bx(x)),
        TypeExpr::Set(x) => CoreTy::Set(bx(x)),
        TypeExpr::Result(a, b) => CoreTy::Result(bx(a), bx(b)),
        TypeExpr::Map(a, b) => CoreTy::Map(bx(a), bx(b)),
        TypeExpr::Tuple(a, b, _) => CoreTy::Pair(bx(a), bx(b)),
        TypeExpr::Trace(x) => match x.as_ref() {
            TypeExpr::Named(n, _) => CoreTy::Trace(MachineRef::plain(n.clone())),
            other => CoreTy::List(Box::new(core_ty(other, data))),
        },
        TypeExpr::Pool(x) => match x.as_ref() {
            TypeExpr::Named(n, _) => CoreTy::Struct(format!("Pool__{n}"), vec![]),
            other => core_ty(other, data),
        },
        TypeExpr::ConstNat(e) => CoreTy::TypeParam(e.to_string()),
        TypeExpr::Named(n, args) => {
            let args = args.iter().map(|a| core_ty(a, data)).collect();
            if data.enums.iter().any(|e| &e.name == n) {
                CoreTy::Enum(n.clone(), args)
            } else if data.machines.iter().any(|m| &m.name == n) {
                CoreTy::Struct(format!("{n}__Inst"), vec![])
            } else {
                CoreTy::Struct(n.clone(), args)
            }
        }
    }
}

/// In-place rewriting of the Core types and declaration names of one instance.
struct Rewriter<'s> {
    /// Template name and instance name (self references inside a machine instance).
    rename: Option<(&'s str, &'s str)>,
    /// Type parameter name to Core type.
    types: BTreeMap<String, CoreTy>,
    /// Rendered const-`Nat` form to its instantiated spelling.
    nats: BTreeMap<String, String>,
    /// `struct` or `enum` name to the parameters that survive index erasure.
    kept: Kept,
}

/// Declaration name to one flag per parameter; `false` for an erased index.
type Kept = BTreeMap<String, Vec<bool>>;

fn retain_kept<T>(kept: &Kept, name: &str, args: &mut Vec<T>) {
    if let Some(flags) = kept.get(name)
        && flags.len() == args.len()
    {
        let mut flags = flags.iter();
        args.retain(|_| flags.next().copied().unwrap_or(true));
    }
}

impl Rewriter<'_> {
    fn name(&self, n: &mut String) {
        if let Some((from, to)) = self.rename {
            if n == from {
                to.clone_into(n);
            } else if let Some(suffix) = n.strip_prefix(from)
                && suffix.starts_with("__")
            {
                *n = format!("{to}{suffix}");
            }
        }
    }

    fn ty(&self, t: &mut CoreTy) {
        match t {
            CoreTy::TypeParam(p) => {
                if let Some(c) = self.types.get(p.as_str()) {
                    *t = c.clone();
                } else if let Some(n) = self.nats.get(p.as_str()) {
                    *p = n.clone();
                }
            }
            CoreTy::MachineState(m) | CoreTy::Trace(m) | CoreTy::Step(m) | CoreTy::Tapes(m) => {
                self.name(&mut m.name);
                self.generic_args(&mut m.args);
            }
            CoreTy::Struct(n, args) | CoreTy::Enum(n, args) => {
                retain_kept(&self.kept, n, args);
                self.name(n);
                for a in args {
                    self.ty(a);
                }
            }
            CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
                self.ty(a);
                self.ty(b);
            }
            CoreTy::List(x) | CoreTy::Option(x) | CoreTy::Set(x) => self.ty(x),
            CoreTy::Unit
            | CoreTy::Bool
            | CoreTy::Str
            | CoreTy::Bytes
            | CoreTy::Int(_)
            | CoreTy::Float(_) => {}
            CoreTy::Nat(e) => self.nat(e),
        }
    }

    /// Instantiates a const-`Nat` index that [`Self::nats`] closes.
    fn nat(&self, e: &mut ConstNatExpr) {
        if let Some(lit) = self
            .nats
            .get(&e.to_string())
            .and_then(|n| n.parse().ok())
            .and_then(ConstNatExpr::lit)
        {
            *e = lit;
        }
    }

    fn generic_args(&self, args: &mut [CoreGenericArg]) {
        for arg in args {
            match arg {
                CoreGenericArg::Type(t) => self.ty(t),
                CoreGenericArg::Nat(e) => self.nat(e),
            }
        }
    }

    fn owner_name(&self, owner: CtorOwner, n: &mut String) {
        if owner == CtorOwner::MachineState {
            self.name(n);
        }
    }

    fn pat(&self, p: &mut Pat) {
        match p {
            Pat::Ctor {
                enum_name,
                owner,
                args,
                ..
            } => {
                self.owner_name(*owner, enum_name);
                for a in args {
                    self.pat(a);
                }
            }
            Pat::CtorStruct {
                enum_name,
                owner,
                fields,
                ..
            } => {
                self.owner_name(*owner, enum_name);
                self.field_pats(fields);
            }
            Pat::Struct { fields, .. } => self.field_pats(fields),
            Pat::At(_, x) | Pat::Some(x) | Pat::Ok(x) | Pat::Err(x) | Pat::ListSingle(x) => {
                self.pat(x);
            }
            Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
                self.pat(a);
                self.pat(b);
            }
            Pat::Wild
            | Pat::Int(_)
            | Pat::BigZ(_)
            | Pat::U256(_)
            | Pat::Float(..)
            | Pat::Bool(_)
            | Pat::Str(_)
            | Pat::Bind(_)
            | Pat::EqVar(_)
            | Pat::None
            | Pat::Bits(_)
            | Pat::ListEmpty => {}
        }
    }

    fn field_pats(&self, fields: &mut [CoreFieldPat]) {
        for f in fields {
            if let CoreFieldPat::Named(_, p) = f {
                self.pat(p);
            }
        }
    }

    fn expr(&self, e: &mut Expr) {
        self.ty(ty_mut(e));
        match e {
            Expr::MachineInit { machine, .. } | Expr::MachineRun { machine, .. } => {
                self.name(machine);
            }
            Expr::QualCall {
                ns, owner, target, ..
            } => {
                if let Some(o) = owner {
                    self.owner_name(*o, ns);
                }
                if let QualTarget::Ctor {
                    enum_name, owner, ..
                } = target
                {
                    self.owner_name(*owner, enum_name);
                }
            }
            Expr::CtorStruct {
                enum_name, owner, ..
            } => self.owner_name(*owner, enum_name),
            Expr::Match { arms, .. } => arms.iter_mut().for_each(|(p, _)| self.pat(p)),
            Expr::Let { pat, ty, .. } => {
                self.pat(pat);
                if let Some(t) = ty {
                    erase_type(t, &self.kept);
                }
            }
            Expr::IsPat { pat, .. } => self.pat(pat),
            _ => {}
        }
        super::core_ir::for_each_child_mut(e, &mut |c| self.expr(c));
    }

    fn machine(&self, m: &mut CoreMachine) {
        for r in &mut m.rules {
            if let Some(st) = &mut r.state_trans {
                self.expr(&mut st.to);
            }
            for d in &mut r.diffs {
                self.pat(&mut d.pat);
                if let Some(a) = &mut d.after {
                    self.expr(a);
                }
            }
            for wc in &mut r.where_clauses {
                match wc {
                    WhereClause::Requires(x) | WhereClause::Emit(x) => self.expr(x),
                    WhereClause::Let(p, x) => {
                        self.pat(p);
                        self.expr(x);
                    }
                }
            }
            if let Some(x) = &mut r.ret_expr {
                self.expr(x);
            }
        }
    }
}

/// Mutable access to the checked result type of `e` (mirrors [`Expr::ty`]).
fn ty_mut(e: &mut Expr) -> &mut CoreTy {
    match e {
        Expr::Unconstrained(result_ty)
        | Expr::Unit(.., result_ty)
        | Expr::Int(.., result_ty)
        | Expr::BigInt(.., result_ty)
        | Expr::Float(.., result_ty)
        | Expr::Bool(.., result_ty)
        | Expr::Str(.., result_ty)
        | Expr::Var(.., result_ty)
        | Expr::Const(.., result_ty)
        | Expr::Coerce { result_ty, .. }
        | Expr::Tuple(.., result_ty)
        | Expr::Quantifier { result_ty, .. }
        | Expr::Some(.., result_ty)
        | Expr::None(.., result_ty)
        | Expr::Ok(.., result_ty)
        | Expr::Err(.., result_ty)
        | Expr::MachineInit { result_ty, .. }
        | Expr::MachineRun { result_ty, .. }
        | Expr::ListFold { result_ty, .. }
        | Expr::QualCall { result_ty, .. }
        | Expr::CtorStruct { result_ty, .. }
        | Expr::StructLit { result_ty, .. }
        | Expr::List(.., result_ty)
        | Expr::ListCons { result_ty, .. }
        | Expr::Call { result_ty, .. }
        | Expr::MethodCall { result_ty, .. }
        | Expr::Field { result_ty, .. }
        | Expr::Try(.., result_ty)
        | Expr::Assert { result_ty, .. }
        | Expr::Let { result_ty, .. }
        | Expr::If { result_ty, .. }
        | Expr::Match { result_ty, .. }
        | Expr::TemporalMatch { result_ty, .. }
        | Expr::Unary { result_ty, .. }
        | Expr::Binary { result_ty, .. }
        | Expr::IsPat { result_ty, .. } => result_ty,
    }
}

/// Every const-`Nat` form appearing in `t`, keyed by its rendered spelling.
fn nat_forms(t: &TypeExpr, out: &mut BTreeMap<String, ConstNatExpr>) {
    match t {
        TypeExpr::ConstNat(e) => {
            out.insert(e.to_string(), e.clone());
        }
        TypeExpr::Named(_, args) => args.iter().for_each(|a| nat_forms(a, out)),
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => nat_forms(x, out),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            nat_forms(a, out);
            nat_forms(b, out);
        }
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes => {}
    }
}

/// Every surface type declared by a machine (abi header, emits, tapes, states, rule signatures).
fn machine_types_mut(m: &mut CoreMachine) -> Vec<&mut TypeExpr> {
    let mut out: Vec<&mut TypeExpr> = Vec::new();
    out.extend(m.abi.iter_mut());
    out.extend(m.emits.iter_mut());
    out.extend(m.tapes.iter_mut().map(|t| &mut t.ty));
    for v in &mut m.states {
        match &mut v.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(ts) => out.extend(ts.iter_mut()),
            VariantKind::Struct(fs) => out.extend(fs.iter_mut().map(|f| &mut f.ty)),
        }
    }
    for r in &mut m.rules {
        out.extend(r.input.iter_mut().map(|(_, t)| t));
        out.extend(r.extra_inputs.iter_mut().map(|(_, t)| t));
        out.extend(r.ret_ty.iter_mut());
    }
    out
}

/// Every expression of the rules of `m`.
fn machine_exprs_mut(m: &mut CoreMachine) -> Vec<&mut Expr> {
    let mut out: Vec<&mut Expr> = Vec::new();
    for r in &mut m.rules {
        out.extend(r.state_trans.iter_mut().map(|st| &mut st.to));
        out.extend(r.diffs.iter_mut().filter_map(|d| d.after.as_mut()));
        out.extend(r.where_clauses.iter_mut().map(|wc| match wc {
            WhereClause::Requires(x) | WhereClause::Emit(x) | WhereClause::Let(_, x) => x,
        }));
        out.extend(r.ret_expr.iter_mut());
    }
    out
}

/// Every expression of `f`.
fn fn_exprs_mut(f: &mut FnDecl) -> impl Iterator<Item = &mut Expr> {
    f.requires
        .iter_mut()
        .chain(f.decreases.iter_mut())
        .chain([&mut f.body])
}

/// Applies `f` to every `let` annotation in `e`.
fn visit_let_types(e: &mut Expr, f: &mut dyn FnMut(&mut TypeExpr)) {
    if let Expr::Let { ty: Some(t), .. } = e {
        f(t);
    }
    super::core_ir::for_each_child_mut(e, &mut |c| visit_let_types(c, f));
}

/// Substitutes the generic parameters in every `let` annotation of `exprs` and redirects it,
/// recording the const-`Nat` forms it mentions.
fn instantiate_let_types<'e>(
    exprs: impl IntoIterator<Item = &'e mut Expr>,
    subst: &Subst,
    forms: &mut BTreeMap<String, ConstNatExpr>,
    generic: &BTreeSet<String>,
    queue: &mut Vec<InstantiationSpec>,
) -> Result<(), LangError> {
    let mut result = Ok(());
    for e in exprs {
        visit_let_types(e, &mut |t| {
            nat_forms(t, forms);
            if result.is_ok() {
                result = subst.ty(t);
                redirect(t, &[], generic, queue);
            }
        });
    }
    result
}

/// Rewrites closed references `G<args>` to generic machines into their instance names, queueing
/// every reference not yet instantiated.
fn redirect(
    t: &mut TypeExpr,
    params: &[String],
    generic: &BTreeSet<String>,
    queue: &mut Vec<InstantiationSpec>,
) {
    match t {
        TypeExpr::Named(n, args) => {
            for a in args.iter_mut() {
                redirect(a, params, generic, queue);
            }
            if generic.contains(n.as_str())
                && !args.is_empty()
                && args.iter().all(|a| is_closed(a, params))
            {
                let spec = InstantiationSpec::machine(n.clone(), std::mem::take(args));
                *n = spec.mangled_name();
                queue.push(spec);
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => redirect(x, params, generic, queue),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            redirect(a, params, generic, queue);
            redirect(b, params, generic, queue);
        }
        TypeExpr::ConstNat(_)
        | TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes => {}
    }
}

fn instantiate_machine(
    template: &CoreMachine,
    spec: &InstantiationSpec,
    data: &CoreProgramData,
    generic: &BTreeSet<String>,
    queue: &mut Vec<InstantiationSpec>,
) -> Result<CoreMachine, LangError> {
    let subst = Subst::new(&template.name, &template.generic_params, &spec.args)?;
    let mangled = spec.mangled_name();
    let mut m = template.clone();
    let mut forms = BTreeMap::new();
    for t in machine_types_mut(&mut m) {
        nat_forms(t, &mut forms);
        subst.ty(t)?;
        redirect(t, &[], generic, queue);
    }
    instantiate_let_types(machine_exprs_mut(&mut m), &subst, &mut forms, generic, queue)?;
    let rewriter = Rewriter {
        rename: Some((template.name.as_str(), mangled.as_str())),
        types: template
            .generic_params
            .iter()
            .zip(&spec.args)
            .filter(|(p, _)| matches!(p, CoreGenericParam::Type { .. }))
            .map(|(p, a)| (p.name().to_owned(), core_ty(a, data)))
            .collect(),
        nats: forms
            .keys()
            .filter_map(|k| subst.nat_param(k, &forms).map(|v| (k.clone(), v)))
            .collect(),
        kept: Kept::new(),
    };
    rewriter.machine(&mut m);
    m.name = mangled;
    m.generic_params.clear();
    Ok(m)
}

fn instantiate_fn(
    template: &FnDecl,
    spec: &InstantiationSpec,
    data: &CoreProgramData,
    generic: &BTreeSet<String>,
    queue: &mut Vec<InstantiationSpec>,
) -> Result<FnDecl, LangError> {
    let params: Vec<CoreGenericParam> = template
        .generic_params
        .iter()
        .zip(&spec.args)
        .map(|(p, a)| match (p, a) {
            (CoreGenericParam::Type { name, .. }, TypeExpr::ConstNat(_)) => {
                CoreGenericParam::ConstNat {
                    name: name.clone(),
                    min: 0,
                }
            }
            _ => p.clone(),
        })
        .collect();
    if template.generic_params.len() != spec.args.len() {
        return Err(malformed(format!(
            "`fn {}` expects {} generic argument(s), found {}",
            template.name,
            template.generic_params.len(),
            spec.args.len()
        )));
    }
    let subst = Subst::new(&template.name, &params, &spec.args)?;
    let mut f = template.clone();
    let mut forms = BTreeMap::new();
    for t in f
        .params
        .iter_mut()
        .map(|p| &mut p.ty)
        .chain([&mut f.ret_ty])
    {
        nat_forms(t, &mut forms);
        subst.ty(t)?;
        redirect(t, &[], generic, queue);
    }
    instantiate_let_types(fn_exprs_mut(&mut f), &subst, &mut forms, generic, queue)?;
    let rewriter = Rewriter {
        rename: None,
        types: params
            .iter()
            .zip(&spec.args)
            .filter(|(p, _)| matches!(p, CoreGenericParam::Type { .. }))
            .map(|(p, a)| (p.name().to_owned(), core_ty(a, data)))
            .collect(),
        nats: forms
            .keys()
            .filter_map(|k| subst.nat_param(k, &forms).map(|v| (k.clone(), v)))
            .chain(subst.nats.iter().map(|(k, v)| (k.clone(), v.to_string())))
            .collect(),
        kept: Kept::new(),
    };
    fn_exprs_mut(&mut f).for_each(|e| rewriter.expr(e));
    f.name = spec.mangled_name();
    f.generic_params.clear();
    Ok(f)
}

impl CoreProgram {
    /// Monomorphizes the requested generic machines and functions into concrete declarations and
    /// reseals the result for the Native and Z3 backends.
    ///
    /// Each spec `name<args>` adds the instance [`InstantiationSpec::mangled_name`]; machine
    /// instances transitively instantiate every closed generic machine their own types name.
    /// Closed references `G<args>` anywhere in the program are redirected to their instances and
    /// every instantiated generic machine template is removed. A law over the steps or runs of a
    /// template is copied per instance, and const-`Nat` indices of structs and enums are erased.
    /// Generic `fn` templates are kept, as Native and Z3 already handle type-parametric functions.
    ///
    /// # Errors
    ///
    /// Returns [`LangError::Backend`] for a malformed request: an unknown or non-generic template,
    /// an argument count or kind mismatch, or an open const argument. In source, the checker
    /// refuses the count and kind mismatches with `type-mismatch`.
    ///
    /// Returns a refusal for a const argument without a value in range (`const-nat-out-of-range`,
    /// which the checker also refuses in declaration interfaces), for more than [`MAX_INSTANCES`]
    /// machine instances (`polymorphic-const-recursion`), an instance name that is already declared
    /// (`instantiate-name-collision`), a declaration outside the templates that names an instance
    /// with open arguments (`instantiate-open-argument`), or any Core-IR invariant violated by the
    /// result.
    pub fn instantiate(&self, insts: &[InstantiationSpec]) -> Result<Self, LangError> {
        let data: &CoreProgramData = self;
        let generic: BTreeSet<String> = data
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty())
            .map(|m| m.name.clone())
            .collect();
        let mut draft = data.clone();
        let mut queue: Vec<InstantiationSpec> = Vec::new();
        let mut fn_instances = Vec::new();
        for spec in insts {
            match spec.ns {
                DeclNamespace::Machine if generic.contains(&spec.name) => queue.push(spec.clone()),
                DeclNamespace::Value => {
                    let template = data
                        .fns
                        .iter()
                        .find(|f| f.name == spec.name && !f.generic_params.is_empty())
                        .ok_or_else(|| unknown(spec))?;
                    fn_instances
                        .push((spec, instantiate_fn(template, spec, data, &generic, &mut queue)?));
                }
                _ => return Err(unknown(spec)),
            }
        }
        for (t, params) in declared_types_mut(&mut draft) {
            redirect(t, &CoreGenericParam::names(params), &generic, &mut queue);
        }
        let mut done: BTreeMap<String, (InstantiationSpec, CoreMachine)> = BTreeMap::new();
        while let Some(spec) = queue.pop() {
            let mangled = spec.mangled_name();
            if let Some((first, _)) = done.get(&mangled) {
                if *first != spec {
                    return Err(collision(&mangled));
                }
                continue;
            }
            if done.len() >= MAX_INSTANCES {
                return Err(LangError::refusal(
                    "polymorphic-const-recursion",
                    Span::default(),
                    format!(
                        "monomorphization exceeded {MAX_INSTANCES} machine instances at `{mangled}`"
                    ),
                ));
            }
            let template = data
                .machines
                .iter()
                .find(|m| m.name == spec.name)
                .ok_or_else(|| unknown(&spec))?;
            let inst = instantiate_machine(template, &spec, data, &generic, &mut queue)?;
            if declares(data, &mangled) {
                return Err(collision(&mangled));
            }
            done.insert(mangled, (spec, inst));
        }
        let mut instances: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (mangled, (spec, _)) in &done {
            instances
                .entry(spec.name.clone())
                .or_default()
                .push(mangled.clone());
            inherit_ownership(&mut draft, DeclNamespace::Machine, &spec.name, mangled);
        }
        draft.machines.retain(|m| !instances.contains_key(&m.name));
        draft.machines.extend(done.into_values().map(|(_, m)| m));
        specialize_all_laws(&mut draft, &instances);
        for (spec, f) in fn_instances {
            if draft.fns.contains(&f) {
                continue;
            }
            if declares(&draft, &f.name) {
                return Err(collision(&f.name));
            }
            inherit_ownership(&mut draft, DeclNamespace::Value, &spec.name, &f.name);
            draft.fns.push(f);
        }
        let mut open = None;
        for (t, _) in declared_types_mut(&mut draft) {
            visit_named(t, &mut |n, args| {
                if instances.contains_key(n) {
                    open.get_or_insert_with(|| InstantiationSpec::machine(n, args.to_vec()));
                }
            });
        }
        if let Some(spec) = open {
            return Err(LangError::refusal(
                "instantiate-open-argument",
                Span::default(),
                format!(
                    "a declaration outside the templates names `{}` with open arguments {:?}",
                    spec.name, spec.args
                ),
            ));
        }
        erase_indices(&mut draft);
        Self::seal(draft)
    }
}

fn law_types_mut(laws: &mut [CoreLaw]) -> impl Iterator<Item = &mut TypeExpr> {
    laws.iter_mut().flat_map(|l| match &mut l.body {
        LawBody::ForallVal { params, .. } => params.iter_mut().map(|p| &mut p.ty).collect(),
        LawBody::Expr(_) | LawBody::Steps { .. } | LawBody::Runs { .. } => Vec::new(),
    })
}

/// Every surface type written by a declaration that is not itself a generic machine or
/// refinement template, with the type parameters in scope.
fn declared_types_mut(draft: &mut CoreProgramData) -> Vec<(&mut TypeExpr, &[CoreGenericParam])> {
    const NONE: &[CoreGenericParam] = &[];
    let mut out: Vec<(&mut TypeExpr, &[CoreGenericParam])> = Vec::new();
    let mut closed: Vec<&mut TypeExpr> = Vec::new();
    for r in &mut draft.refinements {
        if r.generic_params.is_empty() {
            closed.extend([&mut r.impl_ty, &mut r.spec_ty]);
        }
    }
    for r in &mut draft.relations {
        closed.extend(r.params.iter_mut().map(|p| &mut p.ty));
    }
    for f in &mut draft.fns {
        let scope = f.generic_params.as_slice();
        out.extend(f.params.iter_mut().map(|p| (&mut p.ty, scope)));
        out.push((&mut f.ret_ty, scope));
    }
    for m in &mut draft.machines {
        if m.generic_params.is_empty() {
            closed.extend(machine_types_mut(m));
        }
    }
    for s in &mut draft.structs {
        let scope = s.generic_params.as_slice();
        out.extend(s.fields.iter_mut().map(|f| (&mut f.ty, scope)));
    }
    for e in &mut draft.enums {
        let scope = e.generic_params.as_slice();
        for v in &mut e.variants {
            match &mut v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(ts) => out.extend(ts.iter_mut().map(|t| (t, scope))),
                VariantKind::Struct(fs) => {
                    out.extend(fs.iter_mut().map(|f| (&mut f.ty, scope)));
                }
            }
        }
    }
    closed.extend(draft.consts.iter_mut().map(|c| &mut c.ty));
    for i in draft.hooks.iter_mut().chain(&mut draft.abis) {
        // An `abi` with parameters is a template that its implementing machines apply.
        if !i.generic_params.is_empty() {
            continue;
        }
        for f in &mut i.fns {
            closed.extend(f.params.iter_mut().map(|p| &mut p.ty));
            closed.push(&mut f.ret_ty);
        }
        for r in &mut i.rules {
            closed.extend(r.params.iter_mut().map(|p| &mut p.ty));
            closed.extend(r.ret_ty.iter_mut());
        }
        closed.extend(law_types_mut(&mut i.laws));
    }
    closed.extend(law_types_mut(&mut draft.laws));
    for g in &mut draft.law_groups {
        closed.extend(law_types_mut(&mut g.laws));
    }
    for q in &mut draft.queries {
        closed.extend(q.params.iter_mut().map(|p| &mut p.ty));
        closed.push(&mut q.ret_ty);
    }
    for m in &mut draft.mappings {
        closed.extend([&mut m.src_ty, &mut m.dst_ty]);
    }
    for nt in draft.grammars.iter_mut().flat_map(|g| &mut g.nonterms) {
        closed.extend(nt.params.iter_mut().map(|p| &mut p.ty));
    }
    closed.extend(draft.tape_groups.values_mut().flatten().map(|t| &mut t.ty));
    out.extend(closed.into_iter().map(|t| (t, NONE)));
    out
}

fn law_expr_mut(l: &mut CoreLaw) -> &mut Expr {
    match &mut l.body {
        LawBody::Expr(body)
        | LawBody::ForallVal { body, .. }
        | LawBody::Steps { body, .. }
        | LawBody::Runs { body, .. } => body,
    }
}

/// Applies `rw` to every expression of `draft` (mirrors [`CoreProgramData::for_each_expr`]).
fn rewrite_exprs(draft: &mut CoreProgramData, rw: &Rewriter<'_>) {
    draft.consts.iter_mut().for_each(|c| rw.expr(&mut c.value));
    for i in draft.hooks.iter_mut().chain(&mut draft.abis) {
        i.laws.iter_mut().for_each(|l| rw.expr(law_expr_mut(l)));
    }
    for f in &mut draft.fns {
        fn_exprs_mut(f).for_each(|e| rw.expr(e));
    }
    for r in draft
        .grammars
        .iter_mut()
        .flat_map(|g| &mut g.nonterms)
        .flat_map(|nt| &mut nt.rules)
    {
        r.guard.iter_mut().for_each(|e| rw.expr(e));
        for item in &mut r.items {
            match item {
                GrammarItem::ByteRead {
                    len_expr: Some(e), ..
                } => rw.expr(e),
                GrammarItem::TypedNonTerm { args, .. } => {
                    for e in args.iter_mut() {
                        rw.expr(e);
                    }
                }
                _ => {}
            }
        }
    }
    draft.machines.iter_mut().for_each(|m| rw.machine(m));
    for l in draft
        .laws
        .iter_mut()
        .chain(draft.law_groups.iter_mut().flat_map(|g| &mut g.laws))
    {
        rw.expr(law_expr_mut(l));
    }
    for r in &mut draft.refinements {
        r.map_expr.iter_mut().for_each(|e| rw.expr(e));
    }
    draft.queries.iter_mut().for_each(|q| rw.expr(&mut q.body));
    for t in &mut draft.tests {
        for h in &mut t.hook_binds {
            h.args.iter_mut().for_each(|e| rw.expr(e));
            rw.expr(&mut h.result);
        }
        rw.expr(&mut t.body);
    }
}

/// Specializes every law quantified over the steps or runs of an instantiated template.
///
/// A template with one instance keeps the law's name; otherwise each instance receives the copy
/// `{law}{suffix}`, where `suffix` is what the instance name appends to the template name.
/// Returns the copies of every renamed law.
fn specialize_laws(
    laws: &mut Vec<CoreLaw>,
    instances: &BTreeMap<String, Vec<String>>,
) -> BTreeMap<String, Vec<String>> {
    let mut copies: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for law in std::mem::take(laws) {
        let template = match &law.body {
            LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => machine.clone(),
            LawBody::Expr(_) | LawBody::ForallVal { .. } => String::new(),
        };
        let Some(names) = instances.get(&template) else {
            laws.push(law);
            continue;
        };
        for name in names {
            let mut copy = law.clone();
            if let LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } = &mut copy.body {
                machine.clone_from(name);
            }
            Rewriter {
                rename: Some((&template, name)),
                types: BTreeMap::new(),
                nats: BTreeMap::new(),
                kept: Kept::new(),
            }
            .expr(law_expr_mut(&mut copy));
            if names.len() > 1 {
                copy.name.push_str(&name[template.len()..]);
                copies
                    .entry(law.name.clone())
                    .or_default()
                    .push(copy.name.clone());
            }
            laws.push(copy);
        }
    }
    copies
}

fn specialize_all_laws(draft: &mut CoreProgramData, instances: &BTreeMap<String, Vec<String>>) {
    let mut copies = specialize_laws(&mut draft.laws, instances);
    let mut members: BTreeMap<String, BTreeMap<String, Vec<String>>> = BTreeMap::new();
    for g in &mut draft.law_groups {
        members.insert(g.name.clone(), specialize_laws(&mut g.laws, instances));
    }
    for i in draft.hooks.iter_mut().chain(&mut draft.abis) {
        copies.extend(specialize_laws(&mut i.laws, instances));
    }
    let usings = draft
        .laws
        .iter_mut()
        .chain(draft.law_groups.iter_mut().flat_map(|g| &mut g.laws))
        .chain(draft.hooks.iter_mut().flat_map(|h| &mut h.laws))
        .chain(draft.abis.iter_mut().flat_map(|h| &mut h.laws))
        .flat_map(|l| &mut l.using_groups)
        .chain(
            draft
                .refinements
                .iter_mut()
                .flat_map(|r| &mut r.using_groups),
        );
    for u in usings {
        if let Some(renamed) = members.get(&u.group) {
            u.except = std::mem::take(&mut u.except)
                .into_iter()
                .flat_map(|l| renamed.get(&l).cloned().unwrap_or_else(|| vec![l]))
                .collect();
        }
    }
    copies.extend(members.into_values().flatten());
    for (law, names) in copies {
        for name in names {
            inherit_ownership(draft, DeclNamespace::Law, &law, &name);
        }
    }
}

fn inherit_ownership(draft: &mut CoreProgramData, ns: DeclNamespace, from: &str, to: &str) {
    if let Some(owner) = draft.decl_modules.get(ns, from).cloned() {
        draft.decl_modules.insert((ns, to.to_owned()), owner);
    }
    if draft.pub_decls.contains(&(ns, from.to_owned())) {
        draft.pub_decls.insert((ns, to.to_owned()));
    }
}

/// Kept-parameter flags of every `struct` and `enum` with an index parameter: one that takes a
/// const `Nat` or that no field stores a value of, whether or not the declaration is used.
fn index_params(data: &CoreProgramData) -> Kept {
    let machines = data
        .machines
        .iter()
        .map(|m| (m.name.as_str(), vec![true; m.generic_params.len()]))
        .collect();
    let decls: Vec<kinds::DataDecl<'_>> = data
        .structs
        .iter()
        .map(|s| {
            let types = s.fields.iter().map(|f| &f.ty).collect();
            (s.name.as_str(), s.generic_params.iter().map(CoreGenericParam::name).collect(), types)
        })
        .chain(data.enums.iter().map(|e| {
            let types = e
                .variants
                .iter()
                .flat_map(|v| match &v.kind {
                    VariantKind::Unit => Vec::new(),
                    VariantKind::Tuple(ts) => ts.iter().collect(),
                    VariantKind::Struct(fs) => fs.iter().map(|f| &f.ty).collect(),
                })
                .collect();
            (e.name.as_str(), e.generic_params.iter().map(CoreGenericParam::name).collect(), types)
        }))
        .collect();
    let takes_type = kinds::infer(&decls, machines);
    decls
        .iter()
        .map(|(n, _, _)| ((*n).to_owned(), takes_type[n].clone()))
        .filter(|(_, flags)| flags.contains(&false))
        .collect()
}

/// Erases every index parameter of a `struct` or `enum`.
///
/// No field stores a value of such a parameter, so `Batch<2>` and `Batch<4>` have the layout of
/// `Batch`, and the backends need no const generics.
fn erase_indices(draft: &mut CoreProgramData) {
    let kept = index_params(draft);
    if kept.is_empty() {
        return;
    }
    for s in &mut draft.structs {
        retain_kept(&kept, &s.name, &mut s.generic_params);
    }
    for e in &mut draft.enums {
        retain_kept(&kept, &e.name, &mut e.generic_params);
    }
    let generics: Vec<Vec<CoreGenericParam>> = draft
        .machines
        .iter_mut()
        .map(|m| std::mem::take(&mut m.generic_params))
        .collect();
    let abi_generics: Vec<Vec<CoreGenericParam>> = draft
        .abis
        .iter_mut()
        .map(|i| std::mem::take(&mut i.generic_params))
        .collect();
    for (t, _) in declared_types_mut(draft) {
        erase_type(t, &kept);
    }
    for (m, params) in draft.machines.iter_mut().zip(generics) {
        m.generic_params = params;
    }
    for (i, params) in draft.abis.iter_mut().zip(abi_generics) {
        i.generic_params = params;
    }
    let rewriter = Rewriter {
        rename: None,
        types: BTreeMap::new(),
        nats: BTreeMap::new(),
        kept,
    };
    rewrite_exprs(draft, &rewriter);
    draft.fns.iter_mut().for_each(prune_type_params);
}

/// Drops every type parameter of `f` that its erased signature no longer mentions.
///
/// A call cannot determine such a parameter, and no value of `f` has a type built from it alone, so
/// a remaining mention in the body, such as `let x: Option<T> = Option::None`, becomes `Unit`.
fn prune_type_params(f: &mut FnDecl) {
    let mut used: BTreeSet<String> = BTreeSet::new();
    for t in f.params.iter().map(|p| &p.ty).chain([&f.ret_ty]) {
        visit_named(t, &mut |n, _| {
            used.insert(n.to_owned());
        });
    }
    let (kept, dropped): (Vec<CoreGenericParam>, Vec<CoreGenericParam>) =
        std::mem::take(&mut f.generic_params)
            .into_iter()
            .partition(|p| used.contains(p.name()));
    f.generic_params = kept;
    if dropped.is_empty() {
        return;
    }
    let dropped = CoreGenericParam::names(&dropped);
    let rewriter = Rewriter {
        rename: None,
        types: dropped.iter().map(|p| (p.clone(), CoreTy::Unit)).collect(),
        nats: BTreeMap::new(),
        kept: Kept::new(),
    };
    for e in fn_exprs_mut(f) {
        visit_let_types(e, &mut |t| replace_params_with_unit(t, &dropped));
        rewriter.expr(e);
    }
}

fn replace_params_with_unit(t: &mut TypeExpr, params: &[String]) {
    match t {
        TypeExpr::Named(n, args) if args.is_empty() && params.contains(n) => *t = TypeExpr::Unit,
        TypeExpr::Named(_, args) => args
            .iter_mut()
            .for_each(|a| replace_params_with_unit(a, params)),
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => replace_params_with_unit(x, params),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            replace_params_with_unit(a, params);
            replace_params_with_unit(b, params);
        }
        _ => {}
    }
}

fn erase_type(t: &mut TypeExpr, kept: &Kept) {
    match t {
        TypeExpr::Named(n, args) => {
            retain_kept(kept, n, args);
            for a in args.iter_mut() {
                erase_type(a, kept);
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => erase_type(x, kept),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            erase_type(a, kept);
            erase_type(b, kept);
        }
        _ => {}
    }
}

/// `true` when a declaration of `data` that shares a backend namespace with machines or functions
/// is named `name`.
fn declares(data: &CoreProgramData, name: &str) -> bool {
    data.structs.iter().any(|d| d.name == name)
        || data.enums.iter().any(|d| d.name == name)
        || data.machines.iter().any(|d| d.name == name)
        || data.fns.iter().any(|d| d.name == name)
        || data.hooks.iter().chain(&data.abis).any(|d| d.name == name)
        || data.grammars.iter().any(|d| d.name == name)
}

fn collision(name: &str) -> LangError {
    LangError::refusal(
        "instantiate-name-collision",
        Span::default(),
        format!("instance name `{name}` is already declared"),
    )
}

fn unknown(spec: &InstantiationSpec) -> LangError {
    malformed(format!(
        "no generic {:?} template `{}` to instantiate",
        spec.ns, spec.name
    ))
}

fn malformed(detail: String) -> LangError {
    LangError::Backend {
        backend: "monomorphize",
        detail,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;

    fn nat(n: u64) -> TypeExpr {
        TypeExpr::ConstNat(ConstNatExpr::lit(n).expect("literal"))
    }

    fn named(n: &str, args: Vec<TypeExpr>) -> TypeExpr {
        TypeExpr::Named(n.to_owned(), args)
    }

    const LANES: &str = "struct Word<N> { bits: List<Bool> }
struct Pair<N, T> { l: Word<N>, r: Word<N + 1>, v: T }
machine M<const N: Nat> { tapes { w: Word<N>, p: Pair<N, U8>, n: U8 } rule step() { n: x => x } }
law keeps: forall [a, b] in M::steps. a.tapes.n == b.tapes.n;
law ends: forall [a, .., b] in M::runs. a.tapes.n == b.tapes.n;
";

    #[test]
    fn laws_over_a_template_are_specialized_and_indices_are_erased() {
        let one = elaborate_spec(&format!(
            "{LANES}struct Holder {{ m: M<2> }}\nfn w(x: Word<2>) -> Word<2> {{ x }}\n\
             test t {{ w(new Word {{ bits: [true] }}).bits }}\n"
        ))
        .expect("elaborates");
        let uses = InstantiationSpec::closed_uses(&one);
        assert_eq!(uses, [InstantiationSpec::machine("M", vec![nat(2)])]);
        let mono = one.instantiate(&uses).expect("monomorphizes");
        let laws: Vec<&str> = mono.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(laws, ["keeps", "ends"]);
        for l in &mono.laws {
            let (LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. }) = &l.body else {
                panic!("machine law");
            };
            assert_eq!(machine, "M__2");
        }
        let params = |n: &str| {
            let decl = mono.structs.iter().find(|s| s.name == n).expect("struct");
            decl.generic_param_names()
        };
        assert!(params("Word").is_empty());
        assert_eq!(params("Pair"), ["T"]);
        let m = &mono.machines[0];
        assert_eq!(m.tapes[1].ty, named("Pair", vec![TypeExpr::U8]));

        let two = elaborate_spec(&format!("{LANES}relation r(a: M<2>, b: M<4>);\n")).expect("two");
        let mono = two
            .instantiate(&InstantiationSpec::closed_uses(&two))
            .expect("two instances");
        let laws: Vec<&str> = mono.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(laws, ["keeps__2", "keeps__4", "ends__2", "ends__4"]);
    }

    #[test]
    fn indices_are_erased_without_a_generic_machine() {
        const WORD: &str = "struct Word<N> { bits: List<Bool> }\n";
        for (rest, erased) in [
            ("", &["Word"][..]),
            (
                "fn flip(x: Word<7>) -> Word<7> { x }\n\
                 test t { flip(new Word { bits: [true] }).bits }\n",
                &["Word"],
            ),
            (
                "struct Outer<N> { w: Option<Word<N + 1>> }\nenum Lane<N> { Idle, Busy(Word<N>) }\n\
                 machine S { tapes { o: Outer<3>, l: Lane<3> } rule step() { l: x => x } }\n",
                &["Word", "Outer", "Lane"],
            ),
        ] {
            let core = elaborate_spec(&format!("{WORD}{rest}")).expect("elaborates");
            assert!(has_index_params(&core), "{rest}");
            let uses = InstantiationSpec::closed_uses(&core);
            assert_eq!(uses, [], "{rest}");
            let mono = core.instantiate(&uses).expect("erases");
            assert!(!has_index_params(&mono), "{rest}");
            for name in erased {
                let params = mono
                    .structs
                    .iter()
                    .map(|s| (&s.name, &s.generic_params))
                    .chain(mono.enums.iter().map(|e| (&e.name, &e.generic_params)))
                    .find(|(n, _)| n == name)
                    .expect("declaration")
                    .1;
                assert!(params.is_empty(), "{name}: {params:?}");
            }
            for (t, _) in declared_types_mut(&mut (*mono).clone()) {
                visit_named(t, &mut |n, args| assert!(args.is_empty(), "{n}<{args:?}>"));
            }
            mono.for_each_expr(|e: &Expr| {
                if let CoreTy::Struct(n, args) | CoreTy::Enum(n, args) = e.ty() {
                    assert!(args.is_empty(), "{n}<{args:?}>");
                }
            });
        }
    }

    #[test]
    fn erasure_keeps_stored_type_parameters() {
        let core = elaborate_spec("struct Cell<T> { v: T }\nfn get(c: Cell<U8>) -> U8 { c.v }\n")
            .expect("elaborates");
        assert!(!has_index_params(&core));
        assert_eq!(InstantiationSpec::closed_uses(&core), []);
        let mono = core.instantiate(&[]).expect("unchanged");
        assert_eq!(mono.structs, core.structs);
        assert_eq!(mono.fns, core.fns);
        assert_eq!(mono.semantic_digest, core.semantic_digest);
    }

    #[test]
    fn erasure_prunes_index_parameters_of_functions() {
        let core = elaborate_spec(
            "struct Word<N> { bits: List<Bool> }\nstruct Tag<T> { n: U8 }\n\
             fn len<N>(w: Word<N>) -> U64 { List::len(w.bits) }\n\
             fn concat<A, B>(x: Word<A>, y: Word<B>) -> Word<A + B> { new Word { bits: List::concat(x.bits, y.bits) } }\n\
             fn mk<T>() -> Tag<T> { new Tag { n: 1 } }\n\
             fn second<N, T>(w: Word<N>, v: T) -> T { v }\n\
             fn blank<T>(t: Tag<T>) -> Bool { let x: Option<T> = Option::None; x is Option::None }\n",
        )
        .expect("elaborates");
        let mono = core.instantiate(&[]).expect("erases");
        let params: Vec<(&str, Vec<String>)> = mono
            .fns
            .iter()
            .map(|f| (f.name.as_str(), f.generic_param_names()))
            .collect();
        assert_eq!(
            params,
            [
                ("len", vec![]),
                ("concat", vec![]),
                ("mk", vec![]),
                ("second", vec!["T".to_owned()]),
                ("blank", vec![]),
            ]
        );
    }

    fn let_types(exprs: Vec<&mut Expr>) -> Vec<TypeExpr> {
        let mut out = Vec::new();
        for e in exprs {
            visit_let_types(e, &mut |t| out.push(t.clone()));
        }
        out
    }

    #[test]
    fn let_annotations_are_instantiated() {
        let option = |t| TypeExpr::Option(Box::new(t));
        let core = elaborate_spec(
            "struct Word<N> { bits: List<Bool> }\n\
             machine M<T, const N: Nat> { tapes { v: Option<T>, n: U8 }\n\
             rule set(x: Option<T>) { v: _ => { let y: Option<T> = x; y }, n: k => { let w: Option<Word<N + 1>> = Option::None; k } } }\n\
             fn id<T>(x: Option<T>) -> Option<T> { let y: Option<T> = x; y }\n",
        )
        .expect("elaborates");
        let mut mono = (*core
            .instantiate(&[
                InstantiationSpec::machine("M", vec![TypeExpr::U8, nat(2)]),
                InstantiationSpec::function("id", vec![TypeExpr::Bool]),
            ])
            .expect("monomorphizes"))
        .clone();
        let m = mono
            .machines
            .iter_mut()
            .find(|m| m.name == "M__U8__2")
            .expect("instance");
        assert_eq!(
            let_types(machine_exprs_mut(m)),
            [
                option(TypeExpr::U8),
                option(named("Word", vec![])),
            ]
        );
        let id = mono
            .fns
            .iter_mut()
            .find(|f| f.name == "id__Bool")
            .expect("instance");
        assert_eq!(let_types(fn_exprs_mut(id).collect()), [option(TypeExpr::Bool)]);
    }

    #[test]
    fn mangled_names_are_injective() {
        let tuple = |flat| {
            TypeExpr::Tuple(
                Box::new(TypeExpr::U8),
                Box::new(TypeExpr::Tuple(
                    Box::new(TypeExpr::U8),
                    Box::new(TypeExpr::Bool),
                    false,
                )),
                flat,
            )
        };
        let args = [
            vec![named("B", vec![named("C", vec![])])],
            vec![named("B_C", vec![])],
            vec![named("B", vec![]), named("C", vec![])],
            vec![named("B", vec![named("C", vec![]), nat(1)])],
            vec![named("B", vec![named("C", vec![nat(1)])])],
            vec![tuple(true)],
            vec![tuple(false)],
        ];
        let names: BTreeSet<String> = args
            .iter()
            .map(|a| InstantiationSpec::machine("M", a.clone()).mangled_name())
            .collect();
        assert_eq!(names.len(), args.len(), "{names:?}");
    }

    #[test]
    fn colliding_and_open_instances_are_refused() {
        let machine = "machine M<T> { tapes { v: Option<T>, n: U8 } rule step() { n: x => x } }\n";
        for (extra, code) in [
            ("struct M__U8 { x: U8 }", "instantiate-name-collision"),
            ("struct W<T> { m: M<T> }", "instantiate-open-argument"),
        ] {
            let core = elaborate_spec(&format!("{machine}{extra}\n")).expect("elaborates");
            let err = core
                .instantiate(&[InstantiationSpec::machine("M", vec![TypeExpr::U8])])
                .expect_err(extra);
            assert_eq!(err.refusal_code(), Some(code), "{err}");
        }
    }
}
