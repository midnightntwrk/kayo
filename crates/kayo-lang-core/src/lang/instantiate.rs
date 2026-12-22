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
    CoreFieldPat, CoreGenericParam, CoreMachine, CoreProgram, CoreProgramData, CoreTy, CtorOwner,
    Expr, FnDecl, Pat, QualTarget, VariantKind, WhereClause,
};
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
    /// generic templates themselves (refinement subjects, relation and fn signatures, tapes).
    #[must_use]
    pub fn closed_uses(program: &CoreProgramData) -> Vec<Self> {
        let generic: BTreeSet<&str> = program
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty())
            .map(|m| m.name.as_str())
            .collect();
        let mut out: Vec<Self> = Vec::new();
        let mut visit = |t: &TypeExpr| {
            visit_named(t, &mut |n, args| {
                let spec = Self::machine(n, args.to_vec());
                if generic.contains(n)
                    && !args.is_empty()
                    && args.iter().all(is_closed)
                    && !out.contains(&spec)
                {
                    out.push(spec);
                }
            });
        };
        for r in &program.refinements {
            if r.generic_params.is_empty() {
                visit(&r.impl_ty);
                visit(&r.spec_ty);
            }
        }
        for r in &program.relations {
            r.params.iter().for_each(|p| visit(&p.ty));
        }
        for f in &program.fns {
            f.params.iter().for_each(|p| visit(&p.ty));
            visit(&f.ret_ty);
        }
        for m in program
            .machines
            .iter()
            .filter(|m| m.generic_params.is_empty())
        {
            m.tapes.iter().for_each(|t| visit(&t.ty));
        }
        out
    }
}

fn mangle_ty(t: &TypeExpr, out: &mut String) {
    match t {
        TypeExpr::ConstNat(e) => match e.is_lit() {
            Some(n) => out.push_str(&n.to_string()),
            None => out.push_str(&e.to_string().replace(' ', "")),
        },
        TypeExpr::Named(n, args) => {
            out.push_str(n);
            for a in args {
                out.push('_');
                mangle_ty(a, out);
            }
        }
        TypeExpr::Option(x) => wrap("Option", [&**x], out),
        TypeExpr::List(x) => wrap("List", [&**x], out),
        TypeExpr::Set(x) => wrap("Set", [&**x], out),
        TypeExpr::Pool(x) => wrap("Pool", [&**x], out),
        TypeExpr::Trace(x) => wrap("Trace", [&**x], out),
        TypeExpr::Result(a, b) => wrap("Result", [&**a, &**b], out),
        TypeExpr::Map(a, b) => wrap("Map", [&**a, &**b], out),
        TypeExpr::Tuple(a, b, _) => wrap("Tuple", [&**a, &**b], out),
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
    for a in args {
        out.push('_');
        mangle_ty(a, out);
    }
}

/// `true` when `t` mentions no const-`Nat` variable.
fn is_closed(t: &TypeExpr) -> bool {
    match t {
        TypeExpr::ConstNat(e) => e.is_lit().is_some(),
        TypeExpr::Named(_, args) => args.iter().all(is_closed),
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => is_closed(x),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            is_closed(a) && is_closed(b)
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
            return Err(refuse(
                "instantiate-arity-mismatch",
                format!(
                    "`{template}` expects {} generic argument(s), found {}",
                    params.len(),
                    args.len()
                ),
            ));
        }
        let mut nats = BTreeMap::new();
        for (p, a) in params.iter().zip(args) {
            match (p, a) {
                (CoreGenericParam::ConstNat { name }, TypeExpr::ConstNat(e)) => {
                    let n = e.is_lit().ok_or_else(|| {
                        refuse(
                            "instantiate-open-argument",
                            format!("`{template}` const argument `{name}` = `{e}` is not closed"),
                        )
                    })?;
                    nats.insert(name.clone(), n);
                }
                (CoreGenericParam::Type { .. }, a) if !matches!(a, TypeExpr::ConstNat(_)) => {}
                (p, a) => {
                    return Err(refuse(
                        "instantiate-arity-mismatch",
                        format!(
                            "`{template}` parameter `{}` cannot take argument `{a:?}`",
                            p.name()
                        ),
                    ));
                }
            }
        }
        Ok(Self {
            names: params.iter().map(|p| p.name().to_owned()).collect(),
            args: args.to_vec(),
            nats,
        })
    }

    fn ty(&self, t: &mut TypeExpr) {
        super::resolve::substitute(t, &self.names, &self.args);
    }

    /// Instantiated spelling of a rigid const-`Nat` index rendered as `CoreTy::TypeParam`.
    fn nat_param(&self, rendered: &str, forms: &BTreeMap<String, ConstNatExpr>) -> Option<String> {
        let form = forms.get(rendered)?;
        form.eval(&self.nats).map(|n| n.to_string())
    }
}

fn refuse(code: &'static str, msg: String) -> LangError {
    LangError::refusal(code, Span::default(), msg)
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
            TypeExpr::Named(n, _) => CoreTy::Trace(n.clone()),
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
            CoreTy::MachineState(n) | CoreTy::Trace(n) | CoreTy::Step(n) | CoreTy::Tapes(n) => {
                self.name(n);
            }
            CoreTy::Struct(n, args) | CoreTy::Enum(n, args) => {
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
            Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => self.pat(pat),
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

/// Rewrites closed references `G<args>` to generic machines into their instance names, queueing
/// every reference not yet instantiated.
fn redirect(t: &mut TypeExpr, generic: &BTreeSet<String>, queue: &mut Vec<InstantiationSpec>) {
    match t {
        TypeExpr::Named(n, args) => {
            for a in args.iter_mut() {
                redirect(a, generic, queue);
            }
            if generic.contains(n.as_str()) && !args.is_empty() && args.iter().all(is_closed) {
                let spec = InstantiationSpec::machine(n.clone(), std::mem::take(args));
                *n = spec.mangled_name();
                queue.push(spec);
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => redirect(x, generic, queue),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            redirect(a, generic, queue);
            redirect(b, generic, queue);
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
) -> Result<CoreMachine, LangError> {
    let subst = Subst::new(&template.name, &template.generic_params, &spec.args)?;
    let mangled = spec.mangled_name();
    let mut m = template.clone();
    let mut forms = BTreeMap::new();
    for t in machine_types_mut(&mut m) {
        nat_forms(t, &mut forms);
        subst.ty(t);
    }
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
) -> Result<FnDecl, LangError> {
    let params: Vec<CoreGenericParam> = template
        .type_params
        .iter()
        .zip(&spec.args)
        .map(|(name, a)| match a {
            TypeExpr::ConstNat(_) => CoreGenericParam::ConstNat { name: name.clone() },
            _ => CoreGenericParam::Type {
                name: name.clone(),
                abi_bound: None,
            },
        })
        .collect();
    if template.type_params.len() != spec.args.len() {
        return Err(refuse(
            "instantiate-arity-mismatch",
            format!(
                "`fn {}` expects {} generic argument(s), found {}",
                template.name,
                template.type_params.len(),
                spec.args.len()
            ),
        ));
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
        subst.ty(t);
    }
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
    };
    for e in f
        .requires
        .iter_mut()
        .chain(f.decreases.iter_mut())
        .chain([&mut f.body])
    {
        rewriter.expr(e);
    }
    f.name = spec.mangled_name();
    f.type_params.clear();
    Ok(f)
}

impl CoreProgram {
    /// Monomorphizes the requested generic machines and functions into concrete declarations and
    /// reseals the result for the Native and Z3 backends.
    ///
    /// Each spec `name<args>` adds the instance [`InstantiationSpec::mangled_name`]; machine
    /// instances transitively instantiate every closed generic machine their own types name.
    /// Closed references `G<args>` anywhere in the program are redirected to their instances and
    /// every instantiated generic machine template is removed. Generic `fn` templates are kept,
    /// as Native and Z3 already handle type-parametric functions.
    ///
    /// # Errors
    ///
    /// Returns a refusal for an unknown or non-generic template (`instantiate-unknown-decl`), an
    /// argument count or kind mismatch (`instantiate-arity-mismatch`), an open const argument
    /// (`instantiate-open-argument`), more than [`MAX_INSTANCES`] machine instances
    /// (`polymorphic-const-recursion`), or any Core-IR invariant violated by the result.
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
                        .find(|f| f.name == spec.name && !f.type_params.is_empty())
                        .ok_or_else(|| unknown(spec))?;
                    fn_instances.push(instantiate_fn(template, spec, data)?);
                }
                _ => return Err(unknown(spec)),
            }
        }
        redirect_program(&mut draft, &generic, &mut queue);
        let mut done: BTreeMap<String, (String, CoreMachine)> = BTreeMap::new();
        while let Some(spec) = queue.pop() {
            let mangled = spec.mangled_name();
            if done.contains_key(&mangled) {
                continue;
            }
            if done.len() >= MAX_INSTANCES {
                return Err(refuse(
                    "polymorphic-const-recursion",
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
            let mut inst = instantiate_machine(template, &spec, data)?;
            for t in machine_types_mut(&mut inst) {
                redirect(t, &generic, &mut queue);
            }
            done.insert(mangled, (spec.name, inst));
        }
        for (mangled, (template, _)) in &done {
            if let Some(owner) = data.decl_modules.get(DeclNamespace::Machine, template) {
                draft
                    .decl_modules
                    .insert((DeclNamespace::Machine, mangled.clone()), owner.clone());
            }
            if data
                .pub_decls
                .contains(&(DeclNamespace::Machine, template.clone()))
            {
                draft
                    .pub_decls
                    .insert((DeclNamespace::Machine, mangled.clone()));
            }
        }
        let templates: BTreeSet<String> = done.values().map(|(t, _)| t.clone()).collect();
        draft.machines.retain(|m| !templates.contains(&m.name));
        draft.machines.extend(done.into_values().map(|(_, m)| m));
        for f in fn_instances {
            if draft.fns.iter().all(|g| g.name != f.name) {
                draft.fns.push(f);
            }
        }
        Self::seal(draft)
    }
}

/// Redirects every closed generic machine reference outside the generic templates.
fn redirect_program(
    draft: &mut CoreProgramData,
    generic: &BTreeSet<String>,
    queue: &mut Vec<InstantiationSpec>,
) {
    for t in draft
        .refinements
        .iter_mut()
        .filter(|r| r.generic_params.is_empty())
        .flat_map(|r| [&mut r.impl_ty, &mut r.spec_ty])
        .chain(
            draft
                .relations
                .iter_mut()
                .flat_map(|r| r.params.iter_mut().map(|p| &mut p.ty)),
        )
        .chain(draft.fns.iter_mut().flat_map(|f| {
            f.params
                .iter_mut()
                .map(|p| &mut p.ty)
                .chain([&mut f.ret_ty])
        }))
    {
        redirect(t, generic, queue);
    }
    for m in draft
        .machines
        .iter_mut()
        .filter(|m| m.generic_params.is_empty())
    {
        for t in machine_types_mut(m) {
            redirect(t, generic, queue);
        }
    }
}

fn unknown(spec: &InstantiationSpec) -> LangError {
    refuse(
        "instantiate-unknown-decl",
        format!(
            "no generic {:?} template `{}` to instantiate",
            spec.ns, spec.name
        ),
    )
}
