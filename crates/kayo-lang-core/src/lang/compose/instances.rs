#![forbid(unsafe_code)]
//! Instances of generic machines that a declaration holds as values.
//!
//! A tape `m: C<4>` holds the sub-machine `C__4`: the sealed `C` with its arguments substituted.
//! A tape `m: C<N>` of a machine with the parameter `N` holds `C__N`, whose lowered declarations
//! are quantified over `N`.
//! Only the lowered stage names an instance, so it never becomes a machine of the program.

use crate::lang::ast::{
    BinOp, ConstNatExpr, EnumDecl, Expr, FieldPat, FnDecl, GenericParam, MachineDecl, Pat,
    StructDecl, TypeExpr, VariantDecl, VariantKind, for_each_expr_child,
};
use crate::lang::desugar::{Edits, edit_rule, edit_variants};
use crate::lang::instantiate::{
    InstantiationSpec, MAX_INSTANCES, is_closed, visit_named, visit_types,
};
use crate::lang::resolve::substitute;
use crate::lang::span::{LangError, Span};
use crate::lang::stage::StageMachine as CoreMachine;
use crate::lang::typed_ir::{
    MachineRepr, MachineReprs, Ty, TypeTable, machine_of_pool_repr, machine_of_repr,
    machine_repr_name, param_arg, pool_repr_name,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// Sealed generic machines before their own sub-machines are lowered, with their parameter names,
/// and every instance of them that composition lowers.
#[derive(Default)]
pub(crate) struct Templates {
    machines: BTreeMap<String, (Vec<String>, CoreMachine)>,
    instances: BTreeMap<String, Instance>,
}

/// A generic machine applied to arguments, which may mention the parameters of the declaration
/// that names it.
pub(crate) struct Instance {
    template: String,
    args: Vec<TypeExpr>,
    /// The parameters that `args` mention, in order of their first mention.
    params: Vec<GenericParam>,
}

/// A generic machine applied to arguments.
pub(crate) type Applied = (String, Vec<TypeExpr>);

/// Where instances are looked up while a declaration is lowered.
#[derive(Clone, Copy)]
pub(crate) struct InstanceScope<'a> {
    /// Generic parameters of the declaration.
    pub(crate) params: &'a [GenericParam],
    pub(crate) span: Span,
    pub(crate) types: &'a TypeTable,
    /// Names of the machines of the program.
    pub(crate) declared: &'a BTreeSet<String>,
}

impl Templates {
    /// Records `sealed` when `decl` has generic parameters.
    pub(crate) fn record(&mut self, decl: &MachineDecl, sealed: &CoreMachine) {
        if !decl.generic_params.is_empty() {
            let params = parameter_names(&decl.generic_params);
            self.machines
                .insert(decl.name.clone(), (params, sealed.clone()));
        }
    }

    /// The instances that `m` holds and `known` lacks, each after the ones it holds itself.
    ///
    /// # Errors
    ///
    /// Returns `instantiate-name-collision` when a held instance has a name in `declared`.
    pub(crate) fn held_by(
        &mut self,
        m: &CoreMachine,
        scope: InstanceScope<'_>,
        known: &BTreeMap<String, CoreMachine>,
    ) -> Result<Vec<CoreMachine>, LangError> {
        if self.machines.is_empty() {
            return Ok(Vec::new());
        }
        self.missing(
            held_machines(m, scope.types, &InstanceArgs::default()),
            scope,
            known,
        )
    }

    /// The instances in `applied` that `known` lacks, each after the ones it holds itself.
    ///
    /// # Errors
    ///
    /// Returns `instantiate-name-collision` when an instance has a name in `declared`.
    pub(crate) fn missing(
        &mut self,
        applied: Vec<Applied>,
        scope: InstanceScope<'_>,
        known: &BTreeMap<String, CoreMachine>,
    ) -> Result<Vec<CoreMachine>, LangError> {
        let mut out = Vec::new();
        let mut seen = known.keys().cloned().collect();
        self.collect(applied, scope, &mut seen, &mut out)?;
        Ok(out)
    }

    fn collect(
        &mut self,
        applied: Vec<Applied>,
        scope: InstanceScope<'_>,
        seen: &mut BTreeSet<String>,
        out: &mut Vec<CoreMachine>,
    ) -> Result<(), LangError> {
        for (name, args) in applied {
            let Some((own, template)) = self.machines.get(&name) else {
                continue;
            };
            if own.len() != args.len() {
                continue;
            }
            let instance = instance_name(&name, &args);
            if scope.declared.contains(&instance) {
                return Err(LangError::refusal(
                    "instantiate-name-collision",
                    scope.span,
                    format!("the instance `{instance}` is also declared as `machine {instance}`"),
                ));
            }
            let params = mentioned(&args, scope.params);
            if let Some(first) = self.instances.get_mut(&instance) {
                if first.params.is_empty() != params.is_empty() {
                    return Err(LangError::refusal(
                        "instantiate-name-collision",
                        scope.span,
                        format!(
                            "`{instance}` names an instance of a declared type and of a parameter"
                        ),
                    ));
                }
                first.weaken(&params);
            }
            if !seen.insert(instance.clone()) {
                continue;
            }
            if seen.len() > MAX_INSTANCES {
                return Err(LangError::refusal(
                    "instantiation-limit",
                    Span::default(),
                    format!("sub-machines exceeded {MAX_INSTANCES} instances at `{instance}`"),
                ));
            }
            let mut machine = apply(template, own, &args)?;
            machine.name.clone_from(&instance);
            machine.template = Some(name.clone());
            let own = InstanceArgs {
                params: own.clone(),
                args: args.clone(),
            };
            let held = held_machines(&machine, scope.types, &own);
            self.instances.insert(
                instance,
                Instance {
                    template: name,
                    args,
                    params,
                },
            );
            self.collect(held, scope, seen, out)?;
            out.push(machine);
        }
        Ok(())
    }

    /// Arguments of the instance `name`; none for a machine that the program declares.
    pub(crate) fn args_of(&self, name: &str) -> InstanceArgs {
        self.instances
            .get(name)
            .and_then(|i| Some((self.machines.get(&i.template)?, i)))
            .map_or_else(InstanceArgs::default, |((params, _), i)| InstanceArgs {
                params: params.clone(),
                args: i.args.clone(),
            })
    }

    /// Name of the instance `applied`.
    pub(crate) fn instance_of((machine, args): &Applied) -> String {
        instance_name(machine, args)
    }

    /// Generic machine that `name` is an instance of, or `name` itself.
    pub(crate) fn source_name<'n>(&'n self, name: &'n str) -> &'n str {
        self.instances.get(name).map_or(name, |i| &i.template)
    }

    /// Quantifies every synthesized declaration over the parameters that its instances mention.
    /// Returns the functions that became generic.
    pub(crate) fn quantify(
        &self,
        structs: &mut [StructDecl],
        enums: &mut [EnumDecl],
        fns: &mut [FnDecl],
    ) -> BTreeSet<String> {
        let mut open = BTreeSet::new();
        if self.instances.values().all(|i| i.params.is_empty()) {
            return open;
        }
        let params = |instance: Option<&str>| {
            instance
                .and_then(|i| self.instances.get(i))
                .map(|i| i.params.as_slice())
        };
        for s in structs {
            if let Some(own) = params(machine_of_repr(&s.name)) {
                s.generic_params = own.to_vec();
            }
        }
        for e in enums {
            if let Some(own) = params(super::machine_of_state_enum(&e.name)) {
                e.generic_params = own.to_vec();
            }
        }
        for f in fns.iter_mut().filter(|f| f.generic_params.is_empty()) {
            let mut own: Vec<GenericParam> = Vec::new();
            for t in f.params.iter().map(|p| &p.ty).chain([&f.ret_ty]) {
                visit_named(t, &mut |n, _| {
                    for p in params(machine_of_repr(n)).unwrap_or_default() {
                        if !own.iter().any(|q| q.name() == p.name()) {
                            own.push(p.clone());
                        }
                    }
                });
            }
            if !own.is_empty() {
                f.generic_params = own;
                open.insert(f.name.clone());
            }
        }
        open
    }

    /// The source types that the representations of `machines` and `pools` stand for. `open_fns`
    /// are the functions that [`Self::quantify`] made generic.
    pub(crate) fn reprs(
        &self,
        machines: &BTreeSet<String>,
        pools: &BTreeSet<String>,
        open_fns: BTreeSet<String>,
    ) -> MachineReprs {
        let mut types = BTreeMap::new();
        for m in machines {
            let (params, source) = match self.instances.get(m) {
                Some(i) => (
                    parameter_names(&i.params),
                    TypeExpr::Named(i.template.clone(), i.args.clone()),
                ),
                None => (Vec::new(), TypeExpr::Named(m.clone(), Vec::new())),
            };
            types.insert(machine_repr_name(m), MachineRepr { params, source });
        }
        for m in pools {
            let member = TypeExpr::Named(m.clone(), Vec::new());
            let source = TypeExpr::Pool(Box::new(member));
            types.insert(
                pool_repr_name(m),
                MachineRepr {
                    params: Vec::new(),
                    source,
                },
            );
        }
        MachineReprs { types, open_fns }
    }

    /// Replaces every machine and pool in `t` that `reprs` represents by its `struct`, and applies
    /// each synthesized type to the parameters it is quantified over. A type parameter in `scope`
    /// hides the machine of the same name.
    pub(crate) fn lower_type(
        &self,
        t: &mut TypeExpr,
        scope: &[GenericParam],
        reprs: &MachineReprs,
    ) {
        match t {
            TypeExpr::Named(n, args) => {
                if scope.iter().any(|p| p.name() == n) {
                    return;
                }
                let repr = machine_repr_name(&instance_name(n, args));
                if let Some(r) = reprs.types.get(&repr)
                    && matches!(&r.source, TypeExpr::Named(m, _) if m == n)
                {
                    let instance = machine_of_repr(&repr).unwrap_or_default();
                    let args = self.quantified_args(instance);
                    *t = TypeExpr::Named(repr, args);
                    return;
                }
                if args.is_empty()
                    && let Some(i) = machine_of_repr(n).or_else(|| super::machine_of_state_enum(n))
                {
                    *args = self.quantified_args(i);
                    return;
                }
                for a in args {
                    self.lower_type(a, scope, reprs);
                }
            }
            TypeExpr::Pool(x) => {
                if let TypeExpr::Named(n, args) = &**x
                    && args.is_empty()
                    && reprs.types.contains_key(&pool_repr_name(n))
                {
                    *t = TypeExpr::Named(pool_repr_name(n), Vec::new());
                } else {
                    self.lower_type(x, scope, reprs);
                }
            }
            TypeExpr::MachineStates(x, _) => {
                self.lower_type(x, scope, reprs);
                *t = std::mem::replace(&mut **x, TypeExpr::Unit);
            }
            TypeExpr::Option(x) | TypeExpr::List(x) | TypeExpr::Set(x) => {
                self.lower_type(x, scope, reprs);
            }
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.lower_type(a, scope, reprs);
                self.lower_type(b, scope, reprs);
            }
            _ => {}
        }
    }

    fn quantified_args(&self, instance: &str) -> Vec<TypeExpr> {
        let params = self.instances.get(instance).map_or(&[][..], |i| &i.params);
        params.iter().map(param_arg).collect()
    }
}

impl Instance {
    /// Admits every argument that `params`, the parameters of another declaration that names this
    /// instance, admit.
    fn weaken(&mut self, params: &[GenericParam]) {
        for (own, other) in self.params.iter_mut().zip(params) {
            if let (GenericParam::ConstNat { min, .. }, GenericParam::ConstNat { min: m, .. }) =
                (own, other)
            {
                *min = (*min).min(*m);
            }
        }
    }
}

/// The parameters in `scope` that `args` mention, in order of their first mention.
fn mentioned(args: &[TypeExpr], scope: &[GenericParam]) -> Vec<GenericParam> {
    let mut out: Vec<GenericParam> = Vec::new();
    let mut add = |name: &str| {
        if let Some(p) = scope.iter().find(|p| p.name() == name)
            && !out.iter().any(|q| q.name() == name)
        {
            out.push(match p {
                GenericParam::ConstNat { .. } => p.clone(),
                GenericParam::Type { name, span, .. }
                | GenericParam::RefBound { name, span, .. } => {
                    GenericParam::unbounded(name.clone(), *span)
                }
            });
        }
    };
    for a in args {
        visit_types(a, &mut |t| match t {
            TypeExpr::Named(n, ts) if ts.is_empty() => add(n),
            TypeExpr::ConstNat(e) => e.terms().keys().for_each(|v| add(v)),
            _ => {}
        });
    }
    out
}

/// Arguments of the generic parameters of the instance whose expressions are lowered. The types of
/// those expressions are the types in its template.
#[derive(Clone, Default)]
pub(crate) struct InstanceArgs {
    params: Vec<String>,
    args: Vec<TypeExpr>,
}

impl InstanceArgs {
    fn surface(&self, t: &Ty) -> TypeExpr {
        let mut t = t.surface();
        // An argument out of range is refused where the instance is made.
        let _ = substitute(&mut t, &self.params, &self.args);
        t
    }

    /// Type of the expression `e`.
    pub(super) fn expr(&self, e: &Expr, types: &TypeTable) -> Option<TypeExpr> {
        types.expr(e).map(|t| self.surface(t))
    }

    fn arguments(&self, e: &Expr, types: &TypeTable) -> Option<Vec<TypeExpr>> {
        Some(
            types
                .arguments(e)?
                .iter()
                .map(|t| self.surface(t))
                .collect(),
        )
    }

    /// Name of the machine that `e` evaluates to an instance of, if it does.
    pub(super) fn machine(
        &self,
        e: &Expr,
        types: &TypeTable,
        machines: &BTreeMap<String, CoreMachine>,
    ) -> Option<String> {
        self.machine_of(types.expr(e)?, machines)
    }

    /// Name of the machine whose values have the type `t`, if it is a machine type.
    pub(super) fn machine_of(
        &self,
        t: &Ty,
        machines: &BTreeMap<String, CoreMachine>,
    ) -> Option<String> {
        let Ty::Machine(m, args) = t else { return None };
        let args: Vec<_> = args.iter().map(|a| self.surface(a)).collect();
        submachine(m, &args, machines)
    }
}

fn parameter_names(params: &[GenericParam]) -> Vec<String> {
    params.iter().map(|p| p.name().to_owned()).collect()
}

/// Applies `f` to every machine of which a value of type `t` may hold a value, with `true` for the
/// members of a pool.
fn visit_machines(t: &Ty, f: &mut dyn FnMut(bool, &str, &[Ty])) {
    match t {
        Ty::Machine(n, args) => f(false, n, args),
        Ty::Pool(x) => {
            if let Ty::Machine(n, args) = &**x {
                f(true, n, args);
            }
        }
        Ty::Trace(..) | Ty::Step(..) | Ty::Tapes(..) => {}
        _ => t.clone().children(&mut |c| visit_machines(c, f)),
    }
}

/// The machines and pools whose values a declaration holds.
#[derive(Default)]
pub(crate) struct Held {
    pub(crate) machines: Vec<Applied>,
    /// The members of `machines` that a pool holds.
    pub(crate) pools: Vec<Applied>,
}

impl Held {
    /// Adds what a value of the written type `t` holds.
    pub(crate) fn declared(&mut self, t: &TypeExpr) {
        visit_held(t, &mut |n, args| {
            if let Some(m) = machine_of_pool_repr(n) {
                self.pools.push((m.to_owned(), Vec::new()));
            }
            let n = machine_of_repr(n).unwrap_or(n);
            self.machines.push((n.to_owned(), args.to_vec()));
        });
        visit_types(t, &mut |t| {
            if let TypeExpr::Pool(x) = t
                && let TypeExpr::Named(n, args) = &**x
            {
                self.pools.push((n.clone(), args.clone()));
            }
        });
    }

    fn checked(&mut self, t: &Ty, own: &InstanceArgs) {
        visit_machines(t, &mut |pool, n, args| {
            let args: Vec<_> = args.iter().map(|a| own.surface(a)).collect();
            if pool {
                self.pools.push((n.to_owned(), args.clone()));
            }
            self.machines.push((n.to_owned(), args));
        });
    }

    /// Adds what the subexpressions of `e` evaluate to. `own` has the arguments of the instance
    /// that contains `e`.
    pub(crate) fn expr(&mut self, e: &Expr, types: &TypeTable, own: &InstanceArgs) {
        types.expr(e).into_iter().for_each(|t| self.checked(t, own));
        for_each_expr_child(e, &mut |c| self.expr(c, types, own));
    }

    /// Adds what the tapes, states, signatures and rules of `m` hold.
    pub(crate) fn machine(&mut self, m: &CoreMachine, types: &TypeTable, own: &InstanceArgs) {
        for t in m.tapes.iter().map(|t| &t.ty).chain(&m.emits) {
            self.declared(t);
        }
        self.variants(&m.states);
        for r in &m.rules {
            for t in r
                .input
                .iter()
                .chain(&r.extra_inputs)
                .map(|(_, t)| t)
                .chain(&r.ret_ty)
            {
                self.declared(t);
            }
            let checked = RefCell::new(std::mem::take(self));
            super::rule_any_expr(r, &|e| {
                types
                    .expr(e)
                    .into_iter()
                    .for_each(|t| checked.borrow_mut().checked(t, own));
                false
            });
            *self = checked.into_inner();
        }
    }

    /// Drops every instance with an argument that mentions a parameter in `params`.
    pub(crate) fn retain_closed(&mut self, params: &[GenericParam]) {
        let params = parameter_names(params);
        for held in [&mut self.machines, &mut self.pools] {
            held.retain(|(_, args)| args.iter().all(|a| is_closed(a, &params)));
        }
    }

    pub(crate) fn variants(&mut self, vs: &[VariantDecl]) {
        for v in vs {
            match &v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(ts) => ts.iter().for_each(|t| self.declared(t)),
                VariantKind::Struct(fs) => fs.iter().for_each(|f| self.declared(&f.ty)),
            }
        }
    }
}

/// Applies `f` to every named type in `t` of which a value of type `t` may hold a value.
pub(crate) fn visit_held(t: &TypeExpr, f: &mut dyn FnMut(&str, &[TypeExpr])) {
    match t {
        TypeExpr::Named(n, args) => {
            f(n, args);
            for a in args {
                visit_held(a, f);
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::MachineStates(x, _) => visit_held(x, f),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            visit_held(a, f);
            visit_held(b, f);
        }
        _ => {}
    }
}

/// Machines applied to arguments that a tape holds, or that a rule initializes, takes or returns.
/// `own` has the arguments of `m`.
fn held_machines(m: &CoreMachine, types: &TypeTable, own: &InstanceArgs) -> Vec<Applied> {
    let held = RefCell::new(Vec::new());
    let checked = RefCell::new(Vec::new());
    let signatures = m.rules.iter().flat_map(|r| {
        r.input
            .iter()
            .chain(&r.extra_inputs)
            .map(|(_, t)| t)
            .chain(&r.ret_ty)
    });
    for t in m.tapes.iter().map(|t| &t.ty).chain(signatures) {
        visit_held(t, &mut |n, args| {
            if !args.is_empty() {
                held.borrow_mut().push((n.to_owned(), args.to_vec()));
            }
        });
    }
    for r in &m.rules {
        super::rule_any_expr(r, &|e| {
            if let Expr::MachineInit { machine, .. } = e
                && let Some(args) = own.arguments(e, types)
            {
                held.borrow_mut().push((machine.clone(), args));
            }
            if let Some(t) = types.expr(e) {
                visit_machines(t, &mut |_, n, args| {
                    if !args.is_empty() {
                        let args = args.iter().map(|a| own.surface(a)).collect();
                        checked.borrow_mut().push((n.to_owned(), args));
                    }
                });
            }
            false
        });
    }
    let mut held = held.into_inner();
    held.append(&mut checked.into_inner());
    held
}

fn apply(
    template: &CoreMachine,
    params: &[String],
    args: &[TypeExpr],
) -> Result<CoreMachine, LangError> {
    let mut m = template.clone();
    let error = RefCell::new(None);
    let edit = |t: &mut TypeExpr| {
        if let Err(e) = substitute(t, params, args) {
            error.borrow_mut().get_or_insert(e);
        }
    };
    m.tapes.iter_mut().for_each(|t| edit(&mut t.ty));
    m.emits.iter_mut().for_each(edit);
    edit_variants(&mut m.states, &edit);
    let edits = Edits {
        ty: &edit,
        args: None,
        // No binder reuses the name of a const parameter, so every such variable reads it.
        variable: &|e| {
            if let Expr::Var(name, span) = e
                && let Some(arg) = params
                    .iter()
                    .position(|p| p == name)
                    .and_then(|i| args.get(i))
            {
                match arg {
                    TypeExpr::ConstNat(k) => *e = linear(k, *span),
                    TypeExpr::Named(n, ts) if ts.is_empty() => *e = Expr::Var(n.clone(), *span),
                    _ => {}
                }
            }
        },
    };
    m.rules.iter_mut().for_each(|r| edit_rule(r, &edits));
    error
        .into_inner()
        .map_or(Ok(m), |e| Err(e.at(Span::default())))
}

/// The linear form `k` as an expression over the const parameters it mentions.
fn linear(k: &ConstNatExpr, span: Span) -> Expr {
    let int = |n: i64| Expr::Int(n.into(), span);
    let binary = |op, lhs, rhs| Expr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        span,
    };
    let terms = k.terms().iter().map(|(name, &coeff)| {
        let value = Expr::Var(name.clone(), span);
        if coeff == 1 {
            value
        } else {
            binary(BinOp::Mul, int(coeff), value)
        }
    });
    let constant = (k.constant() != 0 || k.terms().is_empty()).then(|| int(k.constant()));
    terms
        .chain(constant)
        .reduce(|sum, x| binary(BinOp::Add, sum, x))
        .unwrap_or_else(|| int(0))
}

fn instance_name(machine: &str, args: &[TypeExpr]) -> String {
    InstantiationSpec::machine(machine, args.to_vec()).mangled_name()
}

/// `true` when `owner` is the source name of the sub-machine `mname`: its template if it is an
/// instance.
pub(super) fn is_source_name(
    owner: &str,
    mname: &str,
    machines: &BTreeMap<String, CoreMachine>,
) -> bool {
    owner
        == machines
            .get(mname)
            .and_then(|m| m.template.as_deref())
            .unwrap_or(mname)
}

/// Name of the sub-machine that the type `machine<args>` names, if it is one.
pub(super) fn submachine(
    machine: &str,
    args: &[TypeExpr],
    machines: &BTreeMap<String, CoreMachine>,
) -> Option<String> {
    let name = if args.is_empty() {
        machine_of_repr(machine).unwrap_or(machine).to_owned()
    } else {
        instance_name(machine, args)
    };
    let m = machines.get(&name)?;
    (args.is_empty() || m.template.as_deref() == Some(machine)).then_some(name)
}

/// `true` when `pat`, or a pattern inside it, matches the state of a machine value.
pub(super) fn matches_machine(pat: &Pat, types: &TypeTable) -> bool {
    let inner = |p: &Pat| matches_machine(p, types);
    match pat {
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::Var(..)
        | Pat::None(_)
        | Pat::Neg(..)
        | Pat::Bits(..)
        | Pat::ListEmpty(_) => false,
        Pat::At(_, p, _)
        | Pat::Some(p, _)
        | Pat::Ok(p, _)
        | Pat::Err(p, _)
        | Pat::ListSingle(p, _) => inner(p),
        Pat::Or(a, b, _)
        | Pat::Tuple(a, b, _, _)
        | Pat::ListCons {
            head: a, tail: b, ..
        } => inner(a) || inner(b),
        Pat::TupleList(ps, _) => ps.iter().any(inner),
        Pat::Ctor { args, .. } => {
            matches!(types.pat(pat), Some(Ty::Machine(..))) || args.iter().any(inner)
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            matches!(types.pat(pat), Some(Ty::Machine(..)))
                || fields
                    .iter()
                    .any(|f| matches!(f, FieldPat::Named(_, p) if inner(p)))
        }
    }
}

/// Turns every state pattern of a machine value in `pat` into a pattern of its representation.
pub(super) fn lower_pat(
    pat: &mut Pat,
    types: &TypeTable,
    own: &InstanceArgs,
    machines: &BTreeMap<String, CoreMachine>,
) {
    let instance = if matches!(pat, Pat::Ctor { .. } | Pat::CtorStruct { .. }) {
        types.pat(pat).and_then(|t| own.machine_of(t, machines))
    } else {
        None
    };
    let lower = |p: &mut Pat| lower_pat(p, types, own, machines);
    match pat {
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::Var(..)
        | Pat::None(_)
        | Pat::Neg(..)
        | Pat::Bits(..)
        | Pat::ListEmpty(_) => {}
        Pat::At(_, p, _)
        | Pat::Some(p, _)
        | Pat::Ok(p, _)
        | Pat::Err(p, _)
        | Pat::ListSingle(p, _) => lower(p),
        Pat::Or(a, b, _)
        | Pat::Tuple(a, b, _, _)
        | Pat::ListCons {
            head: a, tail: b, ..
        } => {
            lower(a);
            lower(b);
        }
        Pat::TupleList(ps, _) | Pat::Ctor { args: ps, .. } => ps.iter_mut().for_each(lower),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                if let FieldPat::Named(_, p) = f {
                    lower(p);
                }
            }
        }
    }
    if let Some(m) = instance {
        *pat = super::typestate::instance_pat(pat, &m, machines);
    }
}

/// Name of the sub-machine that the initializer `init` of `machine` creates. `own` has the
/// arguments of the instance that contains `init`.
pub(super) fn initialized(
    init: &Expr,
    machine: &str,
    types: &TypeTable,
    own: &InstanceArgs,
    machines: &BTreeMap<String, CoreMachine>,
) -> String {
    own.arguments(init, types)
        .and_then(|args| submachine(machine, &args, machines))
        .unwrap_or_else(|| machine.to_owned())
}
