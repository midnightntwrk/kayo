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
use crate::lang::core_ir::{CoreOrigins, EnumOrigin, MachineInst, StructOrigin};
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

    /// Adds to `origins` what the representations of `machines` and `pools` and the state enums of
    /// `machines` stand for.
    pub(crate) fn add_origins(
        &self,
        machines: &BTreeSet<String>,
        pools: &BTreeSet<String>,
        origins: &mut CoreOrigins,
    ) {
        for m in machines {
            let instance = self.instances.get(m);
            let inst = MachineInst {
                machine: m.clone(),
                source: self.source_name(m).to_owned(),
                args: instance.map_or_else(Vec::new, |i| i.args.clone()),
                params: Vec::new(),
                tapes: Vec::new(),
                states: Vec::new(),
                restricted_rules: Vec::new(),
            };
            let repr = machine_repr_name(m);
            origins.structs.insert(repr, StructOrigin::MachineInst(Box::new(inst)));
            let states = EnumOrigin::MachineState { machine: m.clone() };
            origins.enums.insert(super::state_enum_name(m, &BTreeMap::new()), states);
        }
        for m in pools {
            let pool = StructOrigin::MachinePool { machine: m.clone() };
            origins.structs.insert(pool_repr_name(m), pool);
        }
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
        let Ty::Machine(m, args, _) = t else { return None };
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
        Ty::Machine(n, args, _) => f(false, n, args),
        Ty::Pool(x) => {
            if let Ty::Machine(n, args, _) = &**x {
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

pub(crate) mod bounded {
    //! Copies of generic declarations that call rules through an `abi` bound.
    //!
    //! Core has no call of a rule on a value of a type parameter.
    //! `fn drive<S: Stepper>(s: S) -> S { s.step() }` therefore lowers as one copy per machine that
    //! its calls supply, in which `s.step()` is a call of the rule of that machine.
    //! A machine with such a rule lowers as one copy per machine that its uses supply.

    use crate::lang::ast::{
        DeclNamespace as Ns, ElseItem, Expr, FieldPat, GenericParam, GrammarItem, GrammarItemDecl,
        HookBind, LawBody, LawDecl, MachineItem, Pat, Program, QueryClause, RuleDecl, StateExpr,
        StatePat, TopItem, TypeExpr, WhereClause, expr_any,
    };
    use crate::lang::check::{declared_states, law_body_mut};
    use crate::lang::desugar::edit_program_types;
    use crate::lang::instantiate::{InstantiationSpec, MAX_INSTANCES, is_closed, visit_named};
    use crate::lang::resolve::substitute;
    use crate::lang::span::{LangError, Span};
    use crate::lang::typed_ir::{
        NodeId, StateSetsAt, Ty, TypeTable, drop_full_sets, expr_id, state_sets,
    };
    use std::cell::RefCell;
    use std::collections::{BTreeMap, BTreeSet, VecDeque};

    /// First node of a copy, above every parsed node and below every staged one.
    const FIRST_NODE: u32 = 0x2000_0000;

    /// A program without the generic declarations that call rules through a bound.
    pub(crate) struct Specialized {
        pub(crate) program: Program,
        /// Names of the replaced `fn`s.
        pub(crate) templates: BTreeSet<String>,
        /// Names of the copies.
        pub(crate) copies: BTreeSet<String>,
        /// The states of the receiver of each rule call through a bound, where the argument of the
        /// parameter that types it excludes some.
        pub(crate) receivers: BTreeMap<NodeId, BTreeSet<String>>,
    }

    fn is_bounded(p: &GenericParam) -> bool {
        matches!(p, GenericParam::Type { abi_bound: Some(_), .. })
    }

    /// Name and parameters of a declaration that may be a template.
    fn header(item: &TopItem) -> Option<(&str, &[GenericParam])> {
        let (name, params) = match item {
            TopItem::Fn(f) => (&f.name, &f.generic_params),
            TopItem::Machine(m) => (&m.name, &m.generic_params),
            _ => return None,
        };
        params.iter().any(is_bounded).then_some((name, params))
    }

    fn params_mut(item: &mut TopItem) -> Option<(&mut String, &mut Vec<GenericParam>)> {
        match item {
            TopItem::Fn(f) => Some((&mut f.name, &mut f.generic_params)),
            TopItem::Machine(m) => Some((&mut m.name, &mut m.generic_params)),
            _ => None,
        }
    }

    /// Whether a copy fixes each parameter: a bounded one, or one that a bound mentions, whose value
    /// the `abi` of the machine determines.
    fn fixed(params: &[GenericParam]) -> Vec<bool> {
        let mut bounds = params.iter().filter_map(|p| match p {
            GenericParam::Type { abi_bound, .. } => abi_bound.clone(),
            _ => None,
        });
        let bounds: Vec<TypeExpr> = bounds.by_ref().collect();
        let mentioned = |name: &str| {
            let name = [name.to_owned()];
            bounds.iter().any(|b| {
                let mut filled = b.clone();
                substitute(&mut filled, &name, &[TypeExpr::Unit]).is_err() || filled != *b
            })
        };
        params.iter().map(|p| is_bounded(p) || mentioned(p.name())).collect()
    }

    /// Names of the parameters that a copy fixes, or of the others.
    fn names(params: &[GenericParam], fix: bool) -> Vec<String> {
        let of = params.iter().zip(fixed(params)).filter(|(_, fixed)| *fixed == fix);
        of.map(|(p, _)| p.name().to_owned()).collect()
    }

    /// The values that `args` gives to the parameters that a copy fixes.
    fn fixed_args(params: &[GenericParam], args: &[TypeExpr]) -> Vec<TypeExpr> {
        let given = args.iter().zip(fixed(params)).filter(|(_, fixed)| *fixed);
        given.map(|(t, _)| t.clone()).collect()
    }

    fn drop_fixed<T>(params: &[GenericParam], args: &mut Vec<T>) {
        let mut fixed = fixed(params).into_iter();
        args.retain(|_| !fixed.next().unwrap_or(false));
    }

    fn written(args: Option<&[Ty]>) -> Vec<TypeExpr> {
        args.unwrap_or_default().iter().map(Ty::written).collect()
    }

    type Templates<'p> = BTreeMap<&'p str, &'p TopItem>;

    fn single(item: TopItem, of: &Program) -> Program {
        Program {
            items: vec![item],
            tests: Vec::new(),
            modules: Vec::new(),
            decl_modules: of.decl_modules.clone(),
            pub_decls: BTreeSet::new(),
        }
    }

    /// `true` when `item` calls a rule on a value of a bounded parameter, or gives one to a member
    /// of `known`.
    fn calls_through_bound(
        program: &Program,
        item: &TopItem,
        known: &Templates<'_>,
        types: &TypeTable,
    ) -> bool {
        let Some((_, params)) = header(item) else {
            return false;
        };
        let own = names(params, true);
        let found = std::cell::Cell::new(false);
        let mentions = |t: &TypeExpr| {
            visit_named(t, &mut |n, _| found.set(found.get() || own.iter().any(|x| x == n)));
        };
        let applied = |n: &str, args: &[TypeExpr]| {
            if let Some((_, params)) = known.get(n).and_then(|t| header(t)) {
                fixed_args(params, args).iter().for_each(&mentions);
            }
        };
        let mut body = single(item.clone(), program);
        for_each_expr_mut(&mut body, &mut |e| {
            match &*e {
                Expr::MethodCall { base, .. } => {
                    if let Some(Ty::Param(p)) = types.expr(base) {
                        found.set(found.get() || own.contains(p));
                    }
                }
                Expr::Call { callee, .. } => applied(callee, &written(types.arguments(e))),
                _ => {}
            }
            if let Some(t) = types.expr(e).map(Ty::written) {
                visit_named(&t, &mut |n, args| applied(n, args));
            }
        });
        edit_program_types(&mut body, &|t| visit_named(t, &mut |n, args| applied(n, args)));
        found.get()
    }

    fn templates<'p>(program: &'p Program, types: &TypeTable) -> Templates<'p> {
        let mut out = Templates::new();
        loop {
            let before = out.len();
            for item in &program.items {
                if let Some((name, _)) = header(item)
                    && !out.contains_key(name)
                    && calls_through_bound(program, item, &out, types)
                {
                    out.insert(name, item);
                }
            }
            if out.len() == before {
                return out;
            }
        }
    }

    /// The parameters of the declaration being rewritten.
    struct Scope<'a> {
        /// The replaced parameters and their values.
        params: &'a [String],
        args: &'a [TypeExpr],
        /// The parameters that remain.
        open: &'a [String],
        span: Span,
    }

    type CopyKey<'p> = (&'p str, String, Vec<StateSetsAt>);

    struct Specializer<'p, 't> {
        templates: Templates<'p>,
        types: &'t TypeTable,
        /// Names of the declared values and types and of the copies.
        names: BTreeSet<String>,
        /// By the template, the name that its arguments give, and the state sets in each of them,
        /// which that name omits.
        copies: BTreeMap<CopyKey<'p>, String>,
        /// The declared states of each machine and copy that has any.
        states: BTreeMap<String, BTreeSet<String>>,
        /// Copies that are not made yet.
        waiting: VecDeque<(&'p TopItem, Vec<TypeExpr>, String)>,
        /// The states of the receiver of each rule call in a copy, where it goes through a bound
        /// whose argument excludes some, in the order of [`for_each_expr_mut`].
        receivers: Vec<Option<BTreeSet<String>>>,
        error: Option<LangError>,
    }

    impl<'p> Specializer<'p, '_> {
        fn fail(&mut self, error: LangError) {
            self.error.get_or_insert(error);
        }

        /// The copy of the template `name` for the generic arguments `args`, written in `scope`.
        fn copy(&mut self, name: &str, args: &[TypeExpr], scope: &Scope<'_>) -> Option<String> {
            let (&name, &item) = self.templates.get_key_value(name)?;
            let (_, params) = header(item)?;
            let mut args = fixed_args(params, args);
            for t in &mut args {
                self.rewrite_type(t, scope);
                if !is_closed(t, scope.open) {
                    self.fail(LangError::refusal(
                        "abi-bound-unsatisfied",
                        scope.span,
                        format!(
                            "`{name}` calls rules of its argument, so its machine must be known \
                             here, but `{t:?}` depends on a parameter of the enclosing declaration"
                        ),
                    ));
                    return None;
                }
            }
            let mut copy = InstantiationSpec::function(name, args.clone()).mangled_name();
            let sets = args.iter_mut().map(|t| {
                drop_full_sets(t, &|m| self.states.get(m));
                state_sets(t)
            });
            let key = (name, copy.clone(), sets.collect());
            if let Some(copy) = self.copies.get(&key) {
                return Some(copy.clone());
            }
            if self.copies.len() >= MAX_INSTANCES {
                self.fail(LangError::refusal(
                    "instantiation-limit",
                    scope.span,
                    format!("the uses of `{name}` need more than {MAX_INSTANCES} copies"),
                ));
                return None;
            }
            while !self.names.insert(copy.clone()) {
                copy.push('_');
            }
            self.copies.insert(key, copy.clone());
            if let Some(states) = self.states.get(name).cloned() {
                self.states.insert(copy.clone(), states);
            }
            self.waiting.push_back((item, args, copy.clone()));
            Some(copy)
        }

        fn bounds_of(&self, name: &str) -> &'p [GenericParam] {
            self.templates.get(name).and_then(|t| header(t)).map_or(&[], |(_, params)| params)
        }

        /// Puts the arguments of `scope` in `t`, and copies in place of the templates it names.
        fn rewrite_type(&mut self, t: &mut TypeExpr, scope: &Scope<'_>) {
            // The checker already refused an argument that is out of range.
            let _ = substitute(t, scope.params, scope.args);
            self.rename_type(t, scope);
        }

        fn rename_type(&mut self, t: &mut TypeExpr, scope: &Scope<'_>) {
            t.children_mut().for_each(|t| self.rename_type(t, scope));
            if let TypeExpr::Named(n, args) = t {
                let closed = Scope { params: &[], args: &[], ..*scope };
                if let Some(copy) = self.copy(n, args, &closed) {
                    drop_fixed(self.bounds_of(n), args);
                    *n = copy;
                }
            }
        }

        /// The copy of the machine template `name` that the type `t` applies.
        fn copy_in(&mut self, name: &str, t: Option<TypeExpr>, scope: &Scope<'_>) -> Option<String> {
            if !self.templates.contains_key(name) {
                return None;
            }
            let mut applied = None;
            visit_named(&t?, &mut |n, args| {
                if n == name && applied.is_none() {
                    applied = Some(args.to_vec());
                }
            });
            self.copy(name, &applied?, scope)
        }

        fn rewrite_pat(&mut self, p: &mut Pat, scope: &Scope<'_>) {
            let t = self.types.pat(p).map(Ty::written);
            if let Pat::Ctor { enum_name, .. } | Pat::CtorStruct { enum_name, .. } = p
                && let Some(copy) = self.copy_in(enum_name, t, scope)
            {
                *enum_name = copy;
            }
            match p {
                Pat::At(_, p, _)
                | Pat::Some(p, _)
                | Pat::Ok(p, _)
                | Pat::Err(p, _)
                | Pat::ListSingle(p, _) => self.rewrite_pat(p, scope),
                Pat::Or(a, b, _)
                | Pat::Tuple(a, b, _, _)
                | Pat::ListCons { head: a, tail: b, .. } => {
                    self.rewrite_pat(a, scope);
                    self.rewrite_pat(b, scope);
                }
                Pat::TupleList(ps, _) | Pat::Ctor { args: ps, .. } => {
                    for p in ps {
                        self.rewrite_pat(p, scope);
                    }
                }
                Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
                    for f in fields {
                        if let FieldPat::Named(_, p) = f {
                            self.rewrite_pat(p, scope);
                        }
                    }
                }
                _ => {}
            }
        }

        /// Names the copies in `e` itself, but not in its subexpressions or written types.
        fn rewrite_expr(&mut self, e: &mut Expr, scope: &Scope<'_>) {
            let scope = &Scope { span: e.span(), ..*scope };
            let args = written(self.types.arguments(e));
            let t = self.types.expr(e).map(Ty::written);
            match e {
                Expr::Call { callee: name, explicit_type_args, .. }
                | Expr::MachineInit { machine: name, explicit_type_args, .. }
                | Expr::MachineRun { machine: name, explicit_type_args, .. } => {
                    if let Some(copy) = self.copy(name, &args, scope) {
                        drop_fixed(self.bounds_of(name), explicit_type_args);
                        *name = copy;
                    }
                }
                Expr::QualCall { ns: name, explicit_type_args, .. }
                | Expr::CtorStruct { enum_name: name, explicit_type_args, .. } => {
                    if let Some(copy) = self.copy_in(name, t, scope) {
                        drop_fixed(self.bounds_of(name), explicit_type_args);
                        *name = copy;
                    }
                }
                Expr::MethodCall { base, .. } => {
                    let arg = match self.types.expr(base) {
                        Some(Ty::Param(p)) => scope.params.iter().position(|x| x == p),
                        _ => None,
                    };
                    self.receivers.push(match arg.and_then(|i| scope.args.get(i)) {
                        Some(TypeExpr::MachineStates(_, states)) => Some((**states).clone()),
                        _ => None,
                    });
                }
                Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => self.rewrite_pat(pat, scope),
                Expr::Lambda { params, .. } => {
                    for p in params {
                        self.rewrite_pat(p, scope);
                    }
                }
                Expr::Match { arms, .. } => {
                    for (p, _) in arms {
                        self.rewrite_pat(p, scope);
                    }
                }
                Expr::TemporalMatch { clauses, .. } => {
                    for c in clauses {
                        if let QueryClause::Let(p, ..) = c {
                            self.rewrite_pat(p, scope);
                        }
                    }
                }
                _ => {}
            }
        }

        /// Refuses a law over the steps or runs of a template: it holds for each argument, and Core
        /// has no rule that covers them all.
        fn check_law(&mut self, l: &LawDecl) {
            if let LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } = &l.body
                && self.templates.contains_key(machine.as_str())
            {
                self.fail(LangError::refusal(
                    "abi-bound-unsatisfied",
                    l.span,
                    format!(
                        "law `{}` ranges over every argument of `{machine}`, which calls rules of \
                         its argument, so the machine of the argument must be known",
                        l.name
                    ),
                ));
            }
        }

        /// Rewrites the only item of `p`, or its tests.
        fn rewrite(&mut self, p: &mut Program, scope: &Scope<'_>) {
            for_each_expr_mut(p, &mut |e| self.rewrite_expr(e, scope));
            for_each_pat_mut(p, &mut |pat| self.rewrite_pat(pat, scope));
            for_each_root_mut(p, &mut |e| bind_consts(e, scope));
            for item in &mut p.items {
                match item {
                    TopItem::Law(l) => self.check_law(l),
                    TopItem::LawGroup(g) => {
                        for l in &g.laws {
                            self.check_law(l);
                        }
                    }
                    TopItem::Effect(h) | TopItem::Abi(h) => {
                        for l in &h.laws {
                            self.check_law(l);
                        }
                    }
                    TopItem::Refinement(r) => {
                        self.rename_type(&mut r.impl_ty, scope);
                        self.rename_type(&mut r.spec_ty, scope);
                        for p in &mut r.generic_params {
                            if let GenericParam::RefBound { impl_ty, spec_ty, .. } = p {
                                self.rename_type(impl_ty, scope);
                                self.rename_type(spec_ty, scope);
                            }
                        }
                    }
                    _ => {}
                }
            }
            let cx = RefCell::new(self);
            edit_program_types(p, &|t| cx.borrow_mut().rewrite_type(t, scope));
        }
    }

    /// Binds in `e` the const parameters that `scope` fixes and `e` reads as values.
    fn bind_consts(e: &mut Expr, scope: &Scope<'_>) {
        for (name, arg) in scope.params.iter().zip(scope.args) {
            let TypeExpr::ConstNat(n) = arg else { continue };
            if !expr_any(e, &|x| matches!(x, Expr::Var(v, _) if v == name)) {
                continue;
            }
            let span = e.span();
            let body = std::mem::replace(e, Expr::Unit(span));
            *e = Expr::Let {
                pat: Pat::Var(name.clone(), span),
                ty: Some(Box::new(TypeExpr::Int)),
                value: Box::new(Expr::Int(i128::from(n.constant()), span)),
                body: Box::new(body),
                span,
            };
        }
    }

    /// `program` with a copy of each generic declaration that calls rules through a bound for every
    /// machine that a use supplies, or `None` when there is no such declaration.
    ///
    /// # Errors
    ///
    /// Refuses a use whose machine depends on a parameter of the declaration that contains it.
    pub(crate) fn specialize_bounded(
        program: &Program,
        types: &TypeTable,
    ) -> Result<Option<Specialized>, LangError> {
        let templates = templates(program, types);
        if templates.is_empty() {
            return Ok(None);
        }
        let declared = program.items.iter().filter_map(crate::lang::resolve::decl_key);
        let mut cx = Specializer {
            names: declared.map(|(_, name)| name).collect(),
            templates,
            types,
            copies: BTreeMap::new(),
            states: declared_states(program),
            waiting: VecDeque::new(),
            receivers: Vec::new(),
            error: None,
        };
        // The first check resolved every import, and no module contains the copies.
        let mut out = Program { modules: Vec::new(), items: Vec::new(), ..program.clone() };
        for item in &program.items {
            if header(item).is_some_and(|(name, _)| cx.templates.contains_key(name)) {
                continue;
            }
            let params = match item {
                TopItem::Fn(f) => f.generic_params.as_slice(),
                TopItem::Struct(d) => &d.generic_params,
                TopItem::Enum(d) => &d.generic_params,
                TopItem::Machine(d) => &d.generic_params,
                TopItem::Abi(d) | TopItem::Effect(d) => &d.generic_params,
                TopItem::Refinement(d) => &d.generic_params,
                _ => &[],
            };
            let open = GenericParam::names(params);
            let mut p = single(item.clone(), program);
            let span = crate::lang::resolve::item_span(item);
            cx.rewrite(&mut p, &Scope { params: &[], args: &[], open: &open, span });
            out.items.append(&mut p.items);
        }
        let mut tests = Program { items: Vec::new(), ..out.clone() };
        let scope = Scope { params: &[], args: &[], open: &[], span: Span::default() };
        cx.rewrite(&mut tests, &scope);
        out.tests = tests.tests;

        let mut made = Program { items: Vec::new(), tests: Vec::new(), ..out.clone() };
        cx.receivers.clear();
        while let Some((item, args, name)) = cx.waiting.pop_front() {
            if cx.error.is_some() {
                break;
            }
            let Some((source, params)) = header(item) else {
                continue;
            };
            let (bounded, open) = (names(params, true), names(params, false));
            let scope = Scope {
                params: &bounded,
                args: &args,
                open: &open,
                span: crate::lang::resolve::item_span(item),
            };
            let mut p = single(item.clone(), program);
            if let Some((copy, params)) = p.items.first_mut().and_then(params_mut) {
                copy.clone_from(&name);
                let declared = params.clone();
                drop_fixed(&declared, params);
            }
            cx.rewrite(&mut p, &scope);
            made.items.append(&mut p.items);
            for ns in [Ns::Value, Ns::Type, Ns::Machine] {
                if let Some(owner) = program.decl_modules.get(ns, source).cloned() {
                    out.decl_modules.insert((ns, name.clone()), owner);
                }
            }
        }
        if let Some(error) = cx.error {
            return Err(error);
        }
        crate::lang::ast::assign_node_ids_from(&mut made, FIRST_NODE);
        let mut in_order = cx.receivers.into_iter();
        let mut receivers = BTreeMap::new();
        for_each_expr_mut(&mut made, &mut |e| {
            if matches!(e, Expr::MethodCall { .. })
                && let Some(states) = in_order.next().flatten()
            {
                receivers.insert(expr_id(e), states);
            }
        });
        out.items.append(&mut made.items);
        let fns = cx.templates.into_iter().filter(|(_, t)| matches!(t, TopItem::Fn(_)));
        Ok(Some(Specialized {
            program: out,
            templates: fns.map(|(name, _)| name.to_owned()).collect(),
            copies: cx.copies.into_values().collect(),
            receivers,
        }))
    }

    /// Applies `f` to every expression of `program`, before its subexpressions.
    fn for_each_expr_mut(program: &mut Program, f: &mut dyn FnMut(&mut Expr)) {
        fn visit(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
            f(e);
            for_each_child_mut(e, &mut |child| visit(child, f));
        }
        for_each_root_mut(program, &mut |e| visit(e, f));
    }

    /// Applies `f` to every pattern of a rule in `program` that is not inside an expression.
    fn for_each_pat_mut(program: &mut Program, f: &mut dyn FnMut(&mut Pat)) {
        fn state(st: &mut StateExpr, f: &mut dyn FnMut(&mut Pat)) {
            match st {
                StateExpr::If { then_st, else_st, .. } => {
                    state(then_st, f);
                    state(else_st, f);
                }
                StateExpr::Match { arms, .. } => {
                    for (p, st) in arms {
                        f(p);
                        state(st, f);
                    }
                }
                _ => {}
            }
        }
        for item in &mut program.items {
            let TopItem::Machine(m) = item else { continue };
            for item in &mut m.items {
                let MachineItem::Rule(r) = item else { continue };
                if let Some(t) = &mut r.state_trans {
                    match &mut t.from {
                        StatePat::Unit(_) => {}
                        StatePat::Tuple(_, ps) => ps.iter_mut().for_each(&mut *f),
                        StatePat::Struct(_, fs) => {
                            for field in fs {
                                if let FieldPat::Named(_, p) = field {
                                    f(p);
                                }
                            }
                        }
                    }
                    state(&mut t.to, f);
                }
                for d in &mut r.diffs {
                    f(&mut d.pat);
                }
                for clause in &mut r.where_clauses {
                    if let WhereClause::Let(p, ..) | WhereClause::LetElse(p, ..) = clause {
                        f(p);
                    }
                    let (WhereClause::RequiresElse(_, arm, _) | WhereClause::LetElse(_, _, arm, _)) =
                        clause
                    else {
                        continue;
                    };
                    for item in &mut arm.items {
                        match item {
                            ElseItem::Let(p, ..) => f(p),
                            ElseItem::Goto(st, _) => state(st, f),
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    /// Applies `f` to every direct subexpression of `e`.
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive traversal over every surface ast::Expr variant without a wildcard arm"
    )]
    fn for_each_child_mut(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
        fn binds(binds: &mut [HookBind], f: &mut dyn FnMut(&mut Expr)) {
            for b in binds {
                b.args.iter_mut().for_each(&mut *f);
                f(&mut b.result);
            }
        }
        match e {
            Expr::Unit(_)
            | Expr::Int(..)
            | Expr::BigInt(..)
            | Expr::Float(..)
            | Expr::Bool(..)
            | Expr::Str(..)
            | Expr::None(_)
            | Expr::Var(..)
            | Expr::Unconstrained(..) => {}
            Expr::Some(e, _)
            | Expr::Ok(e, _)
            | Expr::Err(e, _)
            | Expr::Try(e, _)
            | Expr::Discard(e, _)
            | Expr::Unary { expr: e, .. }
            | Expr::Field { base: e, .. }
            | Expr::IsPat { expr: e, .. }
            | Expr::Lambda { body: e, .. }
            | Expr::Forall { pred: e, .. }
            | Expr::Exists { pred: e, .. } => f(e),
            Expr::Tuple(a, b, _, _)
            | Expr::Pipe { lhs: a, rhs: b, .. }
            | Expr::Binary { lhs: a, rhs: b, .. }
            | Expr::ListCons { head: a, tail: b, .. } => {
                f(a);
                f(b);
            }
            Expr::TupleList(es, _) | Expr::List(es, _) | Expr::Call { args: es, .. } => {
                es.iter_mut().for_each(f);
            }
            Expr::QualCall { args, .. } => args.iter_mut().flatten().for_each(f),
            Expr::MethodCall { base, args, .. } => {
                f(base);
                args.iter_mut().for_each(f);
            }
            Expr::CtorStruct { fields, .. } => fields.iter_mut().for_each(|(_, e)| f(e)),
            Expr::StructLit { base, fields, .. } => {
                if let Some(b) = base {
                    f(b);
                }
                for (_, e) in fields {
                    f(e);
                }
            }
            Expr::MachineInit { fields, hook_binds, .. } => {
                for (_, e) in fields {
                    f(e);
                }
                binds(hook_binds, f);
            }
            Expr::MachineRun { fields, handle_arms, hook_binds, .. } => {
                for (_, e) in fields {
                    f(e);
                }
                for a in handle_arms {
                    f(&mut a.arg);
                }
                binds(hook_binds, f);
            }
            Expr::ListFold { list, init, body, .. } => {
                f(list);
                f(init);
                f(body);
            }
            Expr::Assert { cond, rest, .. } => {
                f(cond);
                if let Some(r) = rest {
                    f(r);
                }
            }
            Expr::Let { value, body, .. } => {
                f(value);
                f(body);
            }
            Expr::If { cond, then_br, else_br, .. } => {
                f(cond);
                f(then_br);
                f(else_br);
            }
            Expr::Match { scrutinee, arms, .. } => {
                f(scrutinee);
                for (_, e) in arms {
                    f(e);
                }
            }
            Expr::TemporalMatch { trace, clauses, then_br, else_br, .. } => {
                f(trace);
                for c in clauses {
                    match c {
                        QueryClause::Requires(e, _)
                        | QueryClause::RequiresForall { pred: e, .. }
                        | QueryClause::Let(_, e, _) => f(e),
                    }
                }
                f(then_br);
                f(else_br);
            }
            Expr::HandleEffect { expr, handlers, .. } => {
                f(expr);
                for (_, h) in handlers {
                    f(h);
                }
            }
        }
    }

    /// Applies `f` to every expression of `program` that is not a subexpression.
    fn for_each_root_mut(program: &mut Program, f: &mut dyn FnMut(&mut Expr)) {
        fn state(st: &mut StateExpr, f: &mut dyn FnMut(&mut Expr)) {
            match st {
                StateExpr::Unit(_) => {}
                StateExpr::Tuple(_, es) => es.iter_mut().for_each(f),
                StateExpr::Struct(_, fs) => fs.iter_mut().for_each(|(_, e)| f(e)),
                StateExpr::If { cond, then_st, else_st } => {
                    f(cond);
                    state(then_st, f);
                    state(else_st, f);
                }
                StateExpr::Match { scrutinee, arms } => {
                    f(scrutinee);
                    for (_, st) in arms {
                        state(st, f);
                    }
                }
            }
        }
        fn rule(r: &mut RuleDecl, f: &mut dyn FnMut(&mut Expr)) {
            if let Some(t) = &mut r.state_trans {
                state(&mut t.to, f);
            }
            r.diffs.iter_mut().filter_map(|d| d.after.as_mut()).for_each(&mut *f);
            for clause in &mut r.where_clauses {
                match clause {
                    WhereClause::Requires(e, _)
                    | WhereClause::Emit(e, _)
                    | WhereClause::Let(_, e, _) => f(e),
                    WhereClause::RequiresElse(e, arm, _) | WhereClause::LetElse(_, e, arm, _) => {
                        f(e);
                        for item in &mut arm.items {
                            match item {
                                ElseItem::Let(_, e, _)
                                | ElseItem::Emit(e, _)
                                | ElseItem::Update(_, e, _) => f(e),
                                ElseItem::Goto(st, _) => state(st, f),
                            }
                        }
                    }
                }
            }
            r.ret_expr.iter_mut().for_each(f);
        }
        fn grammar(items: &mut [GrammarItemDecl], f: &mut dyn FnMut(&mut Expr)) {
            for item in items {
                match item {
                    GrammarItemDecl::Rule { items, guard, .. } => {
                        for i in items {
                            match i {
                                GrammarItem::ByteRead { len_expr: Some(e), .. } => f(e),
                                GrammarItem::TypedNonTerm { args, .. } => {
                                    args.iter_mut().for_each(&mut *f);
                                }
                                _ => {}
                            }
                        }
                        if let Some(e) = guard {
                            f(e);
                        }
                    }
                    GrammarItemDecl::NonTermBlock { items, .. } => grammar(items, f),
                    _ => {}
                }
            }
        }
        let law = |l: &mut LawDecl, f: &mut dyn FnMut(&mut Expr)| f(law_body_mut(l));
        for item in &mut program.items {
            match item {
                TopItem::Const { value, .. } => f(value),
                TopItem::Fn(d) => {
                    d.decreases.iter_mut().chain(&mut d.requires).for_each(&mut *f);
                    f(&mut d.body);
                }
                TopItem::Query(q) => f(&mut q.body),
                TopItem::Law(l) => law(l, f),
                TopItem::LawGroup(g) => g.laws.iter_mut().for_each(|l| law(l, f)),
                TopItem::Effect(h) | TopItem::Abi(h) => h.laws.iter_mut().for_each(|l| law(l, f)),
                TopItem::Refinement(r) => r.map_expr.iter_mut().for_each(&mut *f),
                TopItem::Grammar(g) => grammar(&mut g.items, f),
                TopItem::Machine(m) => {
                    for item in &mut m.items {
                        if let MachineItem::Rule(r) = item {
                            rule(r, f);
                        }
                    }
                }
                _ => {}
            }
        }
        for t in &mut program.tests {
            for b in &mut t.hook_binds {
                b.args.iter_mut().for_each(&mut *f);
                f(&mut b.result);
            }
            f(&mut t.body);
        }
    }
}
