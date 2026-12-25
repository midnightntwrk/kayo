//! Lean predicates for the part of a Kayo type that the emitted Lean type does not express.
//!
//! A Lean value of the emitted type may be a machine in a state outside its state set
//! (`Conn::Open`), or a `KayoMap` that no evaluation makes. A statement that quantifies over such
//! values is about more than the Kayo statement: a false premise proves every goal, and a
//! specification may start where it has no start. Every place that quantifies over Lean values
//! therefore states the predicate of their Kayo type, from [`Wf`].

use super::{LeanUnsupported, StepScope, hook_field, lean_ident, lean_type};
use crate::lang::core_ir::{
    AdmittedStates, CoreMachine, CoreProgram, LawBody, LawDecl, TypeExpr, VariantKind,
};
use crate::lang::resolve::member_type;
use std::fmt::Write as _;

/// Variants of a data type with their named (or positional, unnamed) fields; a struct is one
/// unnamed variant.
type Variants = Vec<(String, Vec<(String, TypeExpr)>)>;

/// Field of the representation of a machine value that has its state.
const STATE_FIELD: &str = "__state";

/// Field of the representation of a pool of machines that has its elements.
const POOL_FIELD: &str = "items";

/// What [`Wf::reaches`] searches a type for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Goal {
    /// A machine state set.
    StateSets,
    /// A `KayoMap` or `KayoSet`.
    Collections,
}

/// The predicates that the values of a type satisfy.
pub(super) struct Wf<'a> {
    core: &'a CoreProgram,
    /// Whether every `KayoMap` and `KayoSet` must be canonical (`KayoMap.WF`, `KayoSet.WF`), as
    /// the `BTreeMap` and `BTreeSet` of `CoreEval` are. Without it, a predicate is decidable.
    canonical: bool,
    /// Whether a `Pool` of machines that no `struct` replaced has a predicate. The configuration of
    /// a `Sem` refuses one.
    pools: bool,
    visiting: Vec<TypeExpr>,
    fresh: usize,
}

fn conj(parts: Vec<String>) -> Option<String> {
    match parts.len() {
        0 => None,
        1 => parts.into_iter().next(),
        _ => Some(format!("({})", parts.join(" ∧ "))),
    }
}

/// The decidable predicate that the machine values in `value`, of type `ty`, are in the states
/// that `ty` admits; `None` when `ty` has no state set.
///
/// # Errors
/// Returns the refusal of a state set that Lean cannot state.
pub(super) fn state_set_pred(
    core: &CoreProgram,
    ty: &TypeExpr,
    value: &str,
) -> Result<Option<String>, LeanUnsupported> {
    Wf::states(core).of(&core.value_type(ty), value)
}

/// The declared types `types` of `m` with the state sets `sets` in the arguments of the instance.
fn restricted<'t>(
    core: &CoreProgram,
    m: &CoreMachine,
    sets: &AdmittedStates,
    own: impl IntoIterator<Item = &'t TypeExpr>,
    declared: impl FnOnce(&crate::lang::core_ir::MachineTemplate) -> Vec<TypeExpr>,
) -> Result<Vec<TypeExpr>, LeanUnsupported> {
    if sets.in_args().is_empty() {
        return Ok(own.into_iter().map(|t| core.value_type(t)).collect());
    }
    let Some(template) = &m.template else {
        return Err(LeanUnsupported::StateSet(m.name.clone()));
    };
    let args = restrict_args(sets, &template.args, &m.name)?;
    let close = |t: &TypeExpr| core.value_type(&member_type(t, &template.params, &args));
    Ok(declared(template).iter().map(close).collect())
}

/// `args` with every state set of `sets`.
fn restrict_args(
    sets: &AdmittedStates,
    args: &[TypeExpr],
    machine: &str,
) -> Result<Vec<TypeExpr>, LeanUnsupported> {
    let restricted = sets.restrict_args(args);
    if AdmittedStates::of_args(&restricted).in_args() == sets.in_args() {
        Ok(restricted)
    } else {
        Err(LeanUnsupported::StateSet(machine.to_owned()))
    }
}

/// The type of each parameter of rule `idx` of `m`, whose arguments have the state sets `sets`,
/// then the return type if the rule has one.
pub(super) fn signature(
    core: &CoreProgram,
    m: &CoreMachine,
    sets: &AdmittedStates,
    idx: usize,
) -> Result<Vec<TypeExpr>, LeanUnsupported> {
    let r = &m.rules[idx];
    let own = r
        .input
        .iter()
        .chain(&r.extra_inputs)
        .map(|(_, t)| t)
        .chain(&r.ret_ty);
    restricted(core, m, sets, own, |t| t.rules[idx].types.clone())
}

/// The `abi` that `m`, whose arguments have the state sets `sets`, implements.
pub(super) fn abi_type(
    core: &CoreProgram,
    m: &CoreMachine,
    sets: &AdmittedStates,
) -> Result<Option<TypeExpr>, LeanUnsupported> {
    let own: Vec<&TypeExpr> = m.abi_ifaces(core).collect();
    let types = restricted(core, m, sets, own, |t| {
        t.ifaces
            .iter()
            .filter(|ty| core.is_abi_iface(ty))
            .cloned()
            .collect()
    })?;
    Ok(types.into_iter().next())
}

impl<'a> Wf<'a> {
    /// Predicates on canonical collections and machine states.
    pub(super) const fn canonical(core: &'a CoreProgram) -> Self {
        Self {
            core,
            canonical: true,
            pools: false,
            visiting: Vec::new(),
            fresh: 0,
        }
    }

    /// The predicates of [`Self::canonical`] for the premises of a law.
    const fn premises(core: &'a CoreProgram) -> Self {
        let mut wf = Self::canonical(core);
        wf.pools = true;
        wf
    }

    /// Decidable predicates on machine states only.
    pub(super) const fn states(core: &'a CoreProgram) -> Self {
        Self {
            core,
            canonical: false,
            pools: true,
            visiting: Vec::new(),
            fresh: 0,
        }
    }

    fn var(&mut self) -> String {
        self.fresh += 1;
        format!("__wf{}", self.fresh)
    }

    fn machine(&self, name: &str) -> Option<&'a CoreMachine> {
        self.core.machines.iter().find(|m| m.name == name)
    }

    /// The machine of a `Trace` or `Pool` and the state sets of its reference.
    fn member(&self, ty: &TypeExpr) -> Option<(&'a CoreMachine, AdmittedStates)> {
        let TypeExpr::Named(name, _) = ty.unrestricted() else {
            return None;
        };
        let sets = match ty {
            TypeExpr::MachineStates(_, sets) => sets.clone(),
            _ => AdmittedStates::default(),
        };
        Some((self.machine(name)?, sets))
    }

    fn data(&self, name: &str, args: &[TypeExpr]) -> Option<Variants> {
        let fields = |params: &[String], fs: Vec<(String, TypeExpr)>| {
            fs.into_iter()
                .map(|(n, t)| (n, self.core.value_type(&member_type(&t, params, args))))
                .collect::<Vec<_>>()
        };
        if let Some(s) = self.core.structs.iter().find(|s| s.name == name) {
            let fs = s
                .fields
                .iter()
                .map(|f| (f.name.clone(), f.ty.clone()))
                .collect();
            return Some(vec![(String::new(), fields(&s.generic_param_names(), fs))]);
        }
        let e = self.core.enums.iter().find(|e| e.name == name)?;
        let params = e.generic_param_names();
        let variant = |v: &crate::lang::core_ir::VariantDecl| {
            (v.name.clone(), fields(&params, variant_fields(&v.kind)))
        };
        Some(e.variants.iter().map(variant).collect())
    }

    /// The predicate on the tapes `value` of `m`, whose arguments have the state sets `sets`.
    pub(super) fn tapes(
        &mut self,
        m: &CoreMachine,
        sets: &AdmittedStates,
        value: &str,
    ) -> Result<Option<String>, LeanUnsupported> {
        let own = m.tapes.iter().map(|t| &t.ty);
        let types = restricted(self.core, m, sets, own, |t| t.tapes.clone())?;
        let mut parts = Vec::new();
        for (tape, ty) in m.tapes.iter().zip(&types) {
            parts.extend(self.of(ty, &format!("{value}.{}", lean_ident(&tape.name)))?);
        }
        Ok(conj(parts))
    }

    /// The predicate on the state `value` of `m`.
    fn state(
        &mut self,
        m: &CoreMachine,
        sets: &AdmittedStates,
        value: &str,
    ) -> Result<Option<String>, LeanUnsupported> {
        let mut variants = Variants::new();
        for (i, v) in m.states.iter().enumerate() {
            let fields = variant_fields(&v.kind);
            let own = fields.iter().map(|(_, t)| t);
            let types = restricted(self.core, m, sets, own, |t| {
                variant_fields(&t.states[i].kind)
                    .into_iter()
                    .map(|(_, t)| t)
                    .collect()
            })?;
            variants.push((
                v.name.clone(),
                fields.iter().map(|(n, _)| n.clone()).zip(types).collect(),
            ));
        }
        self.variants(&variants, value)
    }

    fn event(
        &mut self,
        m: &CoreMachine,
        sets: &AdmittedStates,
        value: &str,
    ) -> Result<Option<String>, LeanUnsupported> {
        let types = restricted(self.core, m, sets, &m.emits, |t| {
            t.emits.iter().cloned().collect()
        })?;
        types.into_iter().next().map_or(Ok(None), |ev| {
            self.of(&TypeExpr::Option(Box::new(ev)), value)
        })
    }

    /// The predicate on the step record `t` of machine `m`.
    fn step_rec(
        &mut self,
        m: &CoreMachine,
        sets: &AdmittedStates,
        t: &str,
    ) -> Result<Option<String>, LeanUnsupported> {
        if admits_only(m.states.iter().map(|v| &v.name), sets) {
            return Err(LeanUnsupported::StateSet(m.name.clone()));
        }
        let parts = [
            self.tapes(m, sets, &format!("{t}.tapes"))?,
            self.state(m, sets, &format!("{t}.state"))?,
            self.event(m, sets, &format!("{t}.event"))?,
        ];
        Ok(conj(parts.into_iter().flatten().collect()))
    }

    /// The predicate on the label `value` of a step of `m`.
    fn label(&mut self, m: &CoreMachine, value: &str) -> Result<Option<String>, LeanUnsupported> {
        let mut variants = vec![("auto".to_owned(), Vec::new())];
        for (idx, r) in m.rules.iter().enumerate() {
            if r.has_input_parens || r.input.is_some() {
                let mut types = signature(self.core, m, &AdmittedStates::default(), idx)?;
                types.truncate(types.len() - usize::from(r.ret_ty.is_some()));
                let fields = types.into_iter().map(|t| (String::new(), t)).collect();
                variants.push((format!("input_{}_{idx}", r.name), fields));
            }
        }
        self.variants(&variants, value)
    }

    fn variants(
        &mut self,
        variants: &Variants,
        t: &str,
    ) -> Result<Option<String>, LeanUnsupported> {
        let cases: Vec<_> = variants
            .iter()
            .map(|(ctor, fields)| {
                (
                    format!(".{ctor}"),
                    fields.iter().map(|(_, ty)| ty).collect::<Vec<_>>(),
                )
            })
            .collect();
        self.cases(&cases, t)
    }

    /// The predicate on `t`, a value of a type with the constructors `cases`.
    fn cases(
        &mut self,
        cases: &[(String, Vec<&TypeExpr>)],
        t: &str,
    ) -> Result<Option<String>, LeanUnsupported> {
        // Only a payload with a collection has a predicate that is not decidable.
        let undecidable = self.canonical
            && (cases.iter().flat_map(|(_, fields)| fields))
                .any(|ty| self.reaches(ty, Goal::Collections, &mut Vec::new()));
        let mut arms = Vec::new();
        for (ctor, fields) in cases {
            let mut inner = Vec::new();
            let mut binders = String::new();
            let mut args = String::new();
            for ty in fields {
                let n = self.var();
                let part = self.of(ty, &n)?;
                let _ = write!(binders, " ({n} : {})", lean_type(self.core, ty));
                let bound = if undecidable || part.is_some() {
                    &n
                } else {
                    "_"
                };
                let _ = write!(args, " {bound}");
                inner.extend(part);
            }
            if let Some(inner) = conj(inner) {
                arms.push(if undecidable {
                    format!("(∀{binders}, {t} = {ctor}{args} → {inner})")
                } else {
                    format!("| {ctor}{args} => decide {}", parens(&inner))
                });
            }
        }
        if undecidable || arms.is_empty() {
            return Ok(conj(arms));
        }
        // Lean refuses a wildcard after the last constructor.
        if arms.len() < cases.len() {
            arms.push("| _ => true".to_owned());
        }
        Ok(Some(format!(
            "((match {t} with {}) = true)",
            arms.join(" ")
        )))
    }

    /// The predicate on the elements of the Lean list `t`.
    fn all(&mut self, elem: &TypeExpr, t: &str) -> Result<Option<String>, LeanUnsupported> {
        let x = self.var();
        Ok(self
            .of(elem, &x)?
            .map(|inner| format!("(∀ {x} ∈ {t}, {inner})")))
    }

    /// The predicate that the machine value `t`, represented by the `struct` `repr`, satisfies
    /// `sets`.
    fn admitted(
        &mut self,
        repr: &TypeExpr,
        sets: &AdmittedStates,
        t: &str,
    ) -> Result<Option<String>, LeanUnsupported> {
        let refusal = || LeanUnsupported::StateSet(lean_type(self.core, repr));
        let TypeExpr::Named(name, _) = repr else {
            return Err(refusal());
        };
        let mut parts = Vec::new();
        if !sets.is_empty() {
            let state = (self.core.structs.iter().find(|s| &s.name == name))
                .and_then(|s| s.fields.iter().find(|f| f.name == STATE_FIELD))
                .ok_or_else(refusal)?;
            let TypeExpr::Named(states, _) = &state.ty else {
                return Err(refusal());
            };
            let states = self
                .core
                .enums
                .iter()
                .find(|e| &e.name == states)
                .ok_or_else(refusal)?;
            if admits_only(states.variants.iter().map(|v| &v.name), sets) {
                let patterns: Vec<_> = sets.iter().map(|s| format!(".{s} ..")).collect();
                parts.push(format!(
                    "({t}.{} matches {})",
                    lean_ident(STATE_FIELD),
                    patterns.join(" | ")
                ));
            }
        }
        if !sets.in_args().is_empty() {
            let inst = self.core.origins.machine_inst(name).ok_or_else(refusal)?;
            let args = restrict_args(sets, &inst.args, name)?;
            let close = |t: &TypeExpr| self.core.value_type(&member_type(t, &inst.params, &args));
            let fields: Vec<_> = inst.tapes.iter().map(|f| (&f.name, close(&f.ty))).collect();
            let payload = |(n, ty): (String, TypeExpr)| (n, close(&ty));
            let states: Variants = (inst.states.iter())
                .map(|v| {
                    (
                        v.name.clone(),
                        variant_fields(&v.kind).into_iter().map(payload).collect(),
                    )
                })
                .collect();
            // The predicate of the representation covers the collections.
            let canonical = std::mem::replace(&mut self.canonical, false);
            for (field, ty) in fields {
                parts.extend(self.of(&ty, &format!("{t}.{}", lean_ident(field)))?);
            }
            parts.extend(self.variants(&states, &format!("{t}.{}", lean_ident(STATE_FIELD)))?);
            self.canonical = canonical;
        }
        Ok(conj(parts))
    }

    /// The predicate on the value `t` of the value type `ty`
    /// ([`CoreProgram::value_type`]), or `None` when every Lean value is admitted.
    ///
    /// # Errors
    /// Returns an error for a recursive type that needs a predicate, for a `Pool` of machines in
    /// the configuration of a `Sem`, and for a state set of a machine without a representation.
    pub(super) fn of(&mut self, ty: &TypeExpr, t: &str) -> Result<Option<String>, LeanUnsupported> {
        if !self.constrains(ty) {
            return Ok(None);
        }
        Ok(match ty {
            TypeExpr::Map(k, v) => {
                let p = self.var();
                let mut parts = Vec::new();
                if self.canonical {
                    parts.push(format!("KayoMap.WF {t}"));
                }
                let inner = [
                    self.of(k, &format!("{p}.1"))?,
                    self.of(v, &format!("{p}.2"))?,
                ];
                if let Some(inner) = conj(inner.into_iter().flatten().collect()) {
                    parts.push(format!("(∀ {p} ∈ {t}.entries, {inner})"));
                }
                conj(parts)
            }
            TypeExpr::Set(a) => {
                let mut parts = Vec::new();
                if self.canonical {
                    parts.push(format!("KayoSet.WF {t}"));
                }
                parts.extend(self.all(a, &format!("{t}.elems"))?);
                conj(parts)
            }
            TypeExpr::Pool(inner) => match inner.unrestricted() {
                TypeExpr::Named(..) if !self.pools => {
                    return Err(LeanUnsupported::MachinePoolTape(lean_type(self.core, inner)));
                }
                TypeExpr::Named(..) => {
                    self.of(&self.pool_map(inner), &format!("{t}.{POOL_FIELD}"))?
                }
                _ => self.of(&self.pool_map(inner), t)?,
            },
            TypeExpr::List(a) => self.all(a, t)?,
            TypeExpr::Trace(m) => match self.member(m) {
                Some((mach, sets)) => {
                    let x = self.var();
                    self.enter(ty)?;
                    let inner = self.step_rec(mach, &sets, &x)?;
                    self.visiting.pop();
                    inner.map(|inner| format!("(∀ {x} ∈ {t}, {inner})"))
                }
                None => self.all(m, t)?,
            },
            TypeExpr::MachineStates(a, sets) => {
                let parts = [self.admitted(a, sets, t)?, self.of(a, t)?];
                conj(parts.into_iter().flatten().collect())
            }
            TypeExpr::Option(a) => self.cases(
                &[("Option.some".to_owned(), vec![a]), ("Option.none".to_owned(), vec![])],
                t,
            )?,
            TypeExpr::Result(ok, err) => self.cases(
                &[
                    ("Except.ok".to_owned(), vec![ok]),
                    ("Except.error".to_owned(), vec![err]),
                ],
                t,
            )?,
            TypeExpr::Tuple(a, b, _) => {
                let parts = [
                    self.of(a, &format!("{t}.1"))?,
                    self.of(b, &format!("{t}.2"))?,
                ];
                conj(parts.into_iter().flatten().collect())
            }
            TypeExpr::Named(n, args) => {
                self.enter(ty)?;
                let inner = if let Some(variants) = self.data(n, args) {
                    if self.core.structs.iter().any(|s| &s.name == n) {
                        let mut parts = Vec::new();
                        for (f, fty) in &variants[0].1 {
                            parts.extend(self.of(fty, &format!("{t}.{}", lean_ident(f)))?);
                        }
                        conj(parts)
                    } else {
                        self.variants(&variants, t)?
                    }
                } else if args.is_empty()
                    && let Some(m) = self.core.machine_step_name(n).and_then(|m| self.machine(m))
                {
                    self.step_rec(m, &AdmittedStates::default(), t)?
                } else {
                    return Err(LeanUnsupported::StateSet(lean_type(self.core, ty)));
                };
                self.visiting.pop();
                inner
            }
            _ => None,
        })
    }

    /// The type of the elements of a `Pool` of `member` by their number.
    fn pool_map(&self, member: &TypeExpr) -> TypeExpr {
        let member = self.core.value_type(member);
        TypeExpr::Map(Box::new(TypeExpr::U64), Box::new(member))
    }

    fn enter(&mut self, ty: &TypeExpr) -> Result<(), LeanUnsupported> {
        if self.visiting.contains(ty) {
            return Err(LeanUnsupported::RecursiveCollection(lean_type(self.core, ty)));
        }
        self.visiting.push(ty.clone());
        Ok(())
    }

    /// Whether a state set, or a collection that must be canonical, is reachable from `ty`.
    fn constrains(&self, ty: &TypeExpr) -> bool {
        self.reaches(ty, Goal::StateSets, &mut Vec::new())
            || (self.canonical && self.reaches(ty, Goal::Collections, &mut Vec::new()))
    }

    /// Whether `goal` is reachable from `ty`, apart from the types in `seen`.
    fn reaches(&self, ty: &TypeExpr, goal: Goal, seen: &mut Vec<TypeExpr>) -> bool {
        let sets = goal == Goal::StateSets;
        match ty {
            TypeExpr::Map(a, b) => {
                !sets || self.reaches(a, goal, seen) || self.reaches(b, goal, seen)
            }
            TypeExpr::Set(a) => !sets || self.reaches(a, goal, seen),
            TypeExpr::Pool(m) => !sets || self.reaches(&self.core.value_type(m), goal, seen),
            TypeExpr::MachineStates(a, _) => sets || self.reaches(a, goal, seen),
            TypeExpr::Option(a) | TypeExpr::List(a) => self.reaches(a, goal, seen),
            TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.reaches(a, goal, seen) || self.reaches(b, goal, seen)
            }
            TypeExpr::Trace(m) => match self.member(m) {
                Some((mach, _)) => {
                    if seen.contains(ty) {
                        return false;
                    }
                    seen.push(ty.clone());
                    (sets && m.has_state_sets()) || self.machine_reaches(mach, goal, seen)
                }
                None => self.reaches(m, goal, seen),
            },
            TypeExpr::Named(n, args) => {
                if seen.contains(ty) {
                    return false;
                }
                seen.push(ty.clone());
                // A machine without a representation has no predicate, so `of` refuses it.
                let machine = if args.is_empty() {
                    self.core.machine_step_name(n).unwrap_or(n)
                } else {
                    n
                };
                match (self.data(n, args), self.machine(machine)) {
                    (Some(variants), _) => {
                        let mut fields = variants.iter().flat_map(|(_, fs)| fs);
                        fields.any(|(_, fty)| self.reaches(fty, goal, seen))
                    }
                    (None, Some(m)) => {
                        (sets && ty.has_state_sets()) || self.machine_reaches(m, goal, seen)
                    }
                    (None, None) => sets && ty.has_state_sets(),
                }
            }
            _ => false,
        }
    }

    fn machine_reaches(&self, m: &CoreMachine, goal: Goal, seen: &mut Vec<TypeExpr>) -> bool {
        let states = m
            .states
            .iter()
            .flat_map(|v| variant_fields(&v.kind))
            .map(|(_, t)| t);
        let types = m
            .tapes
            .iter()
            .map(|t| t.ty.clone())
            .chain(states)
            .chain(m.emits.clone());
        types
            .into_iter()
            .any(|t| self.reaches(&self.core.value_type(&t), goal, seen))
    }
}

/// Whether `sets` leaves out one of `states`.
pub(super) fn admits_only<'s>(
    states: impl IntoIterator<Item = &'s String>,
    sets: &AdmittedStates,
) -> bool {
    !sets.is_empty() && states.into_iter().any(|s| !sets.contains(s))
}

/// `prop` in parentheses, which a compound predicate already has.
fn parens(prop: &str) -> String {
    if prop.starts_with('(') {
        prop.to_owned()
    } else {
        format!("({prop})")
    }
}

fn variant_fields(kind: &VariantKind) -> Vec<(String, TypeExpr)> {
    match kind {
        VariantKind::Unit => Vec::new(),
        VariantKind::Tuple(ts) => ts.iter().map(|t| (String::new(), t.clone())).collect(),
        VariantKind::Struct(fs) => fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
    }
}

/// The premises on the results that the `hooks` of a law give, which `__kayo_hook_*` returns
/// without a check.
fn hook_premises(wf: &mut Wf<'_>) -> Result<Vec<String>, LeanUnsupported> {
    let core = wf.core;
    let mut premises = Vec::new();
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        for f in &h.fns {
            let p = wf.var();
            let result = wf.of(&core.value_type(&f.ret_ty), &format!("{p}.2"))?;
            premises.extend(
                result.map(|r| format!("(∀ {p} ∈ hooks.{}, {r})", hook_field(&h.name, &f.name))),
            );
        }
    }
    Ok(premises)
}

/// The premises of the statement of `law`, each before its arrow: what the values that the law
/// quantifies over satisfy.
///
/// # Errors
/// Returns the refusal of a type whose predicate Lean cannot state.
pub(super) fn law_premises(core: &CoreProgram, law: &LawDecl) -> Result<String, LeanUnsupported> {
    let mut premises = Vec::new();
    let mut wf = Wf::premises(core);
    let any = AdmittedStates::default();
    let machine = |name: &str| core.machines.iter().find(|m| m.name == name);
    match &law.body {
        LawBody::Expr(_) => {}
        LawBody::ForallVal { params, .. } => {
            for p in params {
                let pn = lean_ident(&p.name);
                premises.extend(wf.of(&core.value_type(&p.ty), &pn)?);
            }
        }
        LawBody::Steps { machine: mn, .. } => {
            if let Some(m) = machine(mn) {
                premises.extend(wf.tapes(m, &any, "c1.tapes")?);
                premises.extend(wf.state(m, &any, "c1.state")?);
                premises.extend(wf.event(m, &any, "ev0")?);
                premises.extend(wf.label(m, "lbl")?);
                premises.extend(hook_premises(&mut wf)?);
            }
            premises.push(format!("{mn}Step hooks c1 lbl (.ok c2 ev)"));
        }
        LawBody::Runs { machine: mn, .. } => {
            premises.extend(hook_premises(&mut wf)?);
            let (init, input) = match machine(mn) {
                Some(m) => (wf.tapes(m, &any, "r.tapes")?, wf.label(m, "lbl")?),
                None => (None, None),
            };
            premises.push(if init.is_none() && input.is_none() {
                format!("{mn}Run hooks tr")
            } else {
                let first = machine(mn).and_then(|m| m.states.first());
                let first = first.map_or_else(|| "()".to_owned(), |s| format!("{mn}State.{}", s.name));
                let init = init.map_or_else(String::new, |p| format!(" ∧ {p}"));
                let step = input.map_or_else(
                    || format!("({mn}Step hooks)"),
                    |p| format!("(fun c lbl out => {p} ∧ {mn}Step hooks c lbl out)"),
                );
                format!(
                    "KayoRun (fun r => r.state = {first} ∧ r.event = Option.none{init}) (fun r => {{ tapes := r.tapes, state := r.state }}) (fun r => r.event) {step} tr"
                )
            });
        }
    }
    Ok(premises
        .iter()
        .fold(String::new(), |out, p| out + p + " → "))
}
