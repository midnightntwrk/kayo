//! Runtime check that machine values are in the states that their declared types admit.
//!
//! The checker proves this for every sealed program.
//! A value outside its state set is therefore a defect of the checker, of a transformation of the
//! program or of the caller of the evaluator, and never a refusal of the program.

use std::collections::BTreeSet;

use super::stdlib::coerce_type;
use super::{Env, EvalFlow, StepFlow, Val, World};
use crate::lang::core_ir::{
    AdmittedStates, CoreProgram, FieldDecl, MachineInst, Param, TypeExpr, VariantDecl, VariantKind,
};
use crate::lang::resolve::member_type;

/// The reason of a [`EvalFlow::SoundnessFault`].
pub(super) struct SoundnessFault(String);

impl From<SoundnessFault> for EvalFlow {
    fn from(fault: SoundnessFault) -> Self {
        Self::SoundnessFault(fault.0)
    }
}

impl From<SoundnessFault> for StepFlow {
    fn from(fault: SoundnessFault) -> Self {
        Self::SoundnessFault(fault.0)
    }
}

/// Checks that every machine value in `val` is in a state that `ty` admits.
///
/// The check covers the members of `struct` and `enum` values, and state sets in the generic
/// arguments of a machine.
///
/// # Errors
///
/// Returns a description of the first machine value outside its state set.
pub fn check_runtime_state_set(
    val: &Val,
    ty: &TypeExpr,
    program: &CoreProgram,
) -> Result<(), String> {
    match (ty, val) {
        (TypeExpr::MachineStates(machine, states), _) => {
            check_own_states(val, states)?;
            if !states.in_args().is_empty()
                && let Some(inst) = instance_of(val, program)
            {
                check_instance(val, inst, &states.restrict_args(&inst.args), program)?;
            }
            check_runtime_state_set(val, machine, program)
        }
        (TypeExpr::Option(t), Val::Some(v))
        | (TypeExpr::Result(t, _), Val::Ok(v))
        | (TypeExpr::Result(_, t), Val::Err(v)) => check_runtime_state_set(v, t, program),
        (TypeExpr::Tuple(a, b, _), Val::Tuple(x, y)) => {
            check_runtime_state_set(x, a, program)?;
            check_runtime_state_set(y, b, program)
        }
        (TypeExpr::List(t), Val::List(items)) => {
            items.iter().try_for_each(|v| check_runtime_state_set(v, t, program))
        }
        (TypeExpr::Trace(machine), Val::List(steps)) => {
            steps.iter().try_for_each(|step| check_step(step, machine, program))
        }
        (TypeExpr::Set(t), Val::Set(items)) => {
            items.iter().try_for_each(|v| check_runtime_state_set(v, t, program))
        }
        (TypeExpr::Map(k, t), Val::Map(entries)) => entries.iter().try_for_each(|(key, v)| {
            check_runtime_state_set(key, k, program)?;
            check_runtime_state_set(v, t, program)
        }),
        (TypeExpr::Named(name, args), _) => check_members(val, name, args, program),
        _ => Ok(()),
    }
}

fn check_own_states(val: &Val, states: &AdmittedStates) -> Result<(), String> {
    if states.is_empty() {
        return Ok(());
    }
    let state = match val {
        Val::Struct(s) => s.fields.get("__state").and_then(Val::variant_path),
        Val::Step(s) => s.state.variant_path(),
        _ => None,
    };
    let Some((_, state)) = state else {
        return Err(format!("{val:?} has no machine state, expected one of {:?}", **states));
    };
    if states.contains(state) {
        return Ok(());
    }
    Err(format!("machine value is in state `{state}`, expected one of {:?}", **states))
}

/// Checks the tapes, the state and the event of `step`, a step of a trace of `machine`.
fn check_step(step: &Val, machine: &TypeExpr, program: &CoreProgram) -> Result<(), String> {
    let Val::Step(s) = step else {
        return check_runtime_state_set(step, machine, program);
    };
    let sets = match machine {
        TypeExpr::MachineStates(_, sets) => sets.clone(),
        TypeExpr::Named(_, args) => AdmittedStates::of_args(args),
        _ => AdmittedStates::default(),
    };
    check_own_states(step, &sets)?;
    let Some(m) = program.machines.iter().find(|m| m.name == s.machine) else {
        return Ok(());
    };
    let own = || {
        let tapes: Vec<_> = m.tapes.iter().map(|t| t.ty.clone()).collect();
        (tapes, &m.states, &m.emits, &[][..], Vec::new())
    };
    // The instance has the types of its arguments without the state sets of the reference.
    let (tapes, states, emits, params, args) = match &m.template {
        Some(t) if !sets.in_args().is_empty() => {
            (t.tapes.clone(), &t.states, &t.emits, &t.params[..], sets.restrict_args(&t.args))
        }
        _ => own(),
    };
    for (tape, ty) in m.tapes.iter().zip(&tapes) {
        if let Some(v) = s.tapes.get(&tape.name) {
            check_runtime_state_set(v, &member_type(ty, params, &args), program)
                .map_err(|e| format!("tape `{}`: {e}", tape.name))?;
        }
    }
    check_variant(&s.state, states, params, &args, program).map_err(|e| format!("state: {e}"))?;
    match (emits, &s.event) {
        (Some(ty), Val::Some(event)) => {
            check_runtime_state_set(event, &member_type(ty, params, &args), program)
                .map_err(|e| format!("event: {e}"))
        }
        _ => Ok(()),
    }
}

fn instance_of<'p>(val: &Val, program: &'p CoreProgram) -> Option<&'p MachineInst> {
    match val {
        Val::Struct(s) => program.origins.machine_inst(&s.name),
        _ => None,
    }
}

/// Checks the tapes and the state of a value of the generic machine instance `inst` with arguments
/// `args`.
fn check_instance(
    val: &Val,
    inst: &MachineInst,
    args: &[TypeExpr],
    program: &CoreProgram,
) -> Result<(), String> {
    check_fields(val, &inst.tapes, &inst.params, args, program)?;
    let Val::Struct(s) = val else { return Ok(()) };
    let Some(state) = s.fields.get("__state") else { return Ok(()) };
    check_variant(state, &inst.states, &inst.params, args, program)
}

fn check_fields(
    val: &Val,
    decls: &[FieldDecl],
    params: &[String],
    args: &[TypeExpr],
    program: &CoreProgram,
) -> Result<(), String> {
    let fields = match val {
        Val::Struct(s) => &s.fields,
        Val::CtorStruct(c) => &c.fields,
        _ => return Ok(()),
    };
    decls.iter().try_for_each(|decl| {
        let Some(v) = fields.get(&decl.name) else {
            return Ok(());
        };
        check_runtime_state_set(v, &member_type(&decl.ty, params, args), program)
            .map_err(|e| format!("`{}`: {e}", decl.name))
    })
}

fn check_members(
    val: &Val,
    name: &str,
    args: &[TypeExpr],
    program: &CoreProgram,
) -> Result<(), String> {
    if let Val::Struct(s) = val {
        // A source type of a tape names the generic machine, and its value the instance.
        if !args.is_empty()
            && let Some(inst) = program.origins.machine_inst(&s.name)
        {
            check_instance(val, inst, args, program)?;
        }
        let Some(decl) = program.structs.iter().find(|d| d.name == s.name) else {
            return Ok(());
        };
        let params = decl.generic_param_names();
        return check_fields(val, &decl.fields, &params, args, program);
    }
    let Some(decl) = program.enums.iter().find(|d| d.name == name) else {
        return Ok(());
    };
    check_variant(val, &decl.variants, &decl.generic_param_names(), args, program)
}

/// Checks the payload of `val`, which is one of `variants`.
fn check_variant(
    val: &Val,
    variants: &[VariantDecl],
    params: &[String],
    args: &[TypeExpr],
    program: &CoreProgram,
) -> Result<(), String> {
    let Some((_, variant)) = val.variant_path() else {
        return Ok(());
    };
    let kind = variants.iter().find(|v| v.name == variant).map(|v| &v.kind);
    match (kind, val) {
        (Some(VariantKind::Tuple(types)), Val::Ctor(c)) => {
            types.iter().zip(&c.args).try_for_each(|(t, v)| {
                check_runtime_state_set(v, &member_type(t, params, args), program)
            })
        }
        (Some(VariantKind::Struct(fields)), _) => {
            check_fields(val, fields, params, args, program)
        }
        _ => Ok(()),
    }
}

/// The `struct`, `enum` and machine declarations of a program whose members have a machine state set
/// at some depth.
#[derive(Default)]
pub(super) struct RestrictedDecls<'p>(BTreeSet<&'p str>);

impl<'p> RestrictedDecls<'p> {
    pub(super) fn of(program: &'p CoreProgram) -> Self {
        let mut found = Self::default();
        loop {
            let before = found.0.len();
            for s in &program.structs {
                if s.fields.iter().any(|f| found.restricts(&f.ty)) {
                    found.0.insert(&s.name);
                }
            }
            for e in &program.enums {
                if found.restricts_payload(&e.variants) {
                    found.0.insert(&e.name);
                }
            }
            for m in &program.machines {
                let restricted = m.tapes.iter().any(|t| found.restricts(&t.ty))
                    || found.restricts_payload(&m.states)
                    || m.emits.iter().any(|t| found.restricts(t));
                if restricted {
                    found.0.insert(&m.name);
                    found.0.extend(m.template.iter().map(|t| t.name.as_str()));
                }
            }
            if found.0.len() == before {
                return found;
            }
        }
    }

    fn restricts_payload(&self, variants: &[VariantDecl]) -> bool {
        variants.iter().any(|v| match &v.kind {
            VariantKind::Unit => false,
            VariantKind::Tuple(types) => types.iter().any(|t| self.restricts(t)),
            VariantKind::Struct(fields) => fields.iter().any(|f| self.restricts(&f.ty)),
        })
    }

    /// `true` when a value of `ty` can have a machine value with a state set.
    fn restricts(&self, ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::MachineStates(..) => true,
            TypeExpr::Named(name, args) => {
                self.0.contains(name.as_str()) || args.iter().any(|t| self.restricts(t))
            }
            TypeExpr::Option(t) | TypeExpr::List(t) | TypeExpr::Set(t) | TypeExpr::Trace(t) => self.restricts(t),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.restricts(a) || self.restricts(b)
            }
            _ => false,
        }
    }
}

impl World<'_> {
    /// Binds the parameter `p` of `owner` to `v` in `env`, after a check of its state sets.
    pub(super) fn bind_param(
        &self,
        owner: &str,
        p: &Param,
        v: Val,
        node: Option<u64>,
        env: &mut Env,
    ) -> Result<(), SoundnessFault> {
        let v = self.coerce_and_check(&p.ty, v, || format!("parameter `{}` of `{owner}`", p.name))?;
        env.insert_with_node(p.id, v, node);
        Ok(())
    }

    /// Coerces the value of `place` to its declared type `ty` and checks its machine state sets.
    ///
    /// Every value that enters a place with a declared type must pass through this function.
    pub(super) fn coerce_and_check(
        &self,
        ty: &TypeExpr,
        v: Val,
        place: impl FnOnce() -> String,
    ) -> Result<Val, SoundnessFault> {
        let v = coerce_type(ty, v);
        self.check_state_set(&v, ty, place)?;
        Ok(v)
    }

    /// [`Self::coerce_and_check`] for the value of a `let` with the annotation `ty`.
    pub(super) fn coerce_let(&self, ty: Option<&TypeExpr>, v: Val) -> Result<Val, SoundnessFault> {
        match ty {
            Some(ty) => self.coerce_and_check(ty, v, || "annotated `let`".to_owned()),
            None => Ok(v),
        }
    }

    /// Checks the payload of `v`, a new value of the enum `name`, against its declared types.
    pub(super) fn check_payload(&self, v: &Val, name: &str) -> Result<(), SoundnessFault> {
        if !self.restricted_decls.0.contains(name) {
            return Ok(());
        }
        check_members(v, name, &[], self.program)
            .map_err(|e| SoundnessFault(format!("payload of `{name}`: {e}")))
    }

    /// Applies [`check_runtime_state_set`] to the value of `place`.
    ///
    /// Types without a state set at any depth are not traversed.
    pub(super) fn check_state_set(
        &self,
        val: &Val,
        ty: &TypeExpr,
        place: impl FnOnce() -> String,
    ) -> Result<(), SoundnessFault> {
        if !self.restricted_decls.restricts(ty) {
            return Ok(());
        }
        check_runtime_state_set(val, ty, self.program)
            .map_err(|e| SoundnessFault(format!("{}: {e}", place())))
    }
}

#[cfg(test)]
pub(super) mod tests {
    use std::collections::BTreeMap;

    use super::super::{
        EvalOutcome, NormativeLimits, PreparedProgram, TraceEnd, eval_program,
        eval_program_all_tests,
    };
    use super::*;
    use crate::lang::core_ir::{CoreMachine, CoreProgramData, CoreTy, Expr, LawBody, StructOrigin};

    pub(in crate::lang::core_eval) const CONN: &str = "machine Conn { tapes { n: U8 } states { Closed, Open }
        rule open(): Closed -> Open { n: x => x }
        rule close(): Open -> Closed { n: x => x } }
";

    fn elaborate(src: &str) -> CoreProgram {
        let src = format!("{CONN}{src}");
        crate::lang::elaborate_spec(&src).unwrap_or_else(|e| panic!("{e}: {src}"))
    }

    fn corrupt(core: &CoreProgram, edit: impl FnOnce(&mut CoreProgramData)) -> CoreProgram {
        core.try_reseal(edit).expect("a state set is not checked again when a program is sealed")
    }

    /// `core` with a first constant that is a `Conn` outside its state set.
    pub(in crate::lang::core_eval) fn with_faulty_constant(core: &CoreProgram) -> CoreProgram {
        corrupt(core, |d| {
            let closed = Expr::CtorStruct {
                enum_name: "Conn__State".to_owned(),
                owner: crate::lang::core_ir::CtorOwner::Enum,
                variant: "Closed".to_owned(),
                fields: Vec::new(),
                result_ty: CoreTy::Unit,
            };
            let int = CoreTy::Int(crate::lang::core_ir::IntWidth::U8);
            d.consts[0].value = Expr::StructLit {
                name: "Conn__Inst".to_owned(),
                base: None,
                fields: vec![
                    ("n".to_owned(), Expr::Int(1, int)),
                    ("__state".to_owned(), closed),
                ],
                result_ty: CoreTy::Unit,
            };
            d.consts[0].ty = TypeExpr::Named("Conn".to_owned(), Vec::new());
            restrict(&mut d.consts[0].ty, "Open");
        })
    }

    fn restrict(ty: &mut TypeExpr, state: &str) {
        let states = std::iter::once(state.to_owned()).collect();
        let machine = Box::new(ty.unrestricted().clone());
        *ty = TypeExpr::MachineStates(machine, states);
    }

    fn fault_of(outcome: &EvalOutcome) -> Option<&str> {
        match outcome {
            EvalOutcome::SoundnessFault { reason } => Some(reason),
            EvalOutcome::Finished(_)
            | EvalOutcome::Refused(_)
            | EvalOutcome::Incomplete { .. } => None,
        }
    }

    #[track_caller]
    fn assert_fault(core: &CoreProgram, place: &str) {
        let outcome = eval_program(core);
        let fault = fault_of(&outcome).unwrap_or_else(|| panic!("no fault: {outcome:?}"));
        assert!(fault.starts_with(place), "{fault}");
    }

    fn conn(state: &str) -> Val {
        Val::structure(
            "Conn__Inst",
            BTreeMap::from([
                ("n".to_owned(), Val::Int(crate::lang::core_ir::IntWidth::U8, 1)),
                ("__state".to_owned(), Val::ctor("Conn__State", state, Vec::new())),
            ]),
        )
    }

    #[test]
    fn an_argument_outside_its_state_set_is_a_soundness_fault() {
        let core = elaborate(
            "fn port(c: Conn) -> U8 { c.n }
             fn shut(c: Conn::Open) -> U8 { 7 }
             test t { port(Conn::init({ n: 1 })) }",
        );
        assert!(matches!(eval_program(&core), EvalOutcome::Finished(_)));
        // The call passes `Conn::Closed` to a `fn` whose parameter has the type `Conn::Open`.
        let bad = corrupt(&core, |d| {
            let Expr::Call { callee, target, .. } = &mut d.tests[0].body else {
                panic!("{:?}", d.tests[0].body)
            };
            "shut".clone_into(callee);
            *target = crate::lang::core_ir::CalleeTarget::Fn("shut".to_owned());
        });
        assert_fault(&bad, "parameter `c` of `shut`: machine value is in state `Closed`");
    }

    #[test]
    fn a_result_outside_its_state_set_is_a_soundness_fault() {
        let core = elaborate("fn id(c: Conn) -> Conn { c } test t { id(Conn::init({ n: 1 })).n }");
        let bad = corrupt(&core, |d| {
            let f = d.fns.iter_mut().find(|f| f.name == "id").expect("id");
            restrict(&mut f.ret_ty, "Open");
        });
        assert_fault(&bad, "result of `id`");
    }

    #[test]
    fn a_tape_outside_its_state_set_is_a_soundness_fault() {
        let core = elaborate(
            "machine Host { tapes { c: Conn } rule go() { c: x => if x is Conn::Closed { x.open() } else { x } } }
             test t { Host::init({ c: Conn::init({ n: 1 }) }).go().last.tapes.c.n }",
        );
        // The initial value is `Closed`, and the value after `go` is `Open`.
        for state in ["Open", "Closed"] {
            let bad = corrupt(&core, |d| {
                let m = d.machines.iter_mut().find(|m| m.name == "Host").expect("Host");
                restrict(&mut m.tapes[0].ty, state);
            });
            assert_fault(&bad, "tape `c` of `Host`");
        }
    }

    #[test]
    fn the_check_reaches_nested_values_and_machine_arguments() {
        let core = elaborate(
            "machine Sw<T> { tapes { v: T } }
             struct Held { c: Conn::Open }
             fn f(h: List<(U8, Option<Held>)>) -> U8 { 0 }
             fn g(s: Sw<Conn::Open>) -> U8 { 0 }
             fn opened(c: Conn::Closed) -> Conn::Open { c.open() }
             test t { g(Sw::<Conn::Open>::init({ v: opened(Conn::init({ n: 1 })) })) }",
        );
        assert!(matches!(eval_program(&core), EvalOutcome::Finished(_)));
        let core = core.executable().expect("closed");
        let prepared = PreparedProgram::new(core);
        let param = |f: &str| {
            let f = core.fns.iter().find(|d| d.name == f).expect("declared");
            f.params[0].ty.clone()
        };
        let sw = (core.origins.structs.iter())
            .find(|(_, o)| matches!(o, StructOrigin::MachineInst(i) if i.source == "Sw"))
            .expect("representation of `Sw`");
        let one = Val::Int(crate::lang::core_ir::IntWidth::U8, 1);
        let field = |name: &str, field: &str, v| {
            Val::structure(name, BTreeMap::from([(field.to_owned(), v)]))
        };
        for (state, ok) in [("Open", true), ("Closed", false)] {
            let held = Val::Some(Box::new(field("Held", "c", conn(state))));
            let list = Val::List(vec![Val::Tuple(Box::new(one.clone()), Box::new(held))].into());
            let cases = [("f", list), ("g", field(sw.0, "v", conn(state)))];
            for (name, val) in cases {
                let checked = check_runtime_state_set(&val, &param(name), core);
                assert_eq!(checked.is_ok(), ok, "{name}: {checked:?}");
                let outcome = prepared.eval_fn(name, vec![val], NormativeLimits::DEFAULT);
                assert_eq!(fault_of(&outcome).is_none(), ok, "{name}: {outcome:?}");
            }
        }
    }

    #[test]
    fn the_check_reaches_the_state_payload_of_a_machine_argument() {
        let core = elaborate(
            "machine Slot<T> { tapes { k: U8 } states { Empty, Has(T) }
                 rule fill(d: T): Empty -> Has(d) { k: x => x } }
             fn f(s: Slot<Conn::Open>) -> U8 { 1 }
             fn g(s: Slot<Conn>) -> U8 { 1 }",
        );
        let (repr, inst) = (core.origins.structs.iter())
            .find_map(|(name, o)| match o {
                StructOrigin::MachineInst(i) if i.source == "Slot" => Some((name, i)),
                _ => None,
            })
            .expect("representation of `Slot`");
        assert_eq!(inst.states.len(), 2);
        let states = format!("{}__State", inst.machine);
        for (state, ok) in [("Open", true), ("Closed", false)] {
            let has = Val::ctor(&states, "Has", vec![conn(state)]);
            let fields = BTreeMap::from([("__state".to_owned(), has)]);
            let slot = Val::structure(repr, fields);
            let param = |f: &str| {
                &core.fns.iter().find(|d| d.name == f).expect("function").params[0].ty
            };
            let checked = check_runtime_state_set(&slot, param("f"), &core);
            assert_eq!(checked.is_ok(), ok, "{checked:?}");
            check_runtime_state_set(&slot, param("g"), &core).expect("unrestricted");
        }
    }

    #[test]
    fn a_tape_named_timeout_keeps_its_fault() {
        let core = elaborate(
            "machine Host { tapes { timeout: Conn } rule go() { timeout: x => x } }
             test t { Host::init({ timeout: Conn::init({ n: 1 }) }).last.tapes.timeout.n }",
        );
        let bad = corrupt(&core, |d| {
            let m = d.machines.iter_mut().find(|m| m.name == "Host").expect("Host");
            restrict(&mut m.tapes[0].ty, "Open");
        });
        assert_fault(&bad, "tape `timeout` of `Host`");
        let end = TraceEnd::from(eval_program(&bad));
        assert!(matches!(&end, TraceEnd::SoundnessFault(r) if r.contains("timeout")), "{end:?}");
    }

    #[test]
    fn the_check_reaches_the_steps_of_a_trace() {
        type Edit = fn(&mut CoreMachine);
        let core = elaborate(
            "machine Keep emits Conn { tapes { c: Conn } states { Idle, Busy(Conn) }
                 rule tell(d: Conn): Idle -> Busy(d) { c: x => x } where { emit d; } }
             fn f(t: Trace<Keep>) -> U8 { 1 }
             test t { f(Keep::init({ c: Conn::init({ n: 1 }) }).tell(Conn::init({ n: 2 }))) }",
        );
        assert!(matches!(eval_program(&core), EvalOutcome::Finished(_)));
        let edits: [(&str, Edit); 3] = [
            ("tape `c`: ", |m| restrict(&mut m.tapes[0].ty, "Open")),
            ("state: ", |m| {
                let VariantKind::Tuple(types) = &mut m.states[1].kind else {
                    panic!("{:?}", m.states[1])
                };
                restrict(&mut types[0], "Open");
            }),
            ("event: ", |m| restrict(m.emits.as_mut().expect("event type"), "Open")),
        ];
        for (place, edit) in edits {
            let bad = corrupt(&core, |d| {
                edit(d.machines.iter_mut().find(|m| m.name == "Keep").expect("Keep"));
            });
            let ty = &bad.fns.iter().find(|f| f.name == "f").expect("f").params[0].ty;
            assert!(RestrictedDecls::of(&bad).restricts(ty));
            assert!(!RestrictedDecls::of(&core).restricts(ty));
            for (state, ok) in [("Open", true), ("Closed", false)] {
                let step = Val::step(crate::lang::val::StepVal {
                    machine: "Keep".to_owned(),
                    tapes: BTreeMap::from([("c".to_owned(), conn(state))]),
                    state: Val::ctor("Keep__State", "Busy", vec![conn(state)]),
                    event: Val::Some(Box::new(conn(state))),
                });
                let trace = Val::List(vec![step].into());
                let checked = check_runtime_state_set(&trace, ty, &bad);
                assert_eq!(checked.is_ok(), ok, "{place}: {checked:?}");
                if let Err(e) = checked {
                    assert!(e.starts_with(place), "{e}");
                }
                check_runtime_state_set(&trace, ty, &core).expect("unrestricted");
            }
        }
    }

    const HOST: &str = "machine Host emits Conn {
             tapes { k: U8 }
             states { Idle, Busy(Conn), Held { c: Conn } }
             rule go(c: Conn): Idle -> Busy(c) { k: x => x }
             rule hold(c: Conn): Idle -> Held { c: c } { k: x => x }
             rule tell(c: Conn): Idle -> Idle { k: x => x } where { emit c; }
             rule give(c: Conn) -> Conn: Idle -> Idle { k: x => x } where { c }
         }
         ";

    #[test]
    fn machine_payloads_events_and_rule_results_outside_their_state_sets_are_faults() {
        type Edit = fn(&mut CoreMachine);
        let cases: [(&str, &str, Edit); 4] = [
            ("go", "state `Busy` of `Host`", |m| {
                let VariantKind::Tuple(types) = &mut m.states[1].kind else {
                    panic!("{:?}", m.states[1])
                };
                restrict(&mut types[0], "Open");
            }),
            ("hold", "field `c` of state `Held` of `Host`", |m| {
                let VariantKind::Struct(fields) = &mut m.states[2].kind else {
                    panic!("{:?}", m.states[2])
                };
                restrict(&mut fields[0].ty, "Open");
            }),
            ("tell", "event of `Host::tell`", |m| {
                restrict(m.emits.as_mut().expect("event type"), "Open");
            }),
            ("give", "result of `Host::give`", |m| {
                let give = m.rules.iter_mut().find(|r| r.name == "give").expect("give");
                restrict(give.ret_ty.as_mut().expect("result type"), "Open");
            }),
        ];
        for (rule, place, edit) in cases {
            let core = elaborate(&format!(
                "{HOST}test t {{ Host::init({{ k: 1 }}).{rule}(Conn::init({{ n: 1 }})).last.tapes.k }}"
            ));
            let outcome = eval_program(&core);
            assert!(matches!(outcome, EvalOutcome::Finished(_)), "{rule}: {outcome:?}");
            let bad = corrupt(&core, |d| {
                edit(d.machines.iter_mut().find(|m| m.name == "Host").expect("Host"));
            });
            assert_fault(&bad, place);
        }
    }

    #[test]
    fn a_constant_outside_its_state_set_is_a_fault() {
        let core = elaborate("const C: U8 = 7; test t { C }");
        let bad = with_faulty_constant(&core);
        assert_fault(&bad, "constant `C`");
    }

    #[test]
    fn a_law_argument_outside_its_state_set_is_a_fault() {
        let core = elaborate(
            "law small: forall c: Conn. c.n <= 255;
             test t { small(Conn::init({ n: 1 })) }",
        );
        assert_eq!(eval_program(&core), EvalOutcome::Finished(Val::Bool(true)));
        let bad = corrupt(&core, |d| {
            let LawBody::ForallVal { params, .. } = &mut d.laws[0].body else {
                panic!("{:?}", d.laws[0].body)
            };
            restrict(&mut params[0].ty, "Open");
        });
        assert_fault(&bad, "parameter `c` of `small`");
    }

    #[test]
    fn members_lets_and_hook_results_outside_their_state_sets_are_faults() {
        let core = elaborate(
            "struct Held { c: Conn }
             enum Slot { Full(Conn), Named { c: Conn } }
             effect Net { fn dial() -> Conn; }
             test record { new Held { c: Conn::init({ n: 1 }) }.c.n }
             test tuple { Slot::Full(Conn::init({ n: 1 })) }
             test named { Slot::Named { c: Conn::init({ n: 1 }) } }
             test bound { let c: Conn = Conn::init({ n: 1 }); c.n }
             test hook with { Net::dial() => { let c: Conn = Conn::init({ n: 1 }); c } } { Net::dial() }",
        );
        let outcomes = eval_program_all_tests(&core);
        assert!(
            outcomes.iter().all(|(_, o)| matches!(o, EvalOutcome::Finished(_))),
            "{outcomes:?}"
        );
        let bad = corrupt(&core, |d| {
            let held = d.structs.iter_mut().find(|s| s.name == "Held").expect("Held");
            restrict(&mut held.fields[0].ty, "Open");
            let slot = d.enums.iter_mut().find(|e| e.name == "Slot").expect("Slot");
            for v in &mut slot.variants {
                match &mut v.kind {
                    VariantKind::Tuple(types) => restrict(&mut types[0], "Open"),
                    VariantKind::Struct(fields) => restrict(&mut fields[0].ty, "Open"),
                    VariantKind::Unit => {}
                }
            }
            restrict(&mut d.hooks[0].fns[0].ret_ty, "Open");
            let bound = d.tests.iter_mut().find(|t| t.name == "bound").expect("bound");
            let Expr::Let { ty: Some(ty), .. } = &mut bound.body else {
                panic!("{:?}", bound.body)
            };
            restrict(ty, "Open");
        });
        let places = [
            ("record", "field `c` of `Held`"),
            ("tuple", "payload of `Slot`"),
            ("named", "field `c` of `Slot::Named`"),
            ("bound", "annotated `let`"),
            ("hook", "result of `Net::dial`"),
        ];
        for ((name, outcome), place) in eval_program_all_tests(&bad).iter().zip(places) {
            assert_eq!(name, place.0);
            let fault = fault_of(outcome).unwrap_or_else(|| panic!("{name}: {outcome:?}"));
            assert!(fault.starts_with(place.1), "{name}: {fault}");
        }
    }
}
