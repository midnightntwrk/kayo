//! Runtime check that machine values are in the states that their declared types admit.
//!
//! The checker proves this for every sealed program.
//! A value outside its state set is therefore a defect of the checker, of a transformation of the
//! program or of the caller of the evaluator, and never a refusal of the program.

use std::collections::BTreeSet;

use super::stdlib::coerce_type;
use super::{Env, EvalFlow, EvalOutcome, StepFlow, Val, World};
use crate::lang::core_ir::{
    AdmittedStates, CoreProgram, FieldDecl, MachineInst, Param, TypeExpr, VariantKind,
};
use crate::lang::resolve::member_type;

/// Prefix of the reason of an evaluation that stopped at an internal soundness error.
///
/// The outcome is [`EvalOutcome::Incomplete`]: the evaluation has no semantic result.
pub const SOUNDNESS_FAULT_PREFIX: &str = "internal-soundness-fault:";

/// The description of the internal soundness error that `outcome` reports.
#[must_use]
pub fn soundness_fault(outcome: &EvalOutcome) -> Option<&str> {
    match outcome {
        EvalOutcome::Incomplete { reason } => reason.strip_prefix(SOUNDNESS_FAULT_PREFIX),
        EvalOutcome::Finished(_) | EvalOutcome::Refused(_) => None,
    }
}

/// An internal soundness error, which evaluation reports as [`EvalFlow::Incomplete`].
pub(super) struct SoundnessFault(String);

impl From<SoundnessFault> for EvalFlow {
    fn from(fault: SoundnessFault) -> Self {
        Self::Incomplete(fault.0)
    }
}

impl From<SoundnessFault> for StepFlow {
    fn from(fault: SoundnessFault) -> Self {
        Self::Incomplete(fault.0)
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
                check_tapes(val, inst, &states.restrict_args(&inst.args), program)?;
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

fn instance_of<'p>(val: &Val, program: &'p CoreProgram) -> Option<&'p MachineInst> {
    match val {
        Val::Struct(s) => program.origins.machine_inst(&s.name),
        _ => None,
    }
}

/// Checks the tapes of a value of the generic machine instance `inst` with arguments `args`.
fn check_tapes(
    val: &Val,
    inst: &MachineInst,
    args: &[TypeExpr],
    program: &CoreProgram,
) -> Result<(), String> {
    check_fields(val, &inst.tapes, &inst.params, args, program)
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
            check_tapes(val, inst, args, program)?;
        }
        let Some(decl) = program.structs.iter().find(|d| d.name == s.name) else {
            return Ok(());
        };
        let params = decl.generic_param_names();
        return check_fields(val, &decl.fields, &params, args, program);
    }
    let Some((_, variant)) = val.variant_path() else {
        return Ok(());
    };
    let Some(decl) = program.enums.iter().find(|d| d.name == name) else {
        return Ok(());
    };
    let kind = decl.variants.iter().find(|v| v.name == variant).map(|v| &v.kind);
    match (kind, val) {
        (Some(VariantKind::Tuple(types)), Val::Ctor(c)) => {
            let params = decl.generic_param_names();
            types.iter().zip(&c.args).try_for_each(|(t, v)| {
                check_runtime_state_set(v, &member_type(t, &params, args), program)
            })
        }
        (Some(VariantKind::Struct(fields)), _) => {
            check_fields(val, fields, &decl.generic_param_names(), args, program)
        }
        _ => Ok(()),
    }
}

/// The `struct` and `enum` declarations of a program whose members have a machine state set at
/// some depth.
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
                let restricted = e.variants.iter().any(|v| match &v.kind {
                    VariantKind::Unit => false,
                    VariantKind::Tuple(types) => types.iter().any(|t| found.restricts(t)),
                    VariantKind::Struct(fields) => fields.iter().any(|f| found.restricts(&f.ty)),
                });
                if restricted {
                    found.0.insert(&e.name);
                }
            }
            if found.0.len() == before {
                return found;
            }
        }
    }

    /// `true` when a value of `ty` can have a machine value with a state set.
    fn restricts(&self, ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::MachineStates(..) => true,
            TypeExpr::Named(name, args) => {
                self.0.contains(name.as_str()) || args.iter().any(|t| self.restricts(t))
            }
            TypeExpr::Option(t) | TypeExpr::List(t) | TypeExpr::Set(t) => self.restricts(t),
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
        let v = coerce_type(&p.ty, v);
        self.check_state_set(&v, &p.ty, || format!("parameter `{}` of `{owner}`", p.name))?;
        env.insert_with_node(p.id, v, node);
        Ok(())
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
            .map_err(|e| SoundnessFault(format!("{SOUNDNESS_FAULT_PREFIX}{}: {e}", place())))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::super::{NormativeLimits, PreparedProgram, eval_program};
    use super::*;
    use crate::lang::core_ir::{CoreProgramData, Expr, StructOrigin};

    const CONN: &str = "machine Conn { tapes { n: U8 } states { Closed, Open }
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

    fn restrict(ty: &mut TypeExpr, state: &str) {
        let states = std::iter::once(state.to_owned()).collect();
        let machine = Box::new(ty.unrestricted().clone());
        *ty = TypeExpr::MachineStates(machine, states);
    }

    #[track_caller]
    fn assert_fault(core: &CoreProgram, place: &str) {
        let outcome = eval_program(core);
        let fault = soundness_fault(&outcome).unwrap_or_else(|| panic!("no fault: {outcome:?}"));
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
        let outcome = eval_program(&bad);
        assert!(
            !matches!(outcome, EvalOutcome::Finished(_) | EvalOutcome::Refused(_)),
            "{outcome:?}"
        );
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
                assert_eq!(soundness_fault(&outcome).is_none(), ok, "{name}: {outcome:?}");
            }
        }
    }
}
