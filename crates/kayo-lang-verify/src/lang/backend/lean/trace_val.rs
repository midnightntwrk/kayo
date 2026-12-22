#![forbid(unsafe_code)]
//! Lean Trace Translation Validation: validates concrete `CoreEval` machine traces
//! directly against the emitted Lean `<M>Step` / `<M>Run` transition relation using
//! Lean's kernel (`decide` / `rfl`), and verifies that mutated false laws are rejected.

use super::{
    LeanBackend,
    expr::lean_str_lit,
    lean_ident, lean_type,
    project::backend_error,
};
use crate::lang::LangError;
use crate::lang::core_eval::{EvalOutcome, Val, eval_program};
use crate::lang::core_ir::{CoreMachine, CoreProgram, IntWidth, TypeExpr};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

/// Outcome of validating a concrete `CoreEval` machine trace inside Lean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceValidationReport {
    /// Machine whose trace was validated.
    pub machine: String,
    /// Number of transitions checked by Lean's kernel.
    pub transitions_checked: usize,
    /// True when the emitted Lean validation module compiled cleanly under `lake build`.
    pub kernel_accepted: bool,
}

fn encode_val_lean(val: &Val, ty: &TypeExpr) -> Option<String> {
    match (val, ty) {
        (Val::Unit, TypeExpr::Unit) => Some("()".to_owned()),
        (Val::Bool(b), TypeExpr::Bool) => Some(if *b { "true" } else { "false" }.to_owned()),
        (Val::Z(n), TypeExpr::Int) => Some(format!("({n} : Int)")),
        (Val::Int(IntWidth::I64, n), TypeExpr::I64) => Some(format!("(Int64.ofInt ({n}))")),
        (Val::Int(_, n), TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64) => {
            Some(format!("({n} : {})", lean_type(ty)))
        }
        (Val::U256(n), TypeExpr::U256) => Some(format!("(KayoU256.ofNat {n})")),
        (Val::Str(s), TypeExpr::Str) => Some(lean_str_lit(s)),
        (Val::None, TypeExpr::Option(_)) => Some("Option.none".to_owned()),
        (Val::Some(inner), TypeExpr::Option(inner_ty)) => {
            Some(format!("(Option.some {})", encode_val_lean(inner, inner_ty)?))
        }
        (Val::Ctor(enum_name, variant, args), TypeExpr::Named(en, _)) if enum_name == en => {
            if args.is_empty() {
                Some(format!("{enum_name}.{variant}"))
            } else {
                None
            }
        }
        (Val::Tuple(a, b), TypeExpr::Tuple(ta, tb, _)) => {
            let la = encode_val_lean(a, ta)?;
            let lb = encode_val_lean(b, tb)?;
            Some(format!("({la}, {lb})"))
        }
        (Val::List(xs), TypeExpr::List(elem_ty)) => {
            let mut parts = Vec::with_capacity(xs.len());
            for x in xs {
                parts.push(encode_val_lean(x, elem_ty)?);
            }
            Some(format!("[{}]", parts.join(", ")))
        }
        _ => None,
    }
}

fn encode_state_lean(m: &CoreMachine, state: &Val) -> Option<String> {
    if m.states.is_empty() {
        return Some("()".to_owned());
    }
    match state {
        Val::Ctor(owner, variant, args) if args.is_empty() => {
            Some(format!("{owner}State.{variant}"))
        }
        _ => None,
    }
}

fn encode_step_rec(m: &CoreMachine, step: &Val) -> Option<(String, String, String)> {
    let Val::Step {
        tapes,
        state,
        event,
        ..
    } = step
    else {
        return None;
    };
    let mut tape_fields = Vec::with_capacity(m.tapes.len());
    for t in &m.tapes {
        let v = tapes.get(&t.name)?;
        let enc = encode_val_lean(v, &t.ty)?;
        tape_fields.push(format!("{} := {enc}", lean_ident(&t.name)));
    }
    let st_enc = encode_state_lean(m, state)?;
    let ev_ty = m.emits.clone().unwrap_or(TypeExpr::Unit);
    let ev_enc = match event.as_ref() {
        Val::None => "Option.none".to_owned(),
        Val::Some(ev) => format!("(Option.some {})", encode_val_lean(ev, &ev_ty)?),
        _ => return None,
    };
    let cfg = format!(
        "{{ tapes := {{ {} }}, state := {st_enc} }}",
        tape_fields.join(", ")
    );
    let rec = format!(
        "{{ tapes := {{ {} }}, state := {st_enc}, event := {ev_enc} }}",
        tape_fields.join(", ")
    );
    Some((cfg, ev_enc, rec))
}

/// Emit a Lean module validating a concrete `CoreEval` autonomous trace against `<M>Step` and
/// `<M>Run` using kernel reduction (`rfl`).
///
/// # Errors
/// Returns an error if `CoreEval` did not produce a supported concrete trace, or if the
/// machine's value domain cannot be encoded cleanly.
pub fn emit_trace_validation_module(core: &CoreProgram) -> Result<(String, String, usize), LangError> {
    let EvalOutcome::Finished(Val::List(steps)) = eval_program(core) else {
        return Err(backend_error(
            &"trace translation validation requires a test returning a concrete machine trace",
        ));
    };
    let Some(Val::Step { machine, .. }) = steps.first() else {
        return Err(backend_error(&"empty or non-trace list"));
    };
    let machine = machine.clone();
    let m = core
        .machines
        .iter()
        .find(|m| m.name == machine)
        .ok_or_else(|| backend_error(&format!("unknown machine {machine}")))?;

    let mut encoded = Vec::with_capacity(steps.len());
    for s in &steps {
        encoded.push(encode_step_rec(m, s).ok_or_else(|| {
            backend_error(&"trace contains values not yet encodable in trace validation")
        })?);
    }

    let mn = &m.name;
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), lean_type);
    let mut lean = String::from(
        "import KayoPrelude\nimport Spec\nopen KayoSpec\nset_option autoImplicit false\nnamespace TraceValidation\n\n",
    );
    for (i, (cfg, ev, rec)) in encoded.iter().enumerate() {
        let _ = writeln!(lean, "abbrev cfg_{i} : {mn}Cfg := {cfg}");
        let _ = writeln!(lean, "abbrev ev_{i} : Option {ev_ty} := {ev}");
        let _ = writeln!(lean, "abbrev rec_{i} : {mn}StepRec := {rec}");
    }
    let recs: Vec<String> = (0..encoded.len()).map(|i| format!("rec_{i}")).collect();
    let _ = writeln!(
        lean,
        "\ndef coreEvalTrace : List {mn}StepRec := [{}]\n",
        recs.join(", ")
    );

    let transitions = encoded.len().saturating_sub(1);
    for i in 0..transitions {
        let next = i + 1;
        let _ = writeln!(
            lean,
            "theorem step_{i}_valid : {mn}Step __KayoHooks.empty cfg_{i} .auto (.ok cfg_{next} ev_{next}) :=\n  {mn}_step_sound rfl\n"
        );
    }

    let _ = writeln!(
        lean,
        "theorem trace_is_valid_run : {mn}Run __KayoHooks.empty coreEvalTrace := by"
    );
    let _ = writeln!(
        lean,
        "  have r0 : {mn}Run __KayoHooks.empty [rec_0] := KayoRun.single ⟨rfl, rfl⟩"
    );
    for i in 0..transitions {
        let next = i + 1;
        let _ = writeln!(
            lean,
            "  have r{next} := KayoRun.snoc r{i} (prev := rec_{i}) (next := rec_{next}) (lbl := .auto) rfl step_{i}_valid"
        );
    }
    let _ = writeln!(lean, "  exact r{transitions}\n\nend TraceValidation");

    Ok((machine, lean, transitions))
}

/// Execute `CoreEval` on `core`, emit a Lean trace translation-validation module, and verify it
/// with Lean's kernel via `lake build`.
///
/// # Errors
/// Returns an error if trace encoding fails or Lean rejects the trace proof.
pub fn validate_core_eval_trace_in_lean(
    core: &CoreProgram,
    prelude_dir: &Path,
) -> Result<TraceValidationReport, LangError> {
    let (machine, module_src, transitions) = emit_trace_validation_module(core)?;
    let dir = tempfile::tempdir().map_err(|e| backend_error(&e))?;
    let mut pkg = LeanBackend::emit_modular(core, prelude_dir)?;
    for file in &mut pkg.files {
        if file.path == "lakefile.lean" {
            let _ = writeln!(file.contents, "\n@[default_target] lean_lib TraceValidation");
        }
    }
    pkg.files.push(crate::lang::backend::EmittedFile {
        path: "TraceValidation.lean".to_owned(),
        contents: module_src,
    });
    LeanBackend::write_project(pkg, dir.path())?;
    let out = kayo_process::run(
        &super::audit::lake_command()
            .current_dir(dir.path())
            .args(["build", "TraceValidation"])
            .timeout(std::time::Duration::from_secs(180)),
    )
    .map_err(|e| backend_error(&e))?;
    if !out.status.success() {
        return Err(backend_error(&format!(
            "Lean rejected CoreEval trace translation validation:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    Ok(TraceValidationReport {
        machine,
        transitions_checked: transitions,
        kernel_accepted: true,
    })
}

/// Assert that a false-law mutant cannot be closed trivially in Lean (e.g. via `rfl` / `decide`
/// or `intro ...; rfl` on a vacuous pre-step event or missing input rule).
///
/// # Errors
/// Returns an error if Lean unexpectedly ACCEPTS the false proof attempt!
pub fn assert_false_law_unprovable_in_lean(
    core: &CoreProgram,
    law_name: &str,
    tactic_attempt: &str,
    prelude_dir: &Path,
) -> Result<(), LangError> {
    let dir = tempfile::tempdir().map_err(|e| backend_error(&e))?;
    let mut pkg = LeanBackend::emit_modular(core, prelude_dir)?;
    for file in &mut pkg.files {
        if file.path == "lakefile.lean" {
            let _ = writeln!(file.contents, "\nlean_lib FalseLawCheck");
        }
    }
    let lname = lean_ident(law_name);
    let check_src = format!(
        "import KayoPrelude\nimport Spec\nopen KayoSpec\nset_option autoImplicit false\ntheorem should_fail : law_{lname} := by\n  {tactic_attempt}\n"
    );
    LeanBackend::write_project(pkg, dir.path())?;
    fs::write(dir.path().join("FalseLawCheck.lean"), check_src).map_err(|e| backend_error(&e))?;
    let out = kayo_process::run(
        &super::audit::lake_command()
            .current_dir(dir.path())
            .args(["build", "FalseLawCheck"])
            .timeout(std::time::Duration::from_secs(180)),
    )
    .map_err(|e| backend_error(&e))?;
    if out.status.success() {
        return Err(backend_error(&format!(
            "false law `{law_name}` was unexpectedly proved in Lean by `{tactic_attempt}`!"
        )));
    }
    Ok(())
}
