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
use crate::lang::val::{CtorStructVal, CtorVal, StepVal, StructVal};
use crate::lang::core_ir::{
    CoreMachine, CoreProgram, FieldDecl, IntWidth, TypeExpr, VariantDecl, VariantKind,
};
use std::collections::BTreeMap;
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

fn int_width_type(width: IntWidth) -> TypeExpr {
    match width {
        IntWidth::U8 => TypeExpr::U8,
        IntWidth::U16 => TypeExpr::U16,
        IntWidth::U32 => TypeExpr::U32,
        IntWidth::U64 => TypeExpr::U64,
        IntWidth::I64 => TypeExpr::I64,
        IntWidth::U256 => TypeExpr::U256,
        IntWidth::Int => TypeExpr::Int,
    }
}

fn encode_all<'a>(
    core: &CoreProgram,
    vals: impl IntoIterator<Item = &'a Val>,
    ty: &TypeExpr,
) -> Option<Vec<String>> {
    vals.into_iter()
        .map(|v| encode_val_lean(core, v, ty))
        .collect()
}

fn instantiate(ty: &TypeExpr, params: &[String], args: &[TypeExpr]) -> Option<TypeExpr> {
    let mut ty = ty.clone();
    crate::lang::resolve::substitute(&mut ty, params, args).ok()?;
    Some(ty)
}

enum Payload<'a> {
    Args(&'a [Val]),
    Fields(&'a BTreeMap<String, Val>),
}

fn encode_fields(
    core: &CoreProgram,
    decls: &[FieldDecl],
    fields: &BTreeMap<String, Val>,
    params: &[String],
    args: &[TypeExpr],
) -> Option<Vec<String>> {
    if decls.len() != fields.len() {
        return None;
    }
    decls
        .iter()
        .map(|f| {
            let ty = instantiate(&f.ty, params, args)?;
            encode_val_lean(core, fields.get(&f.name)?, &ty)
        })
        .collect()
}

fn encode_variant(
    core: &CoreProgram,
    owner: &str,
    variant: &VariantDecl,
    payload: &Payload<'_>,
    params: &[String],
    args: &[TypeExpr],
) -> Option<String> {
    let head = format!("{owner}.{}", variant.name);
    let parts = match (&variant.kind, payload) {
        (VariantKind::Unit, Payload::Args([])) => return Some(head),
        (VariantKind::Tuple(tys), Payload::Args(vals)) if tys.len() == vals.len() => tys
            .iter()
            .zip(*vals)
            .map(|(ty, v)| encode_val_lean(core, v, &instantiate(ty, params, args)?))
            .collect::<Option<Vec<_>>>()?,
        (VariantKind::Struct(decls), Payload::Fields(fields)) => {
            encode_fields(core, decls, fields, params, args)?
        }
        _ => return None,
    };
    if parts.is_empty() {
        Some(head)
    } else {
        Some(format!("({head} {})", parts.join(" ")))
    }
}

fn encode_enum(
    core: &CoreProgram,
    enum_name: &str,
    variant: &str,
    payload: &Payload<'_>,
    args: &[TypeExpr],
) -> Option<String> {
    let decl = core.enums.iter().find(|e| e.name == enum_name)?;
    let variant = decl.variants.iter().find(|v| v.name == variant)?;
    encode_variant(core, enum_name, variant, payload, &decl.generic_param_names(), args)
}

fn encode_val_lean(core: &CoreProgram, val: &Val, ty: &TypeExpr) -> Option<String> {
    if let TypeExpr::MachineStates(inner, _) = ty {
        return encode_val_lean(core, val, inner);
    }
    match (val, ty) {
        (Val::Unit, TypeExpr::Unit) => Some("()".to_owned()),
        (Val::Bool(b), TypeExpr::Bool) => Some(if *b { "true" } else { "false" }.to_owned()),
        (Val::Z(n), TypeExpr::Int) => Some(format!("({n} : Int)")),
        (Val::Int(width, n), _) if int_width_type(*width) == *ty => Some(match width {
            IntWidth::I64 => format!("(Int64.ofInt ({n}))"),
            IntWidth::U256 => format!("(KayoU256.ofNat {})", u128::try_from(*n).ok()?),
            _ => format!("({n} : {})", lean_type(core, ty)),
        }),
        (Val::U256(n), TypeExpr::U256) => Some(format!("(KayoU256.ofNat {n})")),
        (Val::F32(x), TypeExpr::F32) => Some(format!("(KayoF32.fromBits 0x{:08x})", x.to_bits())),
        (Val::F64(x), TypeExpr::F64) => Some(format!("(KayoF64.fromBits 0x{:016x})", x.to_bits())),
        (Val::Bytes(bytes), TypeExpr::Bytes) => {
            let parts: Vec<String> = bytes.iter().map(u8::to_string).collect();
            Some(format!("(KayoBytes.fromList [{}])", parts.join(", ")))
        }
        (Val::Str(s), TypeExpr::Str) => Some(lean_str_lit(s)),
        (Val::None, TypeExpr::Option(_)) => Some("Option.none".to_owned()),
        (Val::Some(inner), TypeExpr::Option(inner_ty)) => Some(format!(
            "(Option.some {})",
            encode_val_lean(core, inner, inner_ty)?
        )),
        (Val::Ok(inner), TypeExpr::Result(ok_ty, _)) => Some(format!(
            "(Except.ok {} : {})",
            encode_val_lean(core, inner, ok_ty)?,
            lean_type(core, ty)
        )),
        (Val::Err(inner), TypeExpr::Result(_, err_ty)) => Some(format!(
            "(Except.error {} : {})",
            encode_val_lean(core, inner, err_ty)?,
            lean_type(core, ty)
        )),
        (Val::Tuple(a, b), TypeExpr::Tuple(ta, tb, _)) => {
            let la = encode_val_lean(core, a, ta)?;
            let lb = encode_val_lean(core, b, tb)?;
            Some(format!("({la}, {lb})"))
        }
        (Val::List(xs), TypeExpr::List(elem_ty)) => {
            Some(format!("[{}]", encode_all(core, xs.iter(), elem_ty)?.join(", ")))
        }
        (Val::List(xs), TypeExpr::Trace(machine)) => {
            let step_ty = match machine.unrestricted() {
                TypeExpr::Named(mn, _) => TypeExpr::Named(format!("{mn}__Step"), Vec::new()),
                other => other.clone(),
            };
            Some(format!("[{}]", encode_all(core, xs.iter(), &step_ty)?.join(", ")))
        }
        (Val::Map(entries), TypeExpr::Map(key_ty, val_ty)) => {
            let mut out = format!("(KayoMap.empty : {})", lean_type(core, ty));
            for (k, v) in entries.iter() {
                let lk = encode_val_lean(core, k, key_ty)?;
                let lv = encode_val_lean(core, v, val_ty)?;
                out = format!("(KayoMap.insert {out} {lk} {lv})");
            }
            Some(out)
        }
        (Val::Set(elems), TypeExpr::Set(elem_ty)) => {
            let mut out = format!("(KayoSet.empty : {})", lean_type(core, ty));
            for elem in elems.iter() {
                out = format!("(KayoSet.insert {out} {})", encode_val_lean(core, elem, elem_ty)?);
            }
            Some(out)
        }
        (Val::Struct(sv), TypeExpr::Named(n, args)) if &sv.name == n => {
            let StructVal { name, fields } = &**sv;
            let decl = core.structs.iter().find(|s| s.name == *name)?;
            let parts = encode_fields(core, &decl.fields, fields, &decl.generic_param_names(), args)?;
            let assigns: Vec<String> = decl
                .fields
                .iter()
                .zip(parts)
                .map(|(f, enc)| format!("{} := {enc}", lean_ident(&f.name)))
                .collect();
            Some(format!("({{ {} }} : {})", assigns.join(", "), lean_type(core, ty)))
        }
        (Val::Ctor(cv), TypeExpr::Named(n, args)) if &cv.enum_name == n => {
            let CtorVal { enum_name, variant, args: vals } = &**cv;
            encode_enum(core, enum_name, variant, &Payload::Args(vals), args)
        }
        (Val::CtorStruct(csv), TypeExpr::Named(n, args)) if &csv.enum_name == n => {
            let CtorStructVal { enum_name, variant, fields } = &**csv;
            encode_enum(core, enum_name, variant, &Payload::Fields(fields), args)
        }
        (Val::Step(step), TypeExpr::Named(n, _))
            if n.strip_suffix("__Step") == Some(step.machine.as_str()) =>
        {
            let machine = &step.machine;
            let m = core.machines.iter().find(|m| m.name == *machine)?;
            let (_, _, rec) = encode_step_rec(core, m, val)?;
            Some(format!("({rec} : {machine}StepRec)"))
        }
        _ => None,
    }
}

fn encode_state_lean(core: &CoreProgram, m: &CoreMachine, state: &Val) -> Option<String> {
    if m.states.is_empty() {
        return Some("()".to_owned());
    }
    let (owner, variant, payload) = match state {
        Val::Ctor(cv) => {
            let CtorVal { enum_name: owner, variant, args: vals } = &**cv;
            (owner, variant, Payload::Args(vals))
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: owner, variant, fields } = &**csv;
            (owner, variant, Payload::Fields(fields))
        }
        _ => return None,
    };
    let variant = m.states.iter().find(|s| s.name == *variant)?;
    encode_variant(core, &format!("{owner}State"), variant, &payload, &[], &[])
}

fn encode_step_rec(
    core: &CoreProgram,
    m: &CoreMachine,
    step: &Val,
) -> Option<(String, String, String)> {
    let Val::Step(step) = step else {
        return None;
    };
    let StepVal { tapes, state, event, .. } = &**step;
    let mut tape_fields = Vec::with_capacity(m.tapes.len());
    for t in &m.tapes {
        let v = tapes.get(&t.name)?;
        let enc = encode_val_lean(core, v, &t.ty)?;
        tape_fields.push(format!("{} := {enc}", lean_ident(&t.name)));
    }
    let st_enc = encode_state_lean(core, m, state)?;
    let ev_ty = m.emits.clone().unwrap_or(TypeExpr::Unit);
    let ev_enc = match event {
        Val::None => "Option.none".to_owned(),
        Val::Some(ev) => format!("(Option.some {})", encode_val_lean(core, ev, &ev_ty)?),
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
    let Some(Val::Step(step)) = steps.first() else {
        return Err(backend_error(&"empty or non-trace list"));
    };
    let machine = &step.machine;
    let machine = machine.clone();
    let m = core
        .machines
        .iter()
        .find(|m| m.name == machine)
        .ok_or_else(|| backend_error(&format!("unknown machine {machine}")))?;

    let mut encoded = Vec::with_capacity(steps.len());
    for s in &steps {
        encoded.push(encode_step_rec(core, m, s).ok_or_else(|| {
            backend_error(&"trace contains values not yet encodable in trace validation")
        })?);
    }

    let mn = &m.name;
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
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
    LeanBackend::write_project(pkg, &super::SpecRoot::default(), dir.path())?;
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
    let check_src = format!(
        "import KayoPrelude\nimport Spec\nopen KayoSpec\nset_option autoImplicit false\ntheorem should_fail : law_{law_name} := by\n  {tactic_attempt}\n"
    );
    LeanBackend::write_project(pkg, &super::SpecRoot::default(), dir.path())?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::u256::KayoU256;
    use kayo_native_rt::{KayoF32, KayoF64, KayoInt};
    use std::collections::BTreeSet;
    use std::sync::Arc;

    fn core() -> CoreProgram {
        crate::lang::elaborate_spec(
            "pub struct Point { x: U8, y: Int }\n\
             pub struct Pair<A, B> { left: A, right: B }\n\
             pub struct Empty { }\n\
             pub enum Shape { Dot, Circle(Point, U16), Rect { w: U32, h: U32 } }\n\
             pub enum Wrap<T> { Bare, Held(T, Bool), Record { value: T } }\n\
             machine Job {\n\
                 tapes { n: Int, at: Point }\n\
                 states { Idle, Step(Int), terminal Done { code: Int, shape: Shape } }\n\
                 rule start : Idle -> Step(1) { n: _ => 1, at: _ }\n\
             }\n",
        )
        .expect("fixture elaborates")
    }

    fn named(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
        TypeExpr::Named(name.to_owned(), args)
    }

    fn fields(entries: &[(&str, Val)]) -> BTreeMap<String, Val> {
        entries
            .iter()
            .map(|(k, v)| ((*k).to_owned(), v.clone()))
            .collect()
    }

    fn u8v(n: i128) -> Val {
        Val::Int(IntWidth::U8, n)
    }

    fn point(x: i128, y: i128) -> Val {
        Val::structure(
            "Point",
            fields(&[("x", u8v(x)), ("y", Val::Z(KayoInt::from_i128(y)))]),
        )
    }

    fn enc(val: &Val, ty: &TypeExpr) -> Option<String> {
        encode_val_lean(&core(), val, ty)
    }

    fn assert_enc(val: &Val, ty: &TypeExpr, expected: &str) {
        assert_eq!(enc(val, ty).as_deref(), Some(expected), "{val:?} : {ty:?}");
    }

    #[test]
    fn encodes_scalars() {
        assert_enc(&Val::Unit, &TypeExpr::Unit, "()");
        assert_enc(&Val::Bool(true), &TypeExpr::Bool, "true");
        assert_enc(&Val::Bool(false), &TypeExpr::Bool, "false");
        assert_enc(&Val::Z(KayoInt::from_i128(-7)), &TypeExpr::Int, "(-7 : Int)");
        assert_enc(&Val::Int(IntWidth::Int, -7), &TypeExpr::Int, "(-7 : Int)");
        assert_enc(&u8v(255), &TypeExpr::U8, "(255 : UInt8)");
        assert_enc(&Val::Int(IntWidth::U16, 65535), &TypeExpr::U16, "(65535 : UInt16)");
        assert_enc(&Val::Int(IntWidth::U32, 7), &TypeExpr::U32, "(7 : UInt32)");
        assert_enc(
            &Val::Int(IntWidth::U64, i128::from(u64::MAX)),
            &TypeExpr::U64,
            "(18446744073709551615 : UInt64)",
        );
        assert_enc(
            &Val::Int(IntWidth::I64, i128::from(i64::MIN)),
            &TypeExpr::I64,
            "(Int64.ofInt (-9223372036854775808))",
        );
        assert_enc(&Val::str("a\"b"), &TypeExpr::Str, "\"a\\\"b\"");
    }

    #[test]
    fn encodes_wide_ints() {
        let wide = "340282366920938463463374607431768211456";
        assert_enc(
            &Val::Z(wide.parse().expect("big int")),
            &TypeExpr::Int,
            &format!("({wide} : Int)"),
        );
        assert_enc(
            &Val::U256(KayoU256::from_u128(u128::MAX)),
            &TypeExpr::U256,
            "(KayoU256.ofNat 340282366920938463463374607431768211455)",
        );
        assert_enc(
            &Val::Int(IntWidth::U256, i128::MAX),
            &TypeExpr::U256,
            "(KayoU256.ofNat 170141183460469231731687303715884105727)",
        );
        assert_eq!(enc(&Val::Int(IntWidth::U256, -1), &TypeExpr::U256), None);
    }

    #[test]
    fn encodes_floats_by_bit_pattern() {
        assert_enc(
            &Val::F32(KayoF32::from_bits((-0.0f32).to_bits())),
            &TypeExpr::F32,
            "(KayoF32.fromBits 0x80000000)",
        );
        assert_enc(&Val::F32(KayoF32::ZERO), &TypeExpr::F32, "(KayoF32.fromBits 0x00000000)");
        assert_enc(&Val::F32(KayoF32::NAN), &TypeExpr::F32, "(KayoF32.fromBits 0x7fc00000)");
        assert_enc(
            &Val::F32(KayoF32::from_bits(0x7fa0_0001)),
            &TypeExpr::F32,
            "(KayoF32.fromBits 0x7fc00000)",
        );
        assert_enc(
            &Val::F64(KayoF64::from_bits((-0.0f64).to_bits())),
            &TypeExpr::F64,
            "(KayoF64.fromBits 0x8000000000000000)",
        );
        assert_enc(
            &Val::F64(KayoF64::NAN),
            &TypeExpr::F64,
            "(KayoF64.fromBits 0x7ff8000000000000)",
        );
        assert_enc(
            &Val::F64(KayoF64::from_bits(1.5f64.to_bits())),
            &TypeExpr::F64,
            "(KayoF64.fromBits 0x3ff8000000000000)",
        );
    }

    #[test]
    fn encodes_bytes() {
        assert_enc(
            &Val::Bytes(Arc::new(vec![0, 127, 255])),
            &TypeExpr::Bytes,
            "(KayoBytes.fromList [0, 127, 255])",
        );
        assert_enc(
            &Val::Bytes(Arc::new(Vec::new())),
            &TypeExpr::Bytes,
            "(KayoBytes.fromList [])",
        );
    }

    #[test]
    fn encodes_option_result_tuple_list() {
        let opt = TypeExpr::Option(Box::new(TypeExpr::U8));
        assert_enc(&Val::None, &opt, "Option.none");
        assert_enc(&Val::Some(Box::new(u8v(3))), &opt, "(Option.some (3 : UInt8))");
        let res = TypeExpr::Result(Box::new(TypeExpr::U8), Box::new(TypeExpr::Str));
        assert_enc(
            &Val::Ok(Box::new(u8v(3))),
            &res,
            "(Except.ok (3 : UInt8) : (Except String UInt8))",
        );
        assert_enc(
            &Val::Err(Box::new(Val::str("no"))),
            &res,
            "(Except.error \"no\" : (Except String UInt8))",
        );
        let triple = TypeExpr::Tuple(
            Box::new(TypeExpr::U8),
            Box::new(TypeExpr::Tuple(
                Box::new(TypeExpr::Bool),
                Box::new(TypeExpr::Unit),
                false,
            )),
            true,
        );
        assert_enc(
            &Val::Tuple(
                Box::new(u8v(1)),
                Box::new(Val::Tuple(Box::new(Val::Bool(true)), Box::new(Val::Unit))),
            ),
            &triple,
            "((1 : UInt8), (true, ()))",
        );
        let list = TypeExpr::List(Box::new(opt));
        assert_enc(
            &Val::List(vec![Val::None, Val::Some(Box::new(u8v(2)))].into()),
            &list,
            "[Option.none, (Option.some (2 : UInt8))]",
        );
        assert_enc(&Val::List(Vec::new().into()), &list, "[]");
    }

    #[test]
    fn encodes_map_and_set_as_inserts() {
        let map_ty = TypeExpr::Map(Box::new(TypeExpr::U8), Box::new(TypeExpr::Str));
        assert_enc(
            &Val::Map(Arc::new(BTreeMap::new())),
            &map_ty,
            "(KayoMap.empty : (KayoMap UInt8 String))",
        );
        let map = BTreeMap::from([
            (u8v(2), Val::str("b")),
            (u8v(1), Val::str("a")),
        ]);
        assert_enc(
            &Val::Map(Arc::new(map)),
            &map_ty,
            "(KayoMap.insert (KayoMap.insert (KayoMap.empty : (KayoMap UInt8 String)) \
             (1 : UInt8) \"a\") (2 : UInt8) \"b\")",
        );
        let set_ty = TypeExpr::Set(Box::new(named("Point", Vec::new())));
        assert_enc(
            &Val::set(BTreeSet::new()),
            &set_ty,
            "(KayoSet.empty : (KayoSet Point))",
        );
        assert_enc(
            &Val::set(BTreeSet::from([point(1, -1)])),
            &set_ty,
            "(KayoSet.insert (KayoSet.empty : (KayoSet Point)) \
             ({ x := (1 : UInt8), y := (-1 : Int) } : Point))",
        );
        let nested = TypeExpr::Map(Box::new(TypeExpr::Str), Box::new(set_ty));
        assert_enc(
            &Val::Map(Arc::new(BTreeMap::from([(
                Val::str("k"),
                Val::set(BTreeSet::new()),
            )]))),
            &nested,
            "(KayoMap.insert (KayoMap.empty : (KayoMap String (KayoSet Point))) \"k\" \
             (KayoSet.empty : (KayoSet Point)))",
        );
    }

    #[test]
    fn encodes_structs_in_declared_field_order() {
        assert_enc(
            &point(1, 2),
            &named("Point", Vec::new()),
            "({ x := (1 : UInt8), y := (2 : Int) } : Point)",
        );
        assert_enc(
            &Val::structure("Empty", BTreeMap::new()),
            &named("Empty", Vec::new()),
            "({  } : Empty)",
        );
        let pair = Val::structure(
            "Pair",
            fields(&[("right", point(3, 4)), ("left", Val::Bool(true))]),
        );
        assert_enc(
            &pair,
            &named("Pair", vec![TypeExpr::Bool, named("Point", Vec::new())]),
            "({ left := true, right := ({ x := (3 : UInt8), y := (4 : Int) } : Point) } : \
             (Pair Bool Point))",
        );
    }

    #[test]
    fn encodes_enum_constructors_with_arguments() {
        let shape = named("Shape", Vec::new());
        let ctor = |variant: &str, args: Vec<Val>| {
            Val::ctor("Shape", variant, args)
        };
        assert_enc(&ctor("Dot", Vec::new()), &shape, "Shape.Dot");
        assert_enc(
            &ctor("Circle", vec![point(1, 2), Val::Int(IntWidth::U16, 9)]),
            &shape,
            "(Shape.Circle ({ x := (1 : UInt8), y := (2 : Int) } : Point) (9 : UInt16))",
        );
        let u32v = |n| Val::Int(IntWidth::U32, n);
        assert_enc(
            &Val::ctor_struct(
                "Shape",
                "Rect",
                fields(&[("h", u32v(2)), ("w", u32v(1))]),
            ),
            &shape,
            "(Shape.Rect (1 : UInt32) (2 : UInt32))",
        );
        let wrap = named("Wrap", vec![shape]);
        let held = Val::ctor(
            "Wrap",
            "Held",
            vec![ctor("Circle", vec![point(0, 0), Val::Int(IntWidth::U16, 1)]), Val::Bool(false)],
        );
        assert_enc(
            &held,
            &wrap,
            "(Wrap.Held (Shape.Circle ({ x := (0 : UInt8), y := (0 : Int) } : Point) \
             (1 : UInt16)) false)",
        );
        assert_enc(
            &Val::ctor_struct(
                "Wrap",
                "Record",
                fields(&[("value", ctor("Dot", Vec::new()))]),
            ),
            &wrap,
            "(Wrap.Record Shape.Dot)",
        );
        assert_enc(
            &Val::ctor("Wrap", "Bare", Vec::new()),
            &wrap,
            "Wrap.Bare",
        );
    }

    fn step(state: Val, event: Val) -> Val {
        Val::step(StepVal {
            machine: "Job".to_owned(),
            tapes: fields(&[("n", Val::Z(KayoInt::from_i128(1))), ("at", point(5, 6))]),
            state,
            event,
        })
    }

    fn job_state(variant: &str, args: Vec<Val>) -> Val {
        Val::ctor("Job", variant, args)
    }

    #[test]
    fn encodes_machine_states_with_payloads() {
        let core = core();
        let m = &core.machines[0];
        let state = |v: &Val| encode_state_lean(&core, m, v);
        assert_eq!(state(&job_state("Idle", Vec::new())).as_deref(), Some("JobState.Idle"));
        assert_eq!(
            state(&job_state("Step", vec![Val::Z(KayoInt::from_i128(4))])).as_deref(),
            Some("(JobState.Step (4 : Int))")
        );
        let done = Val::ctor_struct(
            "Job",
            "Done",
            fields(&[
                ("shape", Val::ctor("Shape", "Dot", Vec::new())),
                ("code", Val::Z(KayoInt::from_i128(-1))),
            ]),
        );
        assert_eq!(
            state(&done).as_deref(),
            Some("(JobState.Done (-1 : Int) Shape.Dot)")
        );
        assert_eq!(state(&job_state("Missing", Vec::new())), None);
        assert_eq!(state(&job_state("Step", Vec::new())), None);
        assert_eq!(state(&Val::Unit), None);
    }

    #[test]
    fn encodes_machine_steps_and_traces() {
        let core = core();
        let m = &core.machines[0];
        let tapes = "{ n := (1 : Int), «at» := ({ x := (5 : UInt8), y := (6 : Int) } : Point) }";
        let first = step(job_state("Step", vec![Val::Z(KayoInt::from_i128(1))]), Val::None);
        let (cfg, ev, rec) = encode_step_rec(&core, m, &first).expect("step encodes");
        assert_eq!(cfg, format!("{{ tapes := {tapes}, state := (JobState.Step (1 : Int)) }}"));
        assert_eq!(ev, "Option.none");
        let rec_expected = format!(
            "{{ tapes := {tapes}, state := (JobState.Step (1 : Int)), event := Option.none }}"
        );
        assert_eq!(rec, rec_expected);
        assert_eq!(
            encode_val_lean(&core, &first, &named("Job__Step", Vec::new())),
            Some(format!("({rec_expected} : JobStepRec)"))
        );
        assert_eq!(
            encode_val_lean(
                &core,
                &Val::List(vec![first.clone()].into()),
                &TypeExpr::Trace(Box::new(named("Job", Vec::new()))),
            ),
            Some(format!("[({rec_expected} : JobStepRec)]"))
        );
        assert_eq!(encode_val_lean(&core, &first, &named("Other__Step", Vec::new())), None);
        let emitted = step(job_state("Idle", Vec::new()), Val::Some(Box::new(Val::Unit)));
        let (_, ev, _) = encode_step_rec(&core, m, &emitted).expect("event encodes");
        assert_eq!(ev, "(Option.some ())");
        let mut missing_tape = first;
        if let Val::Step(step) = &mut missing_tape {
            Arc::make_mut(step).tapes.remove("at");
        }
        assert_eq!(encode_step_rec(&core, m, &missing_tape), None);
    }

    #[test]
    fn rejects_values_that_do_not_match_the_type() {
        assert_eq!(enc(&u8v(1), &TypeExpr::U16), None);
        assert_eq!(enc(&Val::Int(IntWidth::I64, 1), &TypeExpr::Int), None);
        assert_eq!(enc(&Val::Bool(true), &TypeExpr::Unit), None);
        assert_eq!(enc(&Val::F32(KayoF32::ZERO), &TypeExpr::F64), None);
        assert_eq!(enc(&point(1, 2), &named("Empty", Vec::new())), None);
        assert_eq!(enc(&point(1, 2), &named("Missing", Vec::new())), None);
        let short = Val::structure("Point", fields(&[("x", u8v(1))]));
        assert_eq!(enc(&short, &named("Point", Vec::new())), None);
        let wrong_field = Val::structure(
            "Point",
            fields(&[("x", u8v(1)), ("z", Val::Z(KayoInt::from_i128(0)))]),
        );
        assert_eq!(enc(&wrong_field, &named("Point", Vec::new())), None);
        let shape = named("Shape", Vec::new());
        let ctor = |variant: &str, args: Vec<Val>| {
            Val::ctor("Shape", variant, args)
        };
        assert_eq!(enc(&ctor("Circle", vec![point(1, 2)]), &shape), None);
        assert_eq!(enc(&ctor("Circle", vec![u8v(1), u8v(2)]), &shape), None);
        assert_eq!(enc(&ctor("Rect", vec![u8v(1), u8v(2)]), &shape), None);
        assert_eq!(enc(&ctor("Missing", Vec::new()), &shape), None);
        assert_eq!(enc(&ctor("Dot", Vec::new()), &named("Wrap", vec![TypeExpr::U8])), None);
        let list = TypeExpr::List(Box::new(TypeExpr::U8));
        assert_eq!(enc(&Val::List(vec![u8v(1), Val::Bool(true)].into()), &list), None);
        let map_ty = TypeExpr::Map(Box::new(TypeExpr::U8), Box::new(TypeExpr::U8));
        let bad_map = BTreeMap::from([(u8v(1), Val::Bool(true))]);
        assert_eq!(enc(&Val::Map(Arc::new(bad_map)), &map_ty), None);
    }
}
