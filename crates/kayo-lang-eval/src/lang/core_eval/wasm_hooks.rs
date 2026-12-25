#![forbid(unsafe_code)]
//! Live WebAssembly guest & component hook marshaling and dispatch for `core_eval`.

use super::stdlib::{coerce_type, mask_width};
use super::{EvalFlow, Val};
use crate::lang::val::CtorVal;
use crate::lang::core_ir::IntWidth;
use crate::lang::core_ir::TypeExpr;
use crate::lang::u256::KayoU256;
use kayo_hooks::{
    ComponentVal, EntryIndex, GuestHookDispatch, SharedHookTape, WasmComponentDispatcher,
    WasmGuestDispatcher, WasmHookRuntime,
};
use std::collections::BTreeMap;
use std::sync::Arc;

pub(super) fn encode_wasm_guest_args(args: &[Val]) -> Result<Vec<u8>, String> {
    let mut payload = Vec::new();
    payload.push(1u8); // ABI v1
    let arg_count = u32::try_from(args.len()).map_err(|_| "wasm-hook-too-many-args".to_owned())?;
    payload.extend_from_slice(&arg_count.to_le_bytes());
    for a in args {
        match a {
            Val::Int(..) | Val::Z(_) => {
                let dec = match a {
                    Val::Int(_, n) => n.to_string(),
                    Val::Z(n) => n.to_string(),
                    _ => unreachable!(),
                };
                let len =
                    u32::try_from(dec.len()).map_err(|_| "wasm-hook-arg-too-large".to_owned())?;
                payload.push(1u8);
                payload.extend_from_slice(&len.to_le_bytes());
                payload.extend_from_slice(dec.as_bytes());
            }
            Val::U256(u) => {
                let dec = u.to_dec_string();
                let len =
                    u32::try_from(dec.len()).map_err(|_| "wasm-hook-arg-too-large".to_owned())?;
                payload.push(1u8);
                payload.extend_from_slice(&len.to_le_bytes());
                payload.extend_from_slice(dec.as_bytes());
            }
            Val::Bool(b) => {
                payload.push(2u8);
                payload.push(u8::from(*b));
            }
            Val::Str(s) => {
                let len =
                    u32::try_from(s.len()).map_err(|_| "wasm-hook-arg-too-large".to_owned())?;
                payload.push(3u8);
                payload.extend_from_slice(&len.to_le_bytes());
                payload.extend_from_slice(s.as_bytes());
            }
            Val::Bytes(bs) => {
                let len =
                    u32::try_from(bs.len()).map_err(|_| "wasm-hook-arg-too-large".to_owned())?;
                payload.push(4u8);
                payload.extend_from_slice(&len.to_le_bytes());
                payload.extend_from_slice(bs);
            }
            _ => return Err("wasm-hook-unsupported-arg".to_owned()),
        }
    }
    Ok(payload)
}

fn dispatch_error(prefix: &str, error: &kayo_hooks::HookError) -> EvalFlow {
    let reason = format!("{prefix}:{error}");
    match error {
        kayo_hooks::HookError::GuestResourceExhausted(_) => EvalFlow::Incomplete(reason),
        _ => EvalFlow::Refused(reason),
    }
}

#[doc(hidden)]
#[must_use]
pub fn eval_wasm_hook_runtime(
    runtime: &WasmHookRuntime,
    hook_name: &str,
    op_name: &str,
    entry_index: u32,
    param_tys: &[TypeExpr],
    ret_ty: &TypeExpr,
    args: &[Val],
) -> EvalFlow {
    let flow = match runtime {
        WasmHookRuntime::Component(comp) => {
            eval_wasm_component_hook(comp, hook_name, op_name, param_tys, ret_ty, args)
        }
        WasmHookRuntime::CoreModule(core_mod) => {
            eval_wasm_guest_hook(core_mod, entry_index, args, ret_ty)
        }
    };
    replay_flow(runtime.hook_tape(), flow)
}

/// Replaces `flow` when the replay of `tape` has stopped: the tape does not describe this run, so
/// the program has no result.
fn replay_flow(tape: Option<&SharedHookTape>, flow: EvalFlow) -> EvalFlow {
    match tape.and_then(SharedHookTape::replay_mismatch) {
        Some(mismatch) => EvalFlow::Incomplete(format!("wasm-hook-replay:{mismatch}")),
        None => flow,
    }
}

pub(super) fn eval_wasm_component_hook(
    dispatcher: &WasmComponentDispatcher,
    hook_name: &str,
    op_name: &str,
    param_tys: &[TypeExpr],
    ret_ty: &TypeExpr,
    args: &[Val],
) -> EvalFlow {
    let mut comp_args = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let ty = param_tys.get(idx);
        match val_to_component_val(a, ty) {
            Ok(cv) => comp_args.push(cv),
            Err(msg) => return EvalFlow::Refused(msg),
        }
    }
    match dispatcher.invoke_typed(Some(hook_name), op_name, &comp_args) {
        Ok(cv) => match component_val_to_val(&cv, ret_ty) {
            Ok(v) => EvalFlow::Ok(v),
            Err(msg) => EvalFlow::Refused(msg),
        },
        Err(e) => dispatch_error("wasm-component-error", &e),
    }
}

/// Converts a `core_eval` [`Val`] into a typed [`ComponentVal`] according to an optional expected
/// `kayo-lang` [`TypeExpr`].
///
/// # Errors
/// Returns an error string if the value cannot be represented as the target component value.
#[doc(hidden)]
pub fn val_to_component_val(
    v: &Val,
    expected: Option<&TypeExpr>,
) -> Result<ComponentVal, String> {
    match (v, expected) {
        (Val::Unit, _) => Ok(ComponentVal::Unit),
        (Val::Bool(b), _) => Ok(ComponentVal::Bool(*b)),
        (Val::F32(x), _) => Ok(ComponentVal::F32(x.to_bits())),
        (Val::F64(x), _) => Ok(ComponentVal::F64(x.to_bits())),
        (Val::Str(s), _) => Ok(ComponentVal::String(String::clone(s))),
        (Val::Bytes(bs), _) => Ok(ComponentVal::Bytes((**bs).clone())),
        (Val::U256(u), _) => Ok(ComponentVal::U256(u.0)),
        (Val::Int(_, n), Some(TypeExpr::U256)) => {
            Ok(ComponentVal::U256(KayoU256::from_i128_mod(*n).0))
        }
        (Val::Int(_, n), Some(TypeExpr::U8)) | (Val::Int(IntWidth::U8, n), None) => {
            let u = u8::try_from(mask_width(IntWidth::U8, *n))
                .map_err(|_| "wasm-component-u8-range".to_owned())?;
            Ok(ComponentVal::U8(u))
        }
        (Val::Int(_, n), Some(TypeExpr::U16)) | (Val::Int(IntWidth::U16, n), None) => {
            let u = u16::try_from(mask_width(IntWidth::U16, *n))
                .map_err(|_| "wasm-component-u16-range".to_owned())?;
            Ok(ComponentVal::U16(u))
        }
        (Val::Int(_, n), Some(TypeExpr::U32)) | (Val::Int(IntWidth::U32, n), None) => {
            let u = u32::try_from(mask_width(IntWidth::U32, *n))
                .map_err(|_| "wasm-component-u32-range".to_owned())?;
            Ok(ComponentVal::U32(u))
        }
        (Val::Int(_, n), Some(TypeExpr::U64)) | (Val::Int(IntWidth::U64, n), None) => {
            let u = u64::try_from(mask_width(IntWidth::U64, *n))
                .map_err(|_| "wasm-component-u64-range".to_owned())?;
            Ok(ComponentVal::U64(u))
        }
        (Val::Int(_, n), Some(TypeExpr::I64)) | (Val::Int(IntWidth::I64, n), None) => {
            let s = i64::try_from(mask_width(IntWidth::I64, *n))
                .map_err(|_| "wasm-component-i64-range".to_owned())?;
            Ok(ComponentVal::S64(s))
        }
        (Val::Z(n), _) => Ok(ComponentVal::String(n.to_string())),
        (Val::Int(_, n), _) => Ok(ComponentVal::String(n.to_string())),
        (Val::None, _) => Ok(ComponentVal::Option(None)),
        (Val::Some(inner), _) => {
            let inner_ty = match expected {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            Ok(ComponentVal::Option(Some(Box::new(val_to_component_val(
                inner, inner_ty,
            )?))))
        }
        (Val::Ok(inner), _) => {
            let ok_ty = match expected {
                Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                _ => None,
            };
            Ok(ComponentVal::Result(Ok(Box::new(val_to_component_val(
                inner, ok_ty,
            )?))))
        }
        (Val::Err(inner), _) => {
            let err_ty = match expected {
                Some(TypeExpr::Result(_, e)) => Some(e.as_ref()),
                _ => None,
            };
            Ok(ComponentVal::Result(Err(Box::new(val_to_component_val(
                inner, err_ty,
            )?))))
        }
        (Val::List(xs), _) => {
            let elem_ty = match expected {
                Some(TypeExpr::List(t)) => Some(t.as_ref()),
                _ => None,
            };
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(val_to_component_val(x, elem_ty)?);
            }
            Ok(ComponentVal::List(out))
        }
        (Val::Tuple(fst, snd), _) => {
            let (ta, tb) = match expected {
                Some(TypeExpr::Tuple(ty_a, ty_b, ..)) => (Some(ty_a.as_ref()), Some(ty_b.as_ref())),
                _ => (None, None),
            };
            let mut items = vec![val_to_component_val(fst, ta)?];
            flatten_tuple_to_component(snd, tb, &mut items)?;
            Ok(ComponentVal::Tuple(items))
        }
        (Val::Struct(sv), _) => {
            let fields = &sv.fields;
            let mut out = Vec::with_capacity(fields.len());
            for (k, fv) in fields {
                out.push((k.clone(), val_to_component_val(fv, None)?));
            }
            Ok(ComponentVal::Record(out))
        }
        (Val::Ctor(cv), _) => {
            let CtorVal { variant, args, .. } = &**cv;
            val_ctor_to_component(variant, args)
        }
        _ => Err("wasm-component-unsupported-arg".to_owned()),
    }
}

pub(super) fn val_ctor_to_component(variant: &str, args: &[Val]) -> Result<ComponentVal, String> {
    if args.is_empty() {
        return Ok(ComponentVal::Enum(kayo_hooks::to_wit_kebab(variant)));
    }
    let payload = if args.len() == 1 {
        val_to_component_val(&args[0], None)?
    } else {
        let mut items = Vec::with_capacity(args.len());
        for a in args {
            items.push(val_to_component_val(a, None)?);
        }
        ComponentVal::Tuple(items)
    };
    Ok(ComponentVal::Variant(
        kayo_hooks::to_wit_kebab(variant),
        Some(Box::new(payload)),
    ))
}

pub(super) fn flatten_tuple_to_component(
    v: &Val,
    expected: Option<&TypeExpr>,
    out: &mut Vec<ComponentVal>,
) -> Result<(), String> {
    if let Val::Tuple(a, b) = v {
        let (ta, tb) = match expected {
            Some(TypeExpr::Tuple(x, y, ..)) => (Some(x.as_ref()), Some(y.as_ref())),
            _ => (None, None),
        };
        out.push(val_to_component_val(a, ta)?);
        flatten_tuple_to_component(b, tb, out)
    } else {
        out.push(val_to_component_val(v, expected)?);
        Ok(())
    }
}

/// Converts a [`ComponentVal`] returned by a WebAssembly Component back into a `core_eval` [`Val`].
///
/// # Errors
/// Returns an error string if the component value does not match `ret_ty`.
#[doc(hidden)]
pub fn component_val_to_val(cv: &ComponentVal, ret_ty: &TypeExpr) -> Result<Val, String> {
    match cv {
        ComponentVal::Unit => Ok(Val::Unit),
        ComponentVal::Bool(b) => Ok(Val::Bool(*b)),
        ComponentVal::F32(bits) => Ok(Val::F32(kayo_native_rt::KayoF32::from_bits(*bits))),
        ComponentVal::F64(bits) => Ok(Val::F64(kayo_native_rt::KayoF64::from_bits(*bits))),
        ComponentVal::U8(n) => Ok(coerce_type(ret_ty, Val::Int(IntWidth::U8, i128::from(*n)))),
        ComponentVal::U16(n) => Ok(coerce_type(ret_ty, Val::Int(IntWidth::U16, i128::from(*n)))),
        ComponentVal::U32(n) => Ok(coerce_type(ret_ty, Val::Int(IntWidth::U32, i128::from(*n)))),
        ComponentVal::U64(n) => Ok(coerce_type(ret_ty, Val::Int(IntWidth::U64, i128::from(*n)))),
        ComponentVal::S64(n) => Ok(coerce_type(ret_ty, Val::Int(IntWidth::I64, i128::from(*n)))),
        ComponentVal::U256(limbs) => Ok(Val::U256(KayoU256(*limbs))),
        ComponentVal::Bytes(bs) => match ret_ty {
            TypeExpr::U256 => Ok(Val::U256(KayoU256::from_be_bytes(bs))),
            _ => Ok(Val::Bytes(Arc::new(bs.clone()))),
        },
        ComponentVal::String(s) => match ret_ty {
            TypeExpr::U256 => KayoU256::from_str_radix(s, 10)
                .map(Val::U256)
                .ok_or_else(|| "wasm-component-bad-u256".to_owned()),
            TypeExpr::Int
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64 => s
                .parse::<kayo_native_rt::KayoInt>()
                .map(|n| coerce_type(ret_ty, Val::Z(n)))
                .map_err(|()| "wasm-component-bad-int".to_owned()),
            _ => Ok(Val::str(s.clone())),
        },
        ComponentVal::Option(opt) => match opt {
            None => Ok(Val::None),
            Some(inner) => {
                let inner_ty = match ret_ty {
                    TypeExpr::Option(t) => t.as_ref(),
                    other => other,
                };
                Ok(Val::Some(Box::new(component_val_to_val(inner, inner_ty)?)))
            }
        },
        ComponentVal::Result(res) => match res {
            Ok(inner) => {
                let ok_ty = match ret_ty {
                    TypeExpr::Result(t, _) => t.as_ref(),
                    other => other,
                };
                Ok(Val::Ok(Box::new(component_val_to_val(inner, ok_ty)?)))
            }
            Err(inner) => {
                let err_ty = match ret_ty {
                    TypeExpr::Result(_, e) => e.as_ref(),
                    other => other,
                };
                Ok(Val::Err(Box::new(component_val_to_val(inner, err_ty)?)))
            }
        },
        ComponentVal::List(xs) => component_list_to_val(xs, ret_ty),
        ComponentVal::Tuple(xs) => {
            if let [
                ComponentVal::U64(l0),
                ComponentVal::U64(l1),
                ComponentVal::U64(l2),
                ComponentVal::U64(l3),
            ] = xs.as_slice()
                && matches!(ret_ty, TypeExpr::U256)
            {
                return Ok(Val::U256(KayoU256([*l0, *l1, *l2, *l3])));
            }
            unflatten_component_tuple(xs, ret_ty)
        }
        ComponentVal::Record(fs) => component_record_to_val(fs, ret_ty),
        ComponentVal::Variant(tag, payload) => {
            let enum_name = match ret_ty.unrestricted() {
                TypeExpr::Named(n, _) => n.clone(),
                _ => "Variant".to_owned(),
            };
            let args = match payload {
                Some(inner) => vec![component_val_to_val(inner, &TypeExpr::Int)?],
                None => Vec::new(),
            };
            Ok(Val::ctor(enum_name, tag.clone(), args))
        }
        ComponentVal::Enum(tag) => {
            let enum_name = match ret_ty.unrestricted() {
                TypeExpr::Named(n, _) => n.clone(),
                _ => "Enum".to_owned(),
            };
            Ok(Val::ctor(enum_name, tag.clone(), Vec::new()))
        }
    }
}

pub(super) fn component_list_to_val(xs: &[ComponentVal], ret_ty: &TypeExpr) -> Result<Val, String> {
    if matches!(ret_ty, TypeExpr::Bytes) {
        let mut bs = Vec::with_capacity(xs.len());
        for x in xs {
            if let ComponentVal::U8(b) = x {
                bs.push(*b);
            } else {
                return Err("wasm-component-non-u8-bytes".to_owned());
            }
        }
        return Ok(Val::Bytes(Arc::new(bs)));
    }
    let elem_ty = match ret_ty {
        TypeExpr::List(t) => t.as_ref(),
        other => other,
    };
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(component_val_to_val(x, elem_ty)?);
    }
    Ok(Val::List(out.into()))
}

pub(super) fn component_record_to_val(
    fs: &[(String, ComponentVal)],
    ret_ty: &TypeExpr,
) -> Result<Val, String> {
    let name = match ret_ty.unrestricted() {
        TypeExpr::Named(n, _) => n.clone(),
        _ => "Record".to_owned(),
    };
    let mut map = BTreeMap::new();
    for (k, fv) in fs {
        map.insert(
            k.replace('-', "_"),
            component_val_to_val(fv, &TypeExpr::Int)?,
        );
    }
    Ok(Val::structure(name, map))
}

pub(super) fn unflatten_component_tuple(xs: &[ComponentVal], ty: &TypeExpr) -> Result<Val, String> {
    match xs {
        [] => Ok(Val::Unit),
        [single] => component_val_to_val(single, ty),
        [head, tail @ ..] => {
            let (ta, tb) = match ty {
                TypeExpr::Tuple(a, b, ..) => (a.as_ref(), b.as_ref()),
                other => (other, other),
            };
            let hv = component_val_to_val(head, ta)?;
            let tv = unflatten_component_tuple(tail, tb)?;
            Ok(Val::Tuple(Box::new(hv), Box::new(tv)))
        }
    }
}

pub(super) fn eval_wasm_guest_hook(
    dispatcher: &WasmGuestDispatcher,
    entry_index: u32,
    args: &[Val],
    ret_ty: &TypeExpr,
) -> EvalFlow {
    let payload = match encode_wasm_guest_args(args) {
        Ok(p) => p,
        Err(msg) => return EvalFlow::Refused(msg),
    };
    let resp = match dispatcher.invoke(EntryIndex(entry_index), &payload) {
        Ok(r) => r,
        Err(e) => return dispatch_error("wasm-hook-error", &e),
    };
    decode_wasm_guest_resp(&resp.payload, ret_ty)
}

pub(super) fn decode_wasm_guest_resp(out: &[u8], ret_ty: &TypeExpr) -> EvalFlow {
    if out.len() < 2 || out[0] != 1 {
        return EvalFlow::Refused("wasm-hook-bad-abi".to_owned());
    }
    if out[1] == 0 {
        return EvalFlow::Refused("wasm-hook-none".to_owned());
    }
    if out.len() < 3 {
        return EvalFlow::Refused("wasm-hook-short-response".to_owned());
    }
    let tag = out[2];
    match tag {
        1 if out.len() >= 7 => {
            let dlen = u32::from_le_bytes([out[3], out[4], out[5], out[6]]) as usize;
            if out.len() < 7 + dlen {
                return EvalFlow::Refused("wasm-hook-truncated-int".to_owned());
            }
            let Ok(dec) = std::str::from_utf8(&out[7..7 + dlen]) else {
                return EvalFlow::Refused("wasm-hook-bad-int-utf8".to_owned());
            };
            if matches!(ret_ty, TypeExpr::U256) {
                let Some(u) = KayoU256::from_str_radix(dec, 10) else {
                    return EvalFlow::Refused("wasm-hook-bad-u256".to_owned());
                };
                EvalFlow::Ok(Val::U256(u))
            } else if let Ok(n) = dec.parse::<kayo_native_rt::KayoInt>() {
                EvalFlow::Ok(coerce_type(ret_ty, Val::Z(n)))
            } else if let Some(u) = KayoU256::from_str_radix(dec, 10) {
                EvalFlow::Ok(Val::U256(u))
            } else {
                EvalFlow::Refused("wasm-hook-bad-int".to_owned())
            }
        }
        2 if out.len() >= 4 => EvalFlow::Ok(Val::Bool(out[3] != 0)),
        3 if out.len() >= 7 => {
            let slen = u32::from_le_bytes([out[3], out[4], out[5], out[6]]) as usize;
            if out.len() < 7 + slen {
                return EvalFlow::Refused("wasm-hook-truncated-str".to_owned());
            }
            match std::str::from_utf8(&out[7..7 + slen]) {
                Ok(s) => EvalFlow::Ok(Val::str(s)),
                Err(_) => EvalFlow::Refused("wasm-hook-bad-str-utf8".to_owned()),
            }
        }
        4 if out.len() >= 7 => {
            let blen = u32::from_le_bytes([out[3], out[4], out[5], out[6]]) as usize;
            if out.len() < 7 + blen {
                return EvalFlow::Refused("wasm-hook-truncated-bytes".to_owned());
            }
            let bytes = out[7..7 + blen].to_vec();
            match ret_ty {
                TypeExpr::U256 => EvalFlow::Ok(Val::U256(KayoU256::from_be_bytes(&bytes))),
                _ => EvalFlow::Ok(Val::Bytes(Arc::new(bytes))),
            }
        }
        _ => EvalFlow::Refused(format!("wasm-hook-unknown-tag:{tag}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_hooks::tape::{HookCassette, HookOp};
    use kayo_hooks::{GuestPoolConfig, HookError};

    #[test]
    fn a_stopped_replay_is_incomplete_and_never_a_program_result() {
        let is_ok = |flow| matches!(flow, EvalFlow::Ok(Val::Unit));
        let tape = SharedHookTape::replaying(HookCassette::default());
        assert!(is_ok(replay_flow(None, EvalFlow::Ok(Val::Unit))));
        assert!(is_ok(replay_flow(Some(&tape), EvalFlow::Ok(Val::Unit))));
        let op = HookOp::CoreEntry(EntryIndex(0));
        let error = tape
            .replay_next([0; 32], &op, &[])
            .expect("replaying")
            .expect_err("the tape is empty");
        assert!(matches!(
            dispatch_error("wasm-hook-error", &error),
            EvalFlow::Refused(_)
        ));
        for flow in [EvalFlow::Ok(Val::Unit), dispatch_error("wasm-hook-error", &error)] {
            assert!(matches!(
                replay_flow(Some(&tape), flow),
                EvalFlow::Incomplete(reason) if reason.contains("mismatch at call 0")
            ));
        }
    }

    #[test]
    fn pool_saturation_is_incomplete_but_guest_traps_are_refusals() {
        let config = GuestPoolConfig {
            fallback_to_ondemand: false,
            ..Default::default()
        };
        let saturated = config
            .select_strategy(config.max_instances)
            .expect_err("pool full");
        for prefix in ["wasm-component-error", "wasm-hook-error"] {
            assert!(matches!(
                dispatch_error(prefix, &saturated),
                EvalFlow::Incomplete(_)
            ));
            let trap = HookError::GuestTrap("unreachable".into());
            assert!(matches!(
                dispatch_error(prefix, &trap),
                EvalFlow::Refused(_)
            ));
        }
    }
}
