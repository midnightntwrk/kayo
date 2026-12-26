#![forbid(unsafe_code)]
//! Qualified stdlib & external hook dispatch in `core_eval`, delegating pure builtins to
//! [`crate::lang::stdlib_pure`].

use super::wasm_hooks::eval_wasm_hook_runtime;
use super::{EvalFlow, Val, World, kayo_int_limbs};
use crate::lang::core_ir::{BuiltinOp as B, IntWidth, QualTarget, TypeExpr};
pub(super) use crate::lang::stdlib_pure::{
    apply_binop, checked_int, coerce_type, val_as_usize, val_eq,
};
pub(crate) use crate::lang::val::mask_width;
use std::sync::Arc;

fn charge_builtin_budget(op: B, args: &[Val], w: &World<'_>) -> Option<EvalFlow> {
    w.budget.as_ref()?;
    match (op, args) {
        (B::BytesZeros, [n]) => {
            let non_negative = match n {
                Val::Int(_, k) => *k >= 0,
                Val::Z(k) => !k.negative(),
                Val::U256(_) => true,
                _ => false,
            };
            if !non_negative {
                return None;
            }
            w.charge_bytes(val_as_usize(n).unwrap_or(usize::MAX))
        }
        (B::BytesFromList, [Val::List(xs)]) => w.charge_bytes(xs.len()),
        (B::BytesSlice, [Val::Bytes(bs), off, len]) => {
            let (o, l) = (val_as_usize(off)?, val_as_usize(len)?);
            let start = o.min(bs.len());
            let end = start.saturating_add(l).min(bs.len());
            w.charge_bytes(end - start)
        }
        (B::BytesConcat, [Val::Bytes(a), Val::Bytes(b)]) => {
            w.charge_bytes(a.len().saturating_add(b.len()))
        }
        (B::BytesFromU256Be, [_]) => w.charge_bytes(32),
        (B::U256ToHex, [_]) => w.charge_bytes(64),
        (B::StrConcat, [Val::Str(a), Val::Str(b)]) => {
            w.charge_bytes(a.len().saturating_add(b.len()))
        }
        (B::StrStripPrefix, [Val::Str(a), Val::Str(b)]) if a.starts_with(b.as_str()) => {
            w.charge_bytes(a.len().saturating_sub(b.len()))
        }
        (B::StrStripSuffix, [Val::Str(a), Val::Str(b)]) if a.ends_with(b.as_str()) => {
            w.charge_bytes(a.len().saturating_sub(b.len()))
        }
        (B::StrSlice, [Val::Str(s), start, end]) => {
            let a = val_as_usize(start)?.min(s.len());
            let b = val_as_usize(end)?.min(s.len()).max(a);
            w.charge_bytes(b - a)
        }
        (B::StrUnescapeLit, [Val::Str(s)]) => w.charge_bytes(s.len()),
        (B::IntToStr(_), [Val::Z(n)]) => {
            let limbs = kayo_int_limbs(n);
            w.charge_bytes(limbs.saturating_mul(20)).or_else(|| {
                w.charge_work(u64::try_from(limbs.saturating_mul(limbs)).unwrap_or(u64::MAX))
            })
        }
        (B::ListPush, [Val::List(vs), _]) => {
            let elems = if vs.is_unique() {
                1
            } else {
                vs.len().saturating_add(1)
            };
            w.charge_bytes(elems.saturating_mul(std::mem::size_of::<Val>()))
        }
        (B::ListConcat, [Val::List(a), Val::List(b)]) => {
            let elems = if a.is_unique() {
                b.len()
            } else {
                a.len().saturating_add(b.len())
            };
            w.charge_bytes(elems.saturating_mul(std::mem::size_of::<Val>()))
        }
        (B::ListSet, [Val::List(vs), idx, _]) if !vs.is_unique() => {
            let i = val_as_usize(idx)?;
            if i < vs.len() {
                w.charge_bytes(vs.len().saturating_mul(std::mem::size_of::<Val>()))
            } else {
                None
            }
        }
        (B::ListReverse, [Val::List(vs)]) => {
            w.charge_bytes(vs.len().saturating_mul(std::mem::size_of::<Val>()))
        }
        (B::MapInsert, [Val::Map(m), _, _]) => {
            let entries = if Arc::strong_count(m) == 1 {
                1
            } else {
                m.len().saturating_add(1)
            };
            w.charge_bytes(entries.saturating_mul(2 * std::mem::size_of::<Val>()))
        }
        (B::MapRemove, [Val::Map(m), k]) if Arc::strong_count(m) > 1 && m.contains_key(k) => {
            w.charge_bytes(m.len().saturating_mul(2 * std::mem::size_of::<Val>()))
        }
        (B::MapEntries, [Val::Map(m)]) => {
            w.charge_bytes(m.len().saturating_mul(2 * std::mem::size_of::<Val>()))
        }
        (B::SetInsert, [Val::Set(s), v]) if !s.contains(v) => {
            let elems = if Arc::strong_count(s) == 1 {
                1
            } else {
                s.len().saturating_add(1)
            };
            w.charge_bytes(elems.saturating_mul(std::mem::size_of::<Val>()))
        }
        (
            B::IntCheckedDiv(IntWidth::Int)
            | B::IntCheckedRem(IntWidth::Int)
            | B::IntTruncDiv(IntWidth::Int)
            | B::IntTruncRem(IntWidth::Int),
            [Val::Z(a), Val::Z(_)],
        ) => {
            let limbs = kayo_int_limbs(a);
            w.charge_limbs(limbs)
                .or_else(|| w.charge_work(u64::try_from(limbs).unwrap_or(u64::MAX)))
        }
        _ => None,
    }
}

pub(super) fn eval_qual_call(target: &QualTarget, args: Vec<Val>, w: &World<'_>) -> EvalFlow {
    match target {
        QualTarget::Builtin(op) => {
            if let Some(stop) = charge_builtin_budget(*op, &args, w) {
                return stop;
            }
            let flow = crate::lang::val::prims::eval_builtin(*op, &args).map_or_else(
                || crate::lang::stdlib_pure::eval_builtin_owned(*op, args, w.program),
                crate::lang::val::prims::into_flow,
            );
            if let EvalFlow::Ok(Val::Z(ref z)) = flow
                && let Some(stop) = w.charge_limbs(kayo_int_limbs(z))
            {
                return stop;
            }
            flow
        }
        QualTarget::Hook { .. } if let Some(code) = crate::lang::resolve::undef_refusal(target) => {
            EvalFlow::Refused(code)
        }
        QualTarget::Hook { effect: ns, op } => {
            let decl = w.program.hooks.iter().find(|h| h.name == *ns);
            let entry = decl.and_then(|h| h.fns.iter().enumerate().find(|(_, f)| f.name == *op));
            let returned = |v: Val| match entry {
                Some((_, f)) => w
                    .coerce_and_check(&f.ret_ty, v, || format!("result of `{ns}::{op}`"))
                    .map_or_else(EvalFlow::from, EvalFlow::Ok),
                None => EvalFlow::Ok(v),
            };
            if let Some(rc) = &w.rich_cov {
                rc.borrow_mut().record_effect_op(ns, op);
            }
            if let Some(bound) = w.hooks.bindings().find(|h| {
                h.hook == *ns
                    && h.op == *op
                    && h.args.len() == args.len()
                    && h.args.iter().zip(&args).all(|(x, y)| val_eq(x, y))
            }) {
                return returned(bound.result.clone());
            }
            if let Some(runtime) = w.wasm_hooks.get(ns)
                && let Some((entry_idx, fn_sig)) = entry
            {
                let Ok(idx) = u32::try_from(entry_idx) else {
                    return EvalFlow::Refused("wasm-hook-index-overflow".to_owned());
                };
                let param_tys: Vec<TypeExpr> = fn_sig.params.iter().map(|p| p.ty.clone()).collect();
                return match eval_wasm_hook_runtime(
                    runtime,
                    ns,
                    op,
                    idx,
                    &param_tys,
                    &fn_sig.ret_ty,
                    &args,
                ) {
                    EvalFlow::Ok(v) => returned(v),
                    stop => stop,
                };
            }
            EvalFlow::Refused("hook-unbound".to_owned())
        }
        QualTarget::Ctor {
            enum_name, variant, ..
        } => {
            if !args.is_empty()
                && let Some(stop) =
                    w.charge_bytes(args.len().saturating_mul(std::mem::size_of::<Val>()))
            {
                return stop;
            }
            let v = Val::ctor(enum_name.clone(), variant.clone(), args);
            match w.check_payload(&v, enum_name) {
                Ok(()) => EvalFlow::Ok(v),
                Err(fault) => fault.into(),
            }
        }
    }
}
