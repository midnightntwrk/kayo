#![forbid(unsafe_code)]
//! Qualified stdlib & external hook dispatch in `core_eval`, delegating pure builtins to
//! [`crate::lang::stdlib_pure`].

use super::wasm_hooks::eval_wasm_hook_runtime;
use super::{EvalFlow, Val, World};
use crate::lang::core_ir::{QualTarget, TypeExpr};
pub(super) use crate::lang::stdlib_pure::{
    apply_binop, checked_int, coerce_type, val_as_usize, val_eq,
};
pub(crate) use crate::lang::val::mask_width;

pub(super) fn eval_qual_call(target: &QualTarget, args: Vec<Val>, w: &World<'_>) -> EvalFlow {
    match target {
        QualTarget::Builtin(op) => crate::lang::val::prims::eval_builtin(*op, &args).map_or_else(
            || crate::lang::stdlib_pure::eval_builtin_owned(*op, args, w.program),
            crate::lang::val::prims::into_flow,
        ),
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
            let v = Val::ctor(enum_name.clone(), variant.clone(), args);
            match w.check_payload(&v, enum_name) {
                Ok(()) => EvalFlow::Ok(v),
                Err(fault) => fault.into(),
            }
        }
    }
}
