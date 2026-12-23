//! Host side of `extern hook` calls made by a worker.

use super::super::core_eval::eval_wasm_hook_runtime;
use super::super::core_ir::{CoreProgram, IntWidth, TypeExpr};
use super::super::u256::KayoU256;
use super::super::val::{EvalFlow, Val};
use super::codec::hex;
use kayo_hooks::WasmHookRuntime;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Wasm runtimes answering the hook calls of one program.
#[derive(Clone, Copy)]
pub(super) struct Hooks<'a> {
    pub core: &'a CoreProgram,
    pub runtimes: &'a BTreeMap<String, Arc<WasmHookRuntime>>,
}

pub(super) enum Reply {
    Value(String),
    Unbound,
    /// The hook ran and did not return a value.
    Failed(EvalFlow),
}

impl Hooks<'_> {
    pub(super) fn answer(&self, request: &[String]) -> Reply {
        let [hook, op, raw @ ..] = request else {
            return Reply::Unbound;
        };
        let Some(runtime) = self.runtimes.get(hook) else {
            return Reply::Unbound;
        };
        let Some((index, f)) = self
            .core
            .hooks
            .iter()
            .find(|h| &h.name == hook)
            .and_then(|h| h.fns.iter().enumerate().find(|(_, f)| &f.name == op))
        else {
            return Reply::Unbound;
        };
        let types: Vec<TypeExpr> = f.params.iter().map(|p| p.ty.clone()).collect();
        let args = raw
            .iter()
            .zip(&types)
            .map(|(raw, ty)| parse(raw, ty))
            .collect::<Option<Vec<_>>>()
            .filter(|args| args.len() == types.len() && raw.len() == types.len());
        let (Some(args), Ok(index)) = (args, u32::try_from(index)) else {
            return Reply::Failed(EvalFlow::Refused("wasm-hook-unsupported-arg".to_owned()));
        };
        match eval_wasm_hook_runtime(runtime, hook, op, index, &types, &f.ret_ty, &args) {
            EvalFlow::Ok(value) => format(&value).map_or_else(
                || Reply::Failed(EvalFlow::Refused("wasm-hook-unsupported-ret".to_owned())),
                Reply::Value,
            ),
            failed => Reply::Failed(failed),
        }
    }
}

fn parse(raw: &str, ty: &TypeExpr) -> Option<Val> {
    use TypeExpr as T;
    match ty {
        T::Unit => Some(Val::Unit),
        T::Bool => raw.parse().ok().map(Val::Bool),
        T::Int => raw.parse().ok().map(Val::Z),
        T::U256 => KayoU256::from_str_radix(raw, 10).map(Val::U256),
        T::U8 | T::U16 | T::U32 | T::U64 | T::I64 => raw
            .parse()
            .ok()
            .map(|n| Val::Int(IntWidth::from_type(ty), n)),
        T::Str => Some(Val::Str(raw.to_owned())),
        T::Bytes => (0..raw.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(raw.get(i..i + 2)?, 16).ok())
            .collect::<Option<Vec<_>>>()
            .map(|bytes| Val::Bytes(Arc::new(bytes))),
        T::Named(name, args) if args.is_empty() => {
            Some(Val::Ctor(name.clone(), raw.to_owned(), Vec::new()))
        }
        _ => None,
    }
}

fn format(value: &Val) -> Option<String> {
    match value {
        Val::Unit => Some(String::new()),
        Val::Bool(b) => Some(b.to_string()),
        Val::Z(n) => Some(n.to_string()),
        Val::Int(_, n) => Some(n.to_string()),
        Val::U256(n) => Some(n.to_dec_string()),
        Val::Str(s) => Some(s.clone()),
        Val::Bytes(bytes) => Some(hex(bytes)),
        Val::Ctor(_, variant, args) if args.is_empty() => Some(variant.clone()),
        _ => None,
    }
}
