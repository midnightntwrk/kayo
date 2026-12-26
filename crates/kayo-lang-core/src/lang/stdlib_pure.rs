#![forbid(unsafe_code)]
//! Pure hook-free standard library operations (`List`, `Map`, `Set`, `Str`, `Bytes`, fixed-width
//! integer arithmetic, `U256`, `F32`/`F64`, binary operators, coercions, and value equality).

use crate::lang::core_ir::{BinOp, BuiltinOp as B, CoreProgram, IntWidth, IntWidth as W, TypeExpr};
use crate::lang::u256::KayoU256;
use crate::lang::val::{CtorStructVal, CtorVal, EvalFlow, FixedIntTag, ListVal, StructVal, Val};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Largest byte count a single `Bytes` allocation builtin may produce.
///
/// A larger request yields [`EvalFlow::Incomplete`] with [`BYTES_ALLOC_LIMIT_REASON`] in every
/// evaluator (`CoreEval` and the `NativeLayer` prelude, on 64-bit and `wasm32` hosts alike).
pub const MAX_BYTES_ALLOC: usize = 16 * 1024 * 1024;

/// Largest element count a single `List` concatenation may produce:
/// the default host byte budget's worth of [`Val`] slots.
pub const MAX_LIST_ALLOC: usize =
    kayo_budget::HostBudgetLimits::DEFAULT_MAX_BYTES / std::mem::size_of::<Val>();

/// Incomplete reason for a `Bytes` or `Str` allocation above [`MAX_BYTES_ALLOC`],
/// or a `List` concatenation above [`MAX_LIST_ALLOC`].
pub const BYTES_ALLOC_LIMIT_REASON: &str = "bytes-alloc-limit";

/// Checks the length of `a ++ b` against `cap` before anything is allocated,
/// so repeated doubling fails closed instead of exhausting host memory.
fn concat_over_cap(a: usize, b: usize, cap: usize) -> Option<EvalFlow> {
    a.checked_add(b)
        .is_none_or(|len| len > cap)
        .then(|| EvalFlow::Incomplete(BYTES_ALLOC_LIMIT_REASON.to_owned()))
}

fn bytes_zeros(n: &Val) -> Option<EvalFlow> {
    let non_negative = match n {
        Val::Int(_, k) => *k >= 0,
        Val::Z(k) => !k.negative(),
        Val::U256(_) => true,
        _ => false,
    };
    if !non_negative {
        return None;
    }
    Some(
        match val_as_usize(n).filter(|len| *len <= MAX_BYTES_ALLOC) {
            Some(len) => EvalFlow::Ok(Val::Bytes(Arc::new(vec![0u8; len]))),
            None => EvalFlow::Incomplete(BYTES_ALLOC_LIMIT_REASON.to_owned()),
        },
    )
}

/// Evaluate a pure `BuiltinOp` qualified call without external hook access.
#[must_use]
pub fn eval_builtin_qual(op: B, args: &[Val], program: &CoreProgram) -> EvalFlow {
    if let Some(flow) = eval_collection_qual(op, args, program)
        .or_else(|| eval_bytes_qual(op, args))
        .or_else(|| eval_float_qual(op, args))
        .or_else(|| eval_cast_qual(op, args))
        .or_else(|| eval_syntax_arena_qual(op, args))
    {
        return flow;
    }

    if let Some(w) = op.fixed_width_bit_op() {
        return eval_fixed_width_op(op, w, args);
    }

    if op.width() == Some(W::U256)
        && let [a, b] = args
        && let (Some(ua), Some(ub)) = (val_as_u256(a), val_as_u256(b))
    {
        return eval_u256_width_op(op, ua, ub);
    }

    if op.width() == Some(W::Int)
        && matches!(
            op,
            B::IntCheckedDiv(_)
                | B::IntCheckedRem(_)
                | B::IntTruncDiv(_)
                | B::IntTruncRem(_)
        )
        && let [Val::Z(a), Val::Z(b)] = args
    {
        let result = match op {
            B::IntCheckedDiv(_) => a.clone().checked_div_euclid(b.clone()),
            B::IntCheckedRem(_) => a.clone().checked_rem_euclid(b.clone()),
            B::IntTruncDiv(_) => a.clone().trunc_div(b.clone()),
            _ => a.clone().trunc_rem(b.clone()),
        };
        return if matches!(op, B::IntCheckedDiv(_) | B::IntCheckedRem(_)) {
            EvalFlow::Ok(result.map_or(Val::None, |v| Val::Some(Box::new(Val::Z(v)))))
        } else {
            z_result(result)
        };
    }
    if let Some(width) = op.width()
        && let [Val::Int(_, a), Val::Int(_, b)] = args
    {
        return eval_width_op(width, op, *a, *b);
    }

    EvalFlow::Refused("invalid-builtin-arguments".into())
}

/// Evaluate a pure `BuiltinOp` with owned arguments.
///
/// Collection-updating builtins consume their collection argument,
/// so a uniquely owned buffer is updated in place instead of being copied.
#[must_use]
pub fn eval_builtin_owned(op: B, mut args: Vec<Val>, program: &CoreProgram) -> EvalFlow {
    let set_index = match (op, args.as_slice()) {
        (B::ListSet, [Val::List(_), idx, _]) => val_as_usize(idx),
        _ => None,
    };
    if let (Some(i), [Val::List(vs), _, val]) = (set_index, args.as_mut_slice()) {
        let mut out = std::mem::take(vs);
        if i < out.len() {
            out.set_val(i, std::mem::replace(val, Val::Unit));
        }
        return EvalFlow::Ok(Val::List(out));
    }
    match (op, args.as_mut_slice()) {
        (B::ListPush, [Val::List(vs), v]) => {
            let mut out = std::mem::take(vs);
            out.push_val(std::mem::replace(v, Val::Unit));
            EvalFlow::Ok(Val::List(out))
        }
        (B::ListConcat, [Val::List(a), Val::List(b)]) => {
            if let Some(over) = concat_over_cap(a.len(), b.len(), MAX_LIST_ALLOC) {
                return over;
            }
            let mut out = std::mem::take(a);
            out.concat_val(b);
            EvalFlow::Ok(Val::List(out))
        }
        (B::SetInsert, [Val::Set(s), v]) => {
            let mut out = std::mem::take(s);
            if !out.contains(v) {
                Arc::make_mut(&mut out).insert(std::mem::replace(v, Val::Unit));
            }
            EvalFlow::Ok(Val::Set(out))
        }
        (B::MapInsert, [Val::Map(m), k, v]) => {
            let mut out = std::mem::take(m);
            Arc::make_mut(&mut out).insert(
                std::mem::replace(k, Val::Unit),
                std::mem::replace(v, Val::Unit),
            );
            EvalFlow::Ok(Val::Map(out))
        }
        (B::MapRemove, [Val::Map(m), k]) => {
            let mut out = std::mem::take(m);
            if out.contains_key(k) {
                Arc::make_mut(&mut out).remove(k);
            }
            EvalFlow::Ok(Val::Map(out))
        }
        _ => eval_builtin_qual(op, &args, program),
    }
}

/// Evaluate pure collection (`Map`, `Set`, `List`, `Str`, numeric formatting) builtins.
#[must_use]
pub fn eval_collection_qual(op: B, args: &[Val], program: &CoreProgram) -> Option<EvalFlow> {
    let flow = match (op, args) {
        (B::MapEmpty, []) => EvalFlow::Ok(Val::Map(Arc::new(BTreeMap::new()))),
        (B::MapInsert, [Val::Map(m), k, v]) => {
            let mut m2 = (**m).clone();
            m2.insert(k.clone(), v.clone());
            EvalFlow::Ok(Val::Map(Arc::new(m2)))
        }
        (B::MapGet, [Val::Map(m), k]) => match m.get(k) {
            Some(v) => EvalFlow::Ok(Val::Some(Box::new(v.clone()))),
            None => EvalFlow::Ok(Val::None),
        },
        (B::MapGetOr, [Val::Map(m), k, def]) => {
            EvalFlow::Ok(m.get(k).cloned().unwrap_or_else(|| def.clone()))
        }
        (B::MapContains, [Val::Map(m), k]) => EvalFlow::Ok(Val::Bool(m.contains_key(k))),
        (B::MapRemove, [Val::Map(m), k]) => {
            let mut m2 = (**m).clone();
            m2.remove(k);
            EvalFlow::Ok(Val::Map(Arc::new(m2)))
        }
        (B::MapEntries, [Val::Map(m)]) => {
            let entries = crate::lang::val::ordered_entries(m, program)
                .into_iter()
                .map(|(k, v)| Val::Tuple(Box::new(k.clone()), Box::new(v.clone())))
                .collect();
            EvalFlow::Ok(Val::List(entries))
        }
        (B::SetEmpty, []) => EvalFlow::Ok(Val::set(BTreeSet::new())),
        (B::SetInsert, [Val::Set(s), v]) => {
            let mut s2 = Arc::clone(s);
            if !s2.contains(v) {
                Arc::make_mut(&mut s2).insert(v.clone());
            }
            EvalFlow::Ok(Val::Set(s2))
        }
        (B::SetContains, [Val::Set(s), v]) => EvalFlow::Ok(Val::Bool(s.contains(v))),
        (B::ListLen, [Val::List(vs)]) => EvalFlow::Ok(Val::Int(IntWidth::U64, vs.len() as i128)),
        (B::ListPush, [Val::List(vs), v]) => {
            let mut v2 = vs.clone();
            v2.push_val(v.clone());
            EvalFlow::Ok(Val::List(v2))
        }
        (B::ListGet, [Val::List(vs), idx]) => {
            let i = val_as_usize(idx)?;
            EvalFlow::Ok(
                vs.get(i)
                    .cloned()
                    .map_or(Val::None, |v| Val::Some(Box::new(v))),
            )
        }
        (B::ListGetOr, [Val::List(vs), idx, def]) => {
            let i = val_as_usize(idx)?;
            EvalFlow::Ok(vs.get(i).cloned().unwrap_or_else(|| def.clone()))
        }
        (B::ListSet, [Val::List(vs), idx, val]) => {
            let i = val_as_usize(idx)?;
            let mut v2 = vs.clone();
            if i < v2.len() {
                v2.set_val(i, val.clone());
            }
            EvalFlow::Ok(Val::List(v2))
        }
        (B::ListTake, [Val::List(vs), n]) => {
            let k = val_as_usize(n)?;
            EvalFlow::Ok(Val::List(vs.slice(0, k)))
        }
        (B::ListDrop, [Val::List(vs), n]) => {
            let k = val_as_usize(n)?;
            EvalFlow::Ok(Val::List(vs.tail_from(k)))
        }
        (B::ListReverse, [Val::List(vs)]) => {
            let mut v2 = vs.clone();
            v2.reverse();
            EvalFlow::Ok(Val::List(v2))
        }
        (B::ListConcat, [Val::List(a), Val::List(b)]) => {
            if let Some(over) = concat_over_cap(a.len(), b.len(), MAX_LIST_ALLOC) {
                return Some(over);
            }
            let mut out = a.clone();
            out.concat_val(b);
            EvalFlow::Ok(Val::List(out))
        }
        _ => return eval_str_and_num_qual(op, args),
    };
    Some(flow)
}

pub(super) fn eval_str_and_num_qual(op: B, args: &[Val]) -> Option<EvalFlow> {
    let flow = match (op, args) {
        (B::StrLen, [Val::Str(s)]) => EvalFlow::Ok(Val::Int(IntWidth::U64, s.len() as i128)),
        (B::StrConcat, [Val::Str(a), Val::Str(b)]) => {
            if let Some(over) = concat_over_cap(a.len(), b.len(), MAX_BYTES_ALLOC) {
                return Some(over);
            }
            let mut out = String::with_capacity(a.len() + b.len());
            out.push_str(a);
            out.push_str(b);
            EvalFlow::Ok(Val::str(out))
        }
        (B::StrStartsWith, [Val::Str(a), Val::Str(b)]) => {
            EvalFlow::Ok(Val::Bool(a.starts_with(b.as_str())))
        }
        (B::StrEndsWith, [Val::Str(a), Val::Str(b)]) => {
            EvalFlow::Ok(Val::Bool(a.ends_with(b.as_str())))
        }
        (B::StrStripPrefix, [Val::Str(a), Val::Str(b)]) => EvalFlow::Ok(
            a.strip_prefix(b.as_str())
                .map_or(Val::None, |r| Val::Some(Box::new(Val::str(r)))),
        ),
        (B::StrStripSuffix, [Val::Str(a), Val::Str(b)]) => EvalFlow::Ok(
            a.strip_suffix(b.as_str())
                .map_or(Val::None, |r| Val::Some(Box::new(Val::str(r)))),
        ),
        (B::StrSlice, [Val::Str(s), start, end]) => {
            let a = val_as_usize(start)?.min(s.len());
            let b = val_as_usize(end)?.min(s.len()).max(a);
            let slice = s.get(a..b).unwrap_or("");
            EvalFlow::Ok(Val::str(slice))
        }
        (B::StrByteAt, [Val::Str(s), idx]) => {
            let i = val_as_usize(idx)?;
            EvalFlow::Ok(s.as_bytes().get(i).copied().map_or(Val::None, |b| {
                Val::Some(Box::new(Val::Int(IntWidth::U8, i128::from(b))))
            }))
        }
        (B::StrUnescapeLit, [Val::Str(s)]) => {
            let inner = s
                .strip_prefix('"')
                .and_then(|r| r.strip_suffix('"'))
                .unwrap_or(s.as_str());
            let mut out = String::with_capacity(inner.len());
            let mut chars = inner.chars();
            while let Some(ch) = chars.next() {
                if ch == '\\' {
                    match chars.next() {
                        Some('n') => out.push('\n'),
                        Some('r') => out.push('\r'),
                        Some('t') => out.push('\t'),
                        Some('\\') | None => out.push('\\'),
                        Some('"') => out.push('"'),
                        Some(other) => {
                            out.push('\\');
                            out.push(other);
                        }
                    }
                } else {
                    out.push(ch);
                }
            }
            EvalFlow::Ok(Val::str(out))
        }
        (B::IntToStr(_), [Val::Z(n)]) => EvalFlow::Ok(Val::str(n.to_string())),
        (B::IntToStr(_), [Val::Int(_, n)]) => EvalFlow::Ok(Val::str(n.to_string())),
        (B::IntToStr(W::U256), [v]) => EvalFlow::Ok(Val::str(val_as_u256(v)?.to_dec_string())),
        (B::U256ToHex, [v]) => EvalFlow::Ok(Val::str(val_as_u256(v)?.to_hex_string())),
        (B::U256FromHex, [Val::Str(s)]) => {
            let clean = s
                .strip_prefix("0x")
                .or_else(|| s.strip_prefix("0X"))
                .unwrap_or(s.as_str())
                .replace('_', "");
            EvalFlow::Ok(
                KayoU256::from_str_radix(&clean, 16)
                    .map_or(Val::None, |u| Val::Some(Box::new(Val::U256(u)))),
            )
        }
        _ => return None,
    };
    Some(flow)
}

fn val_to_u32(v: &Val) -> Option<u32> {
    match v {
        Val::Int(_, n) => u32::try_from(*n).ok(),
        Val::Z(n) => u32::try_from(n.clone()).ok(),
        _ => None,
    }
}

fn val_to_u64(v: &Val) -> Option<u64> {
    match v {
        Val::Int(_, n) => u64::try_from(*n).ok(),
        Val::Z(n) => u64::try_from(n.clone()).ok(),
        _ => None,
    }
}

fn zero_span_val() -> Val {
    let mut fields = BTreeMap::new();
    fields.insert("start".to_owned(), Val::Int(IntWidth::U64, 0));
    fields.insert("end".to_owned(), Val::Int(IntWidth::U64, 0));
    fields.insert("line".to_owned(), Val::Int(IntWidth::U64, 0));
    fields.insert("col".to_owned(), Val::Int(IntWidth::U64, 0));
    Val::structure("Span", fields)
}

fn arena_node_at(sv: &StructVal, id: usize) -> Option<&StructVal> {
    let Val::List(nodes) = sv.fields.get("nodes")? else {
        return None;
    };
    let Val::Struct(node) = nodes.get(id)? else {
        return None;
    };
    Some(node)
}

#[expect(
    clippy::too_many_lines,
    reason = "single dispatch table for all 10 read-only SyntaxArena builtins"
)]
fn eval_syntax_arena_qual(op: B, args: &[Val]) -> Option<EvalFlow> {
    let flow = match (op, args) {
        (B::SyntaxArenaRoot, [Val::Struct(sv)]) if sv.name == "SyntaxArena" => {
            EvalFlow::Ok(sv.fields.get("root").cloned().unwrap_or(Val::Int(IntWidth::U64, 0)))
        }
        (B::SyntaxArenaNodeCount, [Val::Struct(sv)]) if sv.name == "SyntaxArena" => {
            let count = match sv.fields.get("nodes") {
                Some(Val::List(nodes)) => nodes.len() as i128,
                _ => 0,
            };
            EvalFlow::Ok(Val::Int(IntWidth::U64, count))
        }
        (B::SyntaxArenaSource, [Val::Struct(sv)]) if sv.name == "SyntaxArena" => {
            EvalFlow::Ok(sv.fields.get("src").cloned().unwrap_or_else(|| Val::str("")))
        }
        (B::SyntaxArenaNodeKind, [Val::Struct(sv), id_val]) if sv.name == "SyntaxArena" => {
            let id = val_as_usize(id_val)?;
            let kind = arena_node_at(sv, id)
                .and_then(|n| n.fields.get("kind"))
                .cloned()
                .unwrap_or_else(|| Val::str(""));
            EvalFlow::Ok(kind)
        }
        (B::SyntaxArenaNodeIsLeaf, [Val::Struct(sv), id_val]) if sv.name == "SyntaxArena" => {
            let id = val_as_usize(id_val)?;
            let is_leaf = arena_node_at(sv, id)
                .and_then(|n| match n.fields.get("is_leaf") {
                    Some(Val::Bool(b)) => Some(*b),
                    _ => None,
                })
                .unwrap_or(false);
            EvalFlow::Ok(Val::Bool(is_leaf))
        }
        (B::SyntaxArenaNodeSpan, [Val::Struct(sv), id_val]) if sv.name == "SyntaxArena" => {
            let id = val_as_usize(id_val)?;
            let span = arena_node_at(sv, id).map_or_else(zero_span_val, |n| {
                let mut fields = BTreeMap::new();
                fields.insert(
                    "start".to_owned(),
                    n.fields.get("start").cloned().unwrap_or(Val::Int(IntWidth::U64, 0)),
                );
                fields.insert(
                    "end".to_owned(),
                    n.fields.get("end").cloned().unwrap_or(Val::Int(IntWidth::U64, 0)),
                );
                fields.insert(
                    "line".to_owned(),
                    n.fields.get("line").cloned().unwrap_or(Val::Int(IntWidth::U64, 0)),
                );
                fields.insert(
                    "col".to_owned(),
                    n.fields.get("col").cloned().unwrap_or(Val::Int(IntWidth::U64, 0)),
                );
                Val::structure("Span", fields)
            });
            EvalFlow::Ok(span)
        }
        (B::SyntaxArenaChildCount, [Val::Struct(sv), id_val]) if sv.name == "SyntaxArena" => {
            let id = val_as_usize(id_val)?;
            let count = arena_node_at(sv, id)
                .and_then(|n| n.fields.get("child_len"))
                .cloned()
                .unwrap_or(Val::Int(IntWidth::U64, 0));
            EvalFlow::Ok(count)
        }
        (B::SyntaxArenaChildAt, [Val::Struct(sv), node_val, idx_val]) if sv.name == "SyntaxArena" => {
            let id = val_as_usize(node_val)?;
            let idx = val_as_usize(idx_val)?;
            let child = arena_node_at(sv, id).and_then(|n| {
                let child_len = n.fields.get("child_len").and_then(val_as_usize)?;
                if idx >= child_len {
                    return None;
                }
                let child_start = n.fields.get("child_start").and_then(val_as_usize)?;
                let Val::List(children) = sv.fields.get("children")? else {
                    return None;
                };
                children.get(child_start.checked_add(idx)?).cloned()
            });
            EvalFlow::Ok(child.map_or(Val::None, |v| Val::Some(Box::new(v))))
        }
        (B::SyntaxArenaChildren, [Val::Struct(sv), id_val]) if sv.name == "SyntaxArena" => {
            let id = val_as_usize(id_val)?;
            let list = arena_node_at(sv, id)
                .and_then(|n| {
                    let child_start = n.fields.get("child_start").and_then(val_as_usize)?;
                    let child_len = n.fields.get("child_len").and_then(val_as_usize)?;
                    let Val::List(children) = sv.fields.get("children")? else {
                        return None;
                    };
                    let end = child_start.checked_add(child_len)?;
                    Some(children.slice(child_start, end))
                })
                .unwrap_or_default();
            EvalFlow::Ok(Val::List(list))
        }
        (B::SyntaxArenaLeafText, [Val::Struct(sv), id_val]) if sv.name == "SyntaxArena" => {
            let id = val_as_usize(id_val)?;
            let text = arena_node_at(sv, id)
                .and_then(|n| {
                    let Some(Val::Bool(true)) = n.fields.get("is_leaf") else {
                        return None;
                    };
                    let start = n.fields.get("start").and_then(val_as_usize)?;
                    let end = n.fields.get("end").and_then(val_as_usize)?;
                    let Val::Str(src) = sv.fields.get("src")? else {
                        return None;
                    };
                    src.get(start..end)
                })
                .unwrap_or("");
            EvalFlow::Ok(Val::str(text))
        }
        _ => return None,
    };
    Some(flow)
}

/// Evaluate pure IEEE-754 floating-point builtins (`F32` / `F64`).
#[must_use]
pub fn eval_float_qual(op: B, args: &[Val]) -> Option<EvalFlow> {
    use crate::lang::core_ir::FloatWidth as FW;
    use kayo_native_rt::{KayoF32, KayoF64};
    let flow = match (op, args) {
        (B::FloatFromBits(FW::F32), [v]) => EvalFlow::Ok(Val::F32(KayoF32::from_bits(val_to_u32(v)?))),
        (B::FloatFromBits(FW::F64), [v]) => EvalFlow::Ok(Val::F64(KayoF64::from_bits(val_to_u64(v)?))),
        (B::FloatToBits(FW::F32), [Val::F32(x)]) => {
            EvalFlow::Ok(Val::Int(IntWidth::U32, i128::from(x.to_bits())))
        }
        (B::FloatToBits(FW::F64), [Val::F64(x)]) => {
            EvalFlow::Ok(Val::Int(IntWidth::U64, i128::from(x.to_bits())))
        }
        (B::FloatIsNaN(FW::F32), [Val::F32(x)]) => EvalFlow::Ok(Val::Bool(x.is_nan())),
        (B::FloatIsNaN(FW::F64), [Val::F64(x)]) => EvalFlow::Ok(Val::Bool(x.is_nan())),
        (B::FloatIsInfinite(FW::F32), [Val::F32(x)]) => EvalFlow::Ok(Val::Bool(x.is_infinite())),
        (B::FloatIsInfinite(FW::F64), [Val::F64(x)]) => EvalFlow::Ok(Val::Bool(x.is_infinite())),
        (B::FloatNeg(FW::F32), [Val::F32(x)]) => EvalFlow::Ok(Val::F32(x.ieee_neg())),
        (B::FloatNeg(FW::F64), [Val::F64(x)]) => EvalFlow::Ok(Val::F64(x.ieee_neg())),
        (B::FloatAbs(FW::F32), [Val::F32(x)]) => EvalFlow::Ok(Val::F32(x.abs())),
        (B::FloatAbs(FW::F64), [Val::F64(x)]) => EvalFlow::Ok(Val::F64(x.abs())),
        (B::FloatSqrt(FW::F32), [Val::F32(x)]) => EvalFlow::Ok(Val::F32(x.sqrt())),
        (B::FloatSqrt(FW::F64), [Val::F64(x)]) => EvalFlow::Ok(Val::F64(x.sqrt())),
        (B::FloatAdd(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::F32(a.ieee_add(*b))),
        (B::FloatAdd(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::F64(a.ieee_add(*b))),
        (B::FloatSub(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::F32(a.ieee_sub(*b))),
        (B::FloatSub(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::F64(a.ieee_sub(*b))),
        (B::FloatMul(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::F32(a.ieee_mul(*b))),
        (B::FloatMul(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::F64(a.ieee_mul(*b))),
        (B::FloatDiv(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::F32(a.ieee_div(*b))),
        (B::FloatDiv(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::F64(a.ieee_div(*b))),
        (B::FloatRem(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::F32(a.ieee_rem(*b))),
        (B::FloatRem(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::F64(a.ieee_rem(*b))),
        (B::FloatIeeeEq(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_eq(*b))),
        (B::FloatIeeeEq(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_eq(*b))),
        (B::FloatIeeeLt(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_lt(*b))),
        (B::FloatIeeeLt(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_lt(*b))),
        (B::FloatIeeeLe(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_le(*b))),
        (B::FloatIeeeLe(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_le(*b))),
        (B::FloatIeeeGt(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_gt(*b))),
        (B::FloatIeeeGt(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_gt(*b))),
        (B::FloatIeeeGe(FW::F32), [Val::F32(a), Val::F32(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_ge(*b))),
        (B::FloatIeeeGe(FW::F64), [Val::F64(a), Val::F64(b)]) => EvalFlow::Ok(Val::Bool(a.ieee_ge(*b))),
        (B::FloatCast(FW::F32, FW::F64), [Val::F32(a)]) => EvalFlow::Ok(Val::F64(a.to_f64())),
        (B::FloatCast(FW::F64, FW::F32), [Val::F64(a)]) => EvalFlow::Ok(Val::F32(a.to_f32())),
        _ => return None,
    };
    Some(flow)
}

/// Evaluate pure `Bytes` builtins.
#[must_use]
pub fn eval_bytes_qual(op: B, args: &[Val]) -> Option<EvalFlow> {
    let flow = match (op, args) {
        (B::BytesEmpty, []) => EvalFlow::Ok(Val::Bytes(Arc::new(Vec::new()))),
        (B::BytesFromU8, [b]) => EvalFlow::Ok(Val::Bytes(Arc::new(vec![val_to_u8(b)?]))),
        (B::BytesFromList, [Val::List(xs)]) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                let Some(u) = val_to_u8(x) else {
                    return Some(EvalFlow::Refused("bytes-from-list-non-u8".to_owned()));
                };
                out.push(u);
            }
            EvalFlow::Ok(Val::Bytes(Arc::new(out)))
        }
        (B::BytesZeros, [n]) => return bytes_zeros(n),
        (B::BytesLen, [Val::Bytes(bs)]) => EvalFlow::Ok(Val::Int(IntWidth::U64, bs.len() as i128)),
        (B::BytesGet, [Val::Bytes(bs), idx]) => {
            let i = val_as_usize(idx)?;
            EvalFlow::Ok(bs.get(i).copied().map_or(Val::None, |b| {
                Val::Some(Box::new(Val::Int(IntWidth::U8, i128::from(b))))
            }))
        }
        (B::BytesGetOr, [Val::Bytes(bs), idx, def]) => {
            let (i, d) = (val_as_usize(idx)?, val_to_u8(def)?);
            let b = bs.get(i).copied().unwrap_or(d);
            EvalFlow::Ok(Val::Int(IntWidth::U8, i128::from(b)))
        }
        (B::BytesSlice, [Val::Bytes(bs), off, len]) => {
            let (o, l) = (val_as_usize(off)?, val_as_usize(len)?);
            let start = o.min(bs.len());
            let end = start.saturating_add(l).min(bs.len());
            EvalFlow::Ok(Val::Bytes(Arc::new(bs[start..end].to_vec())))
        }
        (B::BytesConcat, [Val::Bytes(a), Val::Bytes(b)]) => {
            if let Some(over) = concat_over_cap(a.len(), b.len(), MAX_BYTES_ALLOC) {
                return Some(over);
            }
            let mut out = Vec::with_capacity(a.len() + b.len());
            out.extend_from_slice(a);
            out.extend_from_slice(b);
            EvalFlow::Ok(Val::Bytes(Arc::new(out)))
        }
        (B::BytesToU256Be, [Val::Bytes(bs)]) => {
            EvalFlow::Ok(Val::U256(KayoU256::from_be_bytes(bs)))
        }
        (B::BytesFromU256Be, [v]) => {
            EvalFlow::Ok(Val::Bytes(Arc::new(val_as_u256(v)?.to_be_bytes().to_vec())))
        }
        _ => return None,
    };
    Some(flow)
}

/// Evaluate pure integer-width cast builtins.
#[must_use]
pub fn eval_cast_qual(op: B, args: &[Val]) -> Option<EvalFlow> {
    let B::IntCast(src, dst) = op else {
        return None;
    };
    let (src, dst) = (src.repr(), dst.repr());
    let [v @ (Val::Z(_) | Val::Int(..) | Val::U256(_))] = args else {
        return None;
    };
    Some(EvalFlow::Ok(coerce_type(
        &dst,
        coerce_type(&src, v.clone()),
    )))
}

/// Evaluate a `U256` width-qualified arithmetic builtin.
#[must_use]
pub fn eval_u256_width_op(op: B, a: KayoU256, b: KayoU256) -> EvalFlow {
    match op {
        B::IntWrappingAdd(_) => EvalFlow::Ok(Val::U256(a.wrapping_add(b))),
        B::IntWrappingSub(_) => EvalFlow::Ok(Val::U256(a.wrapping_sub(b))),
        B::IntWrappingMul(_) => EvalFlow::Ok(Val::U256(a.wrapping_mul(b))),
        B::IntCheckedAdd(_) => EvalFlow::Ok(
            a.checked_add(b)
                .map_or(Val::None, |v| Val::Some(Box::new(Val::U256(v)))),
        ),
        B::IntCheckedSub(_) => EvalFlow::Ok(
            a.checked_sub(b)
                .map_or(Val::None, |v| Val::Some(Box::new(Val::U256(v)))),
        ),
        B::IntCheckedMul(_) => EvalFlow::Ok(
            a.checked_mul(b)
                .map_or(Val::None, |v| Val::Some(Box::new(Val::U256(v)))),
        ),
        B::IntCheckedDiv(_) => EvalFlow::Ok(
            a.checked_div(b)
                .map_or(Val::None, |v| Val::Some(Box::new(Val::U256(v)))),
        ),
        B::IntCheckedRem(_) => EvalFlow::Ok(
            a.checked_rem(b)
                .map_or(Val::None, |v| Val::Some(Box::new(Val::U256(v)))),
        ),
        B::IntTruncDiv(_) => a.checked_div(b).map_or_else(
            || EvalFlow::Refused("div-by-zero".to_owned()),
            |v| EvalFlow::Ok(Val::U256(v)),
        ),
        B::IntTruncRem(_) => a.checked_rem(b).map_or_else(
            || EvalFlow::Refused("div-by-zero".to_owned()),
            |v| EvalFlow::Ok(Val::U256(v)),
        ),
        B::IntSaturatingAdd(_) => EvalFlow::Ok(Val::U256(a.saturating_add(b))),
        B::IntSaturatingSub(_) => EvalFlow::Ok(Val::U256(a.saturating_sub(b))),
        B::IntSaturatingMul(_) => EvalFlow::Ok(Val::U256(a.saturating_mul(b))),
        _ => EvalFlow::Refused("unknown-width-op".to_owned()),
    }
}

/// Convert an integer value (`Z`, `Int`, or `U256`) to a host `usize` if non-negative and in range.
#[must_use]
pub fn val_as_usize(v: &Val) -> Option<usize> {
    match v {
        Val::Z(n) => usize::try_from(i128::try_from(n.clone()).ok()?).ok(),
        Val::Int(_, n) => usize::try_from(*n).ok(),
        Val::U256(u) => usize::try_from(u.to_u128()?).ok(),
        _ => None,
    }
}

pub(super) fn val_to_u8(v: &Val) -> Option<u8> {
    match v {
        Val::Int(_, n) => u8::try_from(mask_width(IntWidth::U8, *n)).ok(),
        Val::U256(u) => Some(u.to_u8()),
        _ => None,
    }
}

/// Convert an integer value (`U256`, `Z`, or `Int`) to a `KayoU256`.
#[must_use]
pub fn val_as_u256(v: &Val) -> Option<KayoU256> {
    match v {
        Val::U256(u) => Some(*u),
        Val::Z(n) => Some(KayoU256(n.words())),
        Val::Int(_, n) => Some(KayoU256::from_i128_mod(*n)),
        _ => None,
    }
}

/// Fixed-width integer value (`U8`..`U64`, `I64` two's-complement, or `U256`) as a `KayoU256`
/// together with its declared bit width; `None` for unbounded `Int` and non-integer values.
#[must_use]
pub fn val_to_bits_u256(v: &Val) -> Option<(KayoU256, u32)> {
    match v {
        Val::Int(w @ (W::U8 | W::U16 | W::U32 | W::U64), n) => {
            let masked = mask_width(*w, *n).cast_unsigned();
            Some((KayoU256::from_u128(masked), w.bit_width()?))
        }
        Val::Int(W::I64, n) => {
            let bits = i64::try_from(*n).ok()?.cast_unsigned();
            Some((KayoU256::from_u64(bits), 64))
        }
        Val::U256(u) => Some((*u, 256)),
        _ => None,
    }
}

/// Bits `shift .. shift + width` of `val`; widths and shifts beyond 256 bits read as zero.
#[must_use]
pub const fn extract_bits_u256(val: &KayoU256, shift: u32, width: u32) -> KayoU256 {
    let mask = KayoU256::ONE.shl(width).wrapping_sub(KayoU256::ONE);
    val.shr(shift).bitand(mask)
}

/// Evaluate a fixed-width (`U8`/`U16`/`U32`/`U64`/`I64`) wrapping/checked/saturating builtin.
#[must_use]
pub fn eval_width_op(width: IntWidth, op: B, a: i128, b: i128) -> EvalFlow {
    match op {
        B::IntWrappingAdd(_) => EvalFlow::Ok(Val::Int(width, mask_width(width, a.wrapping_add(b)))),
        B::IntWrappingSub(_) => EvalFlow::Ok(Val::Int(width, mask_width(width, a.wrapping_sub(b)))),
        B::IntWrappingMul(_) => EvalFlow::Ok(Val::Int(width, mask_width(width, a.wrapping_mul(b)))),
        B::IntCheckedAdd(_) => EvalFlow::Ok(checked_opt_int(width, a.checked_add(b))),
        B::IntCheckedSub(_) => EvalFlow::Ok(checked_opt_int(width, a.checked_sub(b))),
        B::IntCheckedMul(_) => EvalFlow::Ok(checked_opt_int(width, a.checked_mul(b))),
        B::IntCheckedDiv(_) => EvalFlow::Ok(if b == 0 {
            Val::None
        } else {
            checked_opt_int(width, a.checked_div_euclid(b))
        }),
        B::IntCheckedRem(_) => EvalFlow::Ok(if b == 0 {
            Val::None
        } else {
            checked_opt_int(width, Some(a.wrapping_rem_euclid(b)))
        }),
        B::IntTruncDiv(_) => {
            if b == 0 {
                EvalFlow::Refused("div-by-zero".to_owned())
            } else {
                checked_host_int(width, a.checked_div(b), false)
            }
        }
        B::IntTruncRem(_) => {
            if b == 0 {
                EvalFlow::Refused("div-by-zero".to_owned())
            } else {
                checked_int(width, a.wrapping_rem(b))
            }
        }
        B::IntSaturatingAdd(_) => {
            EvalFlow::Ok(Val::Int(width, saturate_int(width, a.saturating_add(b))))
        }
        B::IntSaturatingSub(_) => {
            EvalFlow::Ok(Val::Int(width, saturate_int(width, a.saturating_sub(b))))
        }
        B::IntSaturatingMul(_) => {
            EvalFlow::Ok(Val::Int(width, saturate_int(width, a.saturating_mul(b))))
        }
        _ => EvalFlow::Refused("unknown-width-op".to_owned()),
    }
}

const fn fixed_bits(w: IntWidth) -> u32 {
    match w {
        IntWidth::U8 => 8,
        IntWidth::U16 => 16,
        IntWidth::U32 => 32,
        IntWidth::U256 => 256,
        IntWidth::U64 | IntWidth::I64 | IntWidth::Int => 64,
    }
}

fn fixed_signed(w: IntWidth, a: i128) -> i128 {
    let m = 1i128 << fixed_bits(w);
    let a = a.rem_euclid(m);
    if a >= m >> 1 { a - m } else { a }
}

fn fixed_int(w: IntWidth, x: i128) -> EvalFlow {
    EvalFlow::Ok(Val::Int(w, mask_width(w, x)))
}

fn fixed_unsigned(w: IntWidth, a: i128) -> u128 {
    u128::try_from(mask_width(w, a)).unwrap_or_default()
}

fn fixed_from_unsigned(w: IntWidth, x: u128) -> EvalFlow {
    let mask = (1u128 << fixed_bits(w)) - 1;
    fixed_int(w, i128::try_from(x & mask).unwrap_or_default())
}

fn fixed_partial(w: IntWidth, checked: bool, r: Result<i128, &'static str>) -> EvalFlow {
    match (r, checked) {
        (Ok(x), false) => fixed_int(w, x),
        (Ok(x), true) => EvalFlow::Ok(Val::Some(Box::new(Val::Int(w, mask_width(w, x))))),
        (Err(_), true) => EvalFlow::Ok(Val::None),
        (Err(code), false) => EvalFlow::Refused(code.to_owned()),
    }
}

fn u256_partial(checked: bool, r: Result<KayoU256, &'static str>) -> EvalFlow {
    match (r, checked) {
        (Ok(x), false) => EvalFlow::Ok(Val::U256(x)),
        (Ok(x), true) => EvalFlow::Ok(Val::Some(Box::new(Val::U256(x)))),
        (Err(_), true) => EvalFlow::Ok(Val::None),
        (Err(code), false) => EvalFlow::Refused(code.to_owned()),
    }
}

fn shift_count(v: &Val) -> Option<u128> {
    match v {
        Val::Int(_, n) => u128::try_from(*n).ok(),
        Val::Z(n) => u128::try_from(i128::try_from(n.clone()).ok()?).ok(),
        Val::U256(u) => Some(u.to_u128().unwrap_or(u128::MAX)),
        _ => None,
    }
}

/// Evaluate a two's-complement fixed-width bit builtin (`clz`, `rotl`, `div_s`, `sext`, ...).
#[must_use]
pub fn eval_fixed_width_op(op: B, width: IntWidth, args: &[Val]) -> EvalFlow {
    if !width.supports_fixed_width_bits() {
        return EvalFlow::Refused("builtin-width-unsupported".to_owned());
    }
    if width == W::U256 {
        return eval_u256_fixed_width_op(op, args)
            .unwrap_or_else(|| EvalFlow::Refused("invalid-builtin-arguments".into()));
    }
    let bits = fixed_bits(width);
    let (lhs, rhs_val) = match args {
        [Val::Int(_, lhs)] => (*lhs, 0),
        [Val::Int(_, lhs), rhs] => {
            let Some(rhs_int) = shift_count(rhs) else {
                return EvalFlow::Refused("invalid-builtin-arguments".into());
            };
            (*lhs, i128::try_from(rhs_int).unwrap_or(i128::MAX))
        }
        _ => return EvalFlow::Refused("invalid-builtin-arguments".into()),
    };
    let ua = fixed_unsigned(width, lhs);
    let bits_i128 = i128::from(bits);
    let rot = |shift: i128| -> u32 { u32::try_from(shift.rem_euclid(bits_i128)).unwrap_or(0) };
    match op {
        B::IntClz(_) => fixed_int(width, i128::from(ua.leading_zeros() - (128 - bits))),
        B::IntCtz(_) => fixed_int(
            width,
            if ua == 0 {
                bits_i128
            } else {
                i128::from(ua.trailing_zeros())
            },
        ),
        B::IntPopcnt(_) => fixed_int(width, i128::from(ua.count_ones())),
        B::IntRotl(_) | B::IntRotr(_) => {
            let shift = rot(rhs_val);
            let shift = if matches!(op, B::IntRotr(_)) {
                (bits - shift) % bits
            } else {
                shift
            };
            fixed_from_unsigned(width, (ua << shift) | (ua >> (bits - shift)))
        }
        B::IntLtS(_) => EvalFlow::Ok(Val::Bool(
            fixed_signed(width, lhs) < fixed_signed(width, rhs_val),
        )),
        B::IntLeS(_) => EvalFlow::Ok(Val::Bool(
            fixed_signed(width, lhs) <= fixed_signed(width, rhs_val),
        )),
        B::IntGtS(_) => EvalFlow::Ok(Val::Bool(
            fixed_signed(width, lhs) > fixed_signed(width, rhs_val),
        )),
        B::IntGeS(_) => EvalFlow::Ok(Val::Bool(
            fixed_signed(width, lhs) >= fixed_signed(width, rhs_val),
        )),
        B::IntDivS(_) | B::IntCheckedDivS(_) => {
            let (sa, sb) = (fixed_signed(width, lhs), fixed_signed(width, rhs_val));
            let min = -(1i128 << (bits - 1));
            let res = if sb == 0 {
                Err("div-by-zero")
            } else if sa == min && sb == -1 {
                Err("signed-div-overflow")
            } else {
                Ok(sa / sb)
            };
            fixed_partial(width, matches!(op, B::IntCheckedDivS(_)), res)
        }
        B::IntRemS(_) | B::IntCheckedRemS(_) => {
            let (sa, sb) = (fixed_signed(width, lhs), fixed_signed(width, rhs_val));
            let res = if sb == 0 {
                Err("div-by-zero")
            } else {
                Ok(sa % sb)
            };
            fixed_partial(width, matches!(op, B::IntCheckedRemS(_)), res)
        }
        B::IntShrSMasked(_) => fixed_int(width, fixed_signed(width, lhs) >> rot(rhs_val)),
        B::IntShrSSat(_) => {
            let shift = u32::try_from(rhs_val.clamp(0, bits_i128 - 1)).unwrap_or(bits - 1);
            fixed_int(width, fixed_signed(width, lhs) >> shift)
        }
        B::IntSext(_) => match rhs_val {
            0 => EvalFlow::Refused("sext-zero-width".to_owned()),
            sext_bits if sext_bits >= bits_i128 => fixed_int(width, lhs),
            sext_bits => {
                let sext_bits = u32::try_from(sext_bits).unwrap_or(bits);
                let masked = ua & ((1u128 << sext_bits) - 1);
                let masked = i128::try_from(masked).unwrap_or_default();
                fixed_int(
                    width,
                    if masked >= 1i128 << (sext_bits - 1) {
                        masked - (1i128 << sext_bits)
                    } else {
                        masked
                    },
                )
            }
        },
        _ => EvalFlow::Refused("unknown-width-op".to_owned()),
    }
}

fn eval_u256_fixed_width_op(op: B, args: &[Val]) -> Option<EvalFlow> {
    let a = val_as_u256(args.first()?)?;
    let raw_b = args.get(1);
    let b = || raw_b.and_then(val_as_u256);
    let count = || raw_b.and_then(shift_count);
    let small = |c: u128| u32::try_from(c.min(u128::from(u32::MAX))).unwrap_or(u32::MAX);
    let int = |x: u32| EvalFlow::Ok(Val::U256(KayoU256::from_u64(u64::from(x))));
    Some(match op {
        B::IntClz(_) => int(a.leading_zeros()),
        B::IntCtz(_) => int(a.trailing_zeros()),
        B::IntPopcnt(_) => int(a.count_ones()),
        B::IntRotl(_) => EvalFlow::Ok(Val::U256(a.rotl(u32::try_from(b()?.0[0] % 256).ok()?))),
        B::IntRotr(_) => EvalFlow::Ok(Val::U256(a.rotr(u32::try_from(b()?.0[0] % 256).ok()?))),
        B::IntLtS(_) => EvalFlow::Ok(Val::Bool(a.slt(b()?))),
        B::IntLeS(_) => EvalFlow::Ok(Val::Bool(!b()?.slt(a))),
        B::IntGtS(_) => EvalFlow::Ok(Val::Bool(b()?.slt(a))),
        B::IntGeS(_) => EvalFlow::Ok(Val::Bool(!a.slt(b()?))),
        B::IntDivS(_) => u256_partial(false, a.sdiv_checked(b()?)),
        B::IntCheckedDivS(_) => u256_partial(true, a.sdiv_checked(b()?)),
        B::IntRemS(_) => u256_partial(false, a.srem_checked(b()?)),
        B::IntCheckedRemS(_) => u256_partial(true, a.srem_checked(b()?)),
        B::IntShrSMasked(_) => {
            EvalFlow::Ok(Val::U256(a.sar(u32::try_from(b()?.0[0] % 256).ok()?)))
        }
        B::IntShrSSat(_) => EvalFlow::Ok(Val::U256(a.sar(small(count()?).min(255)))),
        B::IntSext(_) => u256_partial(false, a.sext_from_bit(small(count()?))),
        _ => EvalFlow::Refused("unknown-width-op".to_owned()),
    })
}

const fn width_bounds(w: IntWidth) -> Option<(i128, i128)> {
    match w {
        IntWidth::U8 => Some((0, 255)),
        IntWidth::U16 => Some((0, 65_535)),
        IntWidth::U32 => Some((0, 4_294_967_295)),
        IntWidth::U64 => Some((0, 18_446_744_073_709_551_615)),
        IntWidth::I64 => Some((-9_223_372_036_854_775_808, 9_223_372_036_854_775_807)),
        IntWidth::U256 => Some((0, i128::MAX)),
        IntWidth::Int => None,
    }
}

pub use crate::lang::val::mask_width;

/// Check that `n` fits within the signed/unsigned bounds of integer width `w`.
#[must_use]
pub fn checked_int(w: IntWidth, n: i128) -> EvalFlow {
    if let Some((min, max)) = width_bounds(w) {
        if n < min {
            return EvalFlow::Refused("int-underflow".to_owned());
        }
        if n > max {
            return EvalFlow::Refused("int-overflow".to_owned());
        }
    }
    EvalFlow::Ok(Val::Int(w, n))
}

/// Checked width result of a host `i128` operation; the operand signs determine the direction on host overflow.
fn checked_host_int(w: IntWidth, n: Option<i128>, below_min: bool) -> EvalFlow {
    n.map_or_else(
        || {
            EvalFlow::Refused(
                (if below_min {
                    "int-underflow"
                } else {
                    "int-overflow"
                })
                .to_owned(),
            )
        },
        |n| checked_int(w, n),
    )
}

pub(super) fn checked_opt_int(w: IntWidth, n: Option<i128>) -> Val {
    let Some(val) = n else {
        return Val::None;
    };
    if let Some((min, max)) = width_bounds(w)
        && (val < min || val > max)
    {
        return Val::None;
    }
    Val::Some(Box::new(Val::Int(w, val)))
}

pub(super) fn saturate_int(w: IntWidth, n: i128) -> i128 {
    if let Some((min, max)) = width_bounds(w) {
        n.clamp(min, max)
    } else {
        n
    }
}

/// Coerce a runtime value to the representation expected by Core-IR type `ty`.
#[must_use]
pub fn coerce_type(ty: &TypeExpr, val: Val) -> Val {
    match (ty, val) {
        (TypeExpr::Int, Val::Int(_, n)) => Val::Z(n.into()),
        (TypeExpr::U256, Val::Z(n)) => Val::U256(KayoU256(n.words())),
        (
            TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64,
            Val::Z(n),
        ) => {
            let w = IntWidth::from_type(ty);
            Val::Int(w, mask_width(w, i128::from(n.low())))
        }
        (TypeExpr::U256, Val::Int(_, n)) => Val::U256(KayoU256::from_i128_mod(n)),
        (TypeExpr::U256, Val::U256(u)) => Val::U256(u),
        (TypeExpr::Int, Val::U256(u)) => Val::Z(kayo_native_rt::KayoInt::from_words(u.0)),
        (_, Val::U256(u))
            if matches!(
                ty,
                TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64
            ) =>
        {
            let w = IntWidth::from_type(ty);
            Val::Int(w, mask_width(w, i128::from(u.to_u64())))
        }
        (TypeExpr::Named(..), v @ Val::Int(..)) => v,
        (_, Val::Int(_, n)) => {
            let w = IntWidth::from_type(ty);
            Val::Int(w, mask_width(w, n))
        }
        (TypeExpr::Option(inner), Val::Some(v)) => Val::Some(Box::new(coerce_type(inner, *v))),
        (TypeExpr::Result(ok_t, _), Val::Ok(v)) => Val::Ok(Box::new(coerce_type(ok_t, *v))),
        (TypeExpr::Result(_, err_t), Val::Err(v)) => Val::Err(Box::new(coerce_type(err_t, *v))),
        (TypeExpr::Tuple(a, b, ..), Val::Tuple(v1, v2)) => {
            Val::Tuple(Box::new(coerce_type(a, *v1)), Box::new(coerce_type(b, *v2)))
        }
        (TypeExpr::List(inner), Val::List(vs)) => {
            let tag = FixedIntTag::from_type(inner);
            if matches!(**inner, TypeExpr::Named(..)) || tag.is_some_and(|t| vs.is_coerced_to(t)) {
                return Val::List(vs);
            }
            let coerced = vs.into_iter().map(|v| coerce_type(inner, v)).collect();
            Val::List(ListVal::from_coerced(coerced, tag))
        }
        (_, other) => other,
    }
}

/// Convert an optional arbitrary-precision integer division result into an `EvalFlow`.
#[must_use]
pub fn z_result(n: Option<kayo_native_rt::KayoInt>) -> EvalFlow {
    n.map_or_else(
        || EvalFlow::Refused("div-by-zero".into()),
        |v| EvalFlow::Ok(Val::Z(v)),
    )
}
/// Apply a Core-IR binary operator to two evaluated values.
#[must_use]
#[expect(clippy::too_many_lines, reason = "exhaustive binary operator dispatch")]
pub fn apply_binop(op: BinOp, v1: Val, v2: Val) -> EvalFlow {
    if matches!(v1, Val::U256(_)) || matches!(v2, Val::U256(_)) {
        return apply_u256_binop(op, &v1, &v2);
    }
    match (op, v1, v2) {
        (op, Val::F32(a), Val::F32(b)) => EvalFlow::Ok(match op {
            BinOp::Add => Val::F32(a.ieee_add(b)),
            BinOp::Sub => Val::F32(a.ieee_sub(b)),
            BinOp::Mul => Val::F32(a.ieee_mul(b)),
            BinOp::Div => Val::F32(a.ieee_div(b)),
            BinOp::Rem => Val::F32(a.ieee_rem(b)),
            BinOp::Lt => Val::Bool(a < b),
            BinOp::Le => Val::Bool(a <= b),
            BinOp::Gt => Val::Bool(a > b),
            BinOp::Ge => Val::Bool(a >= b),
            BinOp::Eq => Val::Bool(a == b),
            BinOp::Ne => Val::Bool(a != b),
            _ => return EvalFlow::Refused("type-mismatch-binop".into()),
        }),
        (op, Val::F64(a), Val::F64(b)) => EvalFlow::Ok(match op {
            BinOp::Add => Val::F64(a.ieee_add(b)),
            BinOp::Sub => Val::F64(a.ieee_sub(b)),
            BinOp::Mul => Val::F64(a.ieee_mul(b)),
            BinOp::Div => Val::F64(a.ieee_div(b)),
            BinOp::Rem => Val::F64(a.ieee_rem(b)),
            BinOp::Lt => Val::Bool(a < b),
            BinOp::Le => Val::Bool(a <= b),
            BinOp::Gt => Val::Bool(a > b),
            BinOp::Ge => Val::Bool(a >= b),
            BinOp::Eq => Val::Bool(a == b),
            BinOp::Ne => Val::Bool(a != b),
            _ => return EvalFlow::Refused("type-mismatch-binop".into()),
        }),
        (op, Val::Z(a), Val::Z(b)) => EvalFlow::Ok(match op {
            BinOp::Add => Val::Z(a + b),
            BinOp::Sub => Val::Z(a - b),
            BinOp::Mul => Val::Z(a * b),
            BinOp::Div => return z_result(a.checked_div_euclid(b)),
            BinOp::Rem => return z_result(a.checked_rem_euclid(b)),
            BinOp::Lt => Val::Bool(a < b),
            BinOp::Gt => Val::Bool(a > b),
            BinOp::Le => Val::Bool(a <= b),
            BinOp::Ge => Val::Bool(a >= b),
            BinOp::Eq => Val::Bool(a == b),
            BinOp::Ne => Val::Bool(a != b),
            _ => return EvalFlow::Refused("type-mismatch-binop".into()),
        }),
        (BinOp::Add, Val::Int(w1, a), Val::Int(w2, b)) => {
            checked_host_int(w1.binary(w2), a.checked_add(b), b < 0)
        }
        (BinOp::Sub, Val::Int(w1, a), Val::Int(w2, b)) => {
            checked_host_int(w1.binary(w2), a.checked_sub(b), b > 0)
        }
        (BinOp::Mul, Val::Int(w1, a), Val::Int(w2, b)) => {
            checked_host_int(w1.binary(w2), a.checked_mul(b), (a < 0) != (b < 0))
        }
        (BinOp::Div, Val::Int(w1, a), Val::Int(w2, b)) => {
            let w = w1.binary(w2);
            if b == 0 {
                EvalFlow::Refused("div-by-zero".to_owned())
            } else {
                checked_host_int(w, a.checked_div_euclid(b), false)
            }
        }
        (BinOp::Rem, Val::Int(w1, a), Val::Int(w2, b)) => {
            let w = w1.binary(w2);
            if b == 0 {
                EvalFlow::Refused("div-by-zero".to_owned())
            } else {
                checked_int(w, a.wrapping_rem_euclid(b))
            }
        }
        (BinOp::BitAnd, Val::Int(w1, a), Val::Int(w2, b)) => {
            let w = w1.binary(w2);
            EvalFlow::Ok(Val::Int(w, mask_width(w, a & b)))
        }
        (BinOp::BitOr, Val::Int(w1, a), Val::Int(w2, b)) => {
            let w = w1.binary(w2);
            EvalFlow::Ok(Val::Int(w, mask_width(w, a | b)))
        }
        (BinOp::BitXor, Val::Int(w1, a), Val::Int(w2, b)) => {
            let w = w1.binary(w2);
            EvalFlow::Ok(Val::Int(w, mask_width(w, a ^ b)))
        }
        (BinOp::Shl, Val::Int(w1, a), Val::Int(_, b)) => {
            let sh = u32::try_from(b.clamp(0, 64)).unwrap_or(64);
            EvalFlow::Ok(Val::Int(w1, mask_width(w1, a.wrapping_shl(sh))))
        }
        (BinOp::Shr, Val::Int(w1, a), Val::Int(_, b)) => {
            let sh = u32::try_from(b.clamp(0, 64)).unwrap_or(64);
            EvalFlow::Ok(Val::Int(w1, mask_width(w1, a.wrapping_shr(sh))))
        }
        (BinOp::Concat, Val::List(mut a), Val::List(b)) => {
            if let Some(over) = concat_over_cap(a.len(), b.len(), MAX_LIST_ALLOC) {
                return over;
            }
            a.concat_val(&b);
            EvalFlow::Ok(Val::List(a))
        }
        (BinOp::Concat, Val::Bytes(mut a), Val::Bytes(b)) => {
            if let Some(over) = concat_over_cap(a.len(), b.len(), MAX_BYTES_ALLOC) {
                return over;
            }
            Arc::make_mut(&mut a).extend_from_slice(&b);
            EvalFlow::Ok(Val::Bytes(a))
        }
        (BinOp::Concat, Val::Str(mut a), Val::Str(b)) => {
            if let Some(over) = concat_over_cap(a.len(), b.len(), MAX_BYTES_ALLOC) {
                return over;
            }
            Arc::make_mut(&mut a).push_str(&b);
            EvalFlow::Ok(Val::Str(a))
        }
        (BinOp::Eq, a, b) => EvalFlow::Ok(Val::Bool(val_eq(&a, &b))),
        (BinOp::Ne, a, b) => EvalFlow::Ok(Val::Bool(!val_eq(&a, &b))),
        (BinOp::Lt, Val::Int(_, a), Val::Int(_, b)) => EvalFlow::Ok(Val::Bool(a < b)),
        (BinOp::Le, Val::Int(_, a), Val::Int(_, b)) => EvalFlow::Ok(Val::Bool(a <= b)),
        (BinOp::Gt, Val::Int(_, a), Val::Int(_, b)) => EvalFlow::Ok(Val::Bool(a > b)),
        (BinOp::Ge, Val::Int(_, a), Val::Int(_, b)) => EvalFlow::Ok(Val::Bool(a >= b)),
        _ => EvalFlow::Refused("type-mismatch-binop".to_owned()),
    }
}

pub(super) fn apply_u256_binop(op: BinOp, v1: &Val, v2: &Val) -> EvalFlow {
    match op {
        BinOp::Eq => return EvalFlow::Ok(Val::Bool(val_eq(v1, v2))),
        BinOp::Ne => return EvalFlow::Ok(Val::Bool(!val_eq(v1, v2))),
        _ => {}
    }
    let (Some(a), Some(b)) = (val_as_u256(v1), val_as_u256(v2)) else {
        return EvalFlow::Refused("type-mismatch-binop".to_owned());
    };
    match op {
        BinOp::Add => a.checked_add(b).map_or_else(
            || EvalFlow::Refused("int-overflow".to_owned()),
            |v| EvalFlow::Ok(Val::U256(v)),
        ),
        BinOp::Sub => a.checked_sub(b).map_or_else(
            || EvalFlow::Refused("int-underflow".to_owned()),
            |v| EvalFlow::Ok(Val::U256(v)),
        ),
        BinOp::Mul => a.checked_mul(b).map_or_else(
            || EvalFlow::Refused("int-overflow".to_owned()),
            |v| EvalFlow::Ok(Val::U256(v)),
        ),
        BinOp::Div => a.checked_div(b).map_or_else(
            || EvalFlow::Refused("div-by-zero".to_owned()),
            |v| EvalFlow::Ok(Val::U256(v)),
        ),
        BinOp::Rem => a.checked_rem(b).map_or_else(
            || EvalFlow::Refused("div-by-zero".to_owned()),
            |v| EvalFlow::Ok(Val::U256(v)),
        ),
        BinOp::BitAnd => EvalFlow::Ok(Val::U256(a.bitand(b))),
        BinOp::BitOr => EvalFlow::Ok(Val::U256(a.bitor(b))),
        BinOp::BitXor => EvalFlow::Ok(Val::U256(a.bitxor(b))),
        BinOp::Shl => {
            let sh = b
                .to_u128()
                .and_then(|x| u32::try_from(x).ok())
                .unwrap_or(256);
            EvalFlow::Ok(Val::U256(a.shl(sh)))
        }
        BinOp::Shr => {
            let sh = b
                .to_u128()
                .and_then(|x| u32::try_from(x).ok())
                .unwrap_or(256);
            EvalFlow::Ok(Val::U256(a.shr(sh)))
        }
        BinOp::Lt => EvalFlow::Ok(Val::Bool(a < b)),
        BinOp::Le => EvalFlow::Ok(Val::Bool(a <= b)),
        BinOp::Gt => EvalFlow::Ok(Val::Bool(a > b)),
        BinOp::Ge => EvalFlow::Ok(Val::Bool(a >= b)),
        _ => EvalFlow::Refused("type-mismatch-binop".to_owned()),
    }
}

/// Structural equality on runtime values.
#[must_use]
pub fn val_eq(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::Z(x), Val::Z(y)) => x == y,
        (Val::Int(left, x), Val::Int(right, y)) => left == right && x == y,
        (Val::U256(x), Val::U256(y)) => x == y,
        (Val::F32(x), Val::F32(y)) => x == y,
        (Val::F64(x), Val::F64(y)) => x == y,
        (Val::Map(xs), Val::Map(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .all(|(k, x)| ys.get(k).is_some_and(|y| val_eq(x, y)))
        }
        (Val::Set(xs), Val::Set(ys)) => xs.len() == ys.len() && xs.iter().all(|x| ys.contains(x)),
        (Val::Bytes(x), Val::Bytes(y)) => x == y,
        (Val::Tuple(a1, a2), Val::Tuple(b1, b2)) => val_eq(a1, b1) && val_eq(a2, b2),
        (Val::Some(x), Val::Some(y)) | (Val::Ok(x), Val::Ok(y)) | (Val::Err(x), Val::Err(y)) => {
            val_eq(x, y)
        }
        (Val::List(xs), Val::List(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| val_eq(x, y))
        }
        (Val::Ctor(cv), Val::Ctor(cv2)) => {
            let CtorVal { enum_name: e1, variant: v1, args: a1 } = &**cv;
            let CtorVal { enum_name: e2, variant: v2, args: a2 } = &**cv2;
            e1 == e2
                && v1 == v2
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| val_eq(x, y))
        }
        (Val::CtorStruct(csv), Val::CtorStruct(csv2)) => {
            let CtorStructVal { enum_name: e1, variant: v1, fields: m1 } = &**csv;
            let CtorStructVal { enum_name: e2, variant: v2, fields: m2 } = &**csv2;
            e1 == e2
                && v1 == v2
                && m1.len() == m2.len()
                && m1
                    .iter()
                    .all(|(k, x)| m2.get(k).is_some_and(|y| val_eq(x, y)))
        }
        (Val::Struct(sv), Val::Struct(sv2)) => {
            let StructVal { name: s1, fields: m1 } = &**sv;
            let StructVal { name: s2, fields: m2 } = &**sv2;
            s1 == s2
                && m1.len() == m2.len()
                && m1
                    .iter()
                    .all(|(k, x)| m2.get(k).is_some_and(|y| val_eq(x, y)))
        }
        _ => a == b,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BYTES_ALLOC_LIMIT_REASON, MAX_BYTES_ALLOC, MAX_LIST_ALLOC, apply_binop, concat_over_cap,
        coerce_type, eval_builtin_owned, eval_builtin_qual, eval_bytes_qual, eval_collection_qual,
        eval_str_and_num_qual,
    };
    use crate::lang::core_ir::{BinOp, BuiltinOp as B, IntWidth, TypeExpr};
    use crate::lang::u256::KayoU256;
    use crate::lang::val::{EvalFlow, FixedIntTag, ListVal, Val};
    use kayo_native_rt::KayoInt;
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::Arc;

    fn is_alloc_limit(flow: Option<&EvalFlow>) -> bool {
        matches!(flow, Some(EvalFlow::Incomplete(r)) if r == BYTES_ALLOC_LIMIT_REASON)
    }

    #[test]
    fn concat_cap_is_checked_before_allocating() {
        assert!(concat_over_cap(MAX_LIST_ALLOC - 1, 1, MAX_LIST_ALLOC).is_none());
        assert!(is_alloc_limit(concat_over_cap(MAX_LIST_ALLOC, 1, MAX_LIST_ALLOC).as_ref()));
        assert!(is_alloc_limit(concat_over_cap(usize::MAX, 1, usize::MAX).as_ref()));
    }

    #[test]
    fn str_and_bytes_concat_over_the_cap_fail_closed() {
        let half = MAX_BYTES_ALLOC / 2 + 1;
        let s = "x".repeat(half);
        let bs = Val::Bytes(Arc::new(vec![0; half]));
        assert!(is_alloc_limit(Some(&apply_binop(
            BinOp::Concat,
            Val::str(s.clone()),
            Val::str(s.clone()),
        ))));
        assert!(is_alloc_limit(
            eval_str_and_num_qual(B::StrConcat, &[Val::str(s.clone()), Val::str(s)]).as_ref()
        ));
        assert!(is_alloc_limit(Some(&apply_binop(
            BinOp::Concat,
            bs.clone(),
            bs.clone(),
        ))));
        assert!(is_alloc_limit(
            eval_bytes_qual(B::BytesConcat, &[bs.clone(), bs]).as_ref()
        ));
    }

    #[test]
    fn concat_within_the_cap_is_unchanged() {
        assert!(matches!(
            apply_binop(BinOp::Concat, Val::str("ab"), Val::str("cd")),
            EvalFlow::Ok(Val::Str(ref s)) if **s == "abcd"
        ));
        let ab = Val::Bytes(Arc::new(vec![1, 2]));
        assert!(matches!(
            eval_bytes_qual(B::BytesConcat, &[ab.clone(), ab]),
            Some(EvalFlow::Ok(Val::Bytes(ref b))) if b.as_slice() == [1, 2, 1, 2]
        ));
    }

    fn list_ty(inner: TypeExpr) -> TypeExpr {
        TypeExpr::List(Box::new(inner))
    }

    fn list(v: Val) -> ListVal {
        let Val::List(xs) = v else {
            panic!("expected a list: {v:?}");
        };
        xs
    }

    fn u8s(ns: &[i128]) -> ListVal {
        let vals: Vec<Val> = ns.iter().map(|n| Val::Int(IntWidth::U8, *n)).collect();
        list(coerce_type(&list_ty(TypeExpr::U8), Val::List(vals.into())))
    }

    #[test]
    fn coercing_a_tagged_list_shares_its_buffer() {
        let xs = u8s(&[1, 2]);
        assert_eq!(xs.fixed_tag(), Some(FixedIntTag::U8));
        let again = list(coerce_type(&list_ty(TypeExpr::U8), Val::List(xs.clone())));
        assert_eq!(again.as_ptr(), xs.as_ptr());
        let masked = u8s(&[257, -1]);
        assert_eq!(masked, u8s(&[1, 255]));
        assert_eq!(masked.fixed_tag(), Some(FixedIntTag::U8));
    }

    #[test]
    fn a_tag_never_suppresses_a_coercion_that_changes_elements() {
        let xs = u8s(&[1, 200]);
        let to = |ty: TypeExpr| list(coerce_type(&list_ty(ty), Val::List(xs.clone())));
        assert_eq!(to(TypeExpr::Int).to_vec(), [Val::Z(1_i128.into()), Val::Z(200_i128.into())]);
        assert_eq!(
            to(TypeExpr::U256).to_vec(),
            [1, 200].map(|n| Val::U256(KayoU256::from_u64(n)))
        );
        let wide = to(TypeExpr::U16);
        assert_eq!(wide.to_vec(), [1, 200].map(|n| Val::Int(IntWidth::U16, n)));
        assert_eq!(wide.fixed_tag(), Some(FixedIntTag::U16));
        assert_eq!(to(TypeExpr::Int).fixed_tag(), None);
        assert_eq!(to(TypeExpr::U256).fixed_tag(), None);
        let odd: ListVal = vec![Val::Int(IntWidth::U8, 1), Val::Unit].into();
        assert_eq!(
            list(coerce_type(&list_ty(TypeExpr::U8), Val::List(odd))).fixed_tag(),
            None
        );
    }

    #[test]
    fn nested_lists_are_walked_and_named_elements_are_not() {
        let nested: ListVal = vec![Val::List(vec![Val::Int(IntWidth::Int, 300)].into())].into();
        let got = list(coerce_type(
            &list_ty(list_ty(TypeExpr::U8)),
            Val::List(nested.clone()),
        ));
        assert_eq!(got.to_vec(), [Val::List(u8s(&[44]))]);
        assert_eq!(got.fixed_tag(), None);
        let named = list_ty(TypeExpr::Named("T".into(), Vec::new()));
        let same = list(coerce_type(&named, Val::List(nested.clone())));
        assert_eq!(same.as_ptr(), nested.as_ptr());
    }

    #[test]
    fn set_insert_mutates_a_unique_set_in_place_and_copies_a_shared_one() {
        let program = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("spec");
        let int = |n| Val::Int(IntWidth::U8, n);
        let insert = |s: Arc<BTreeSet<Val>>, v: Val| {
            match eval_builtin_owned(B::SetInsert, vec![Val::Set(s), v], &program) {
                EvalFlow::Ok(Val::Set(s)) => s,
                _ => panic!("builtin refused"),
            }
        };
        let base = Arc::new(BTreeSet::from([int(1)]));
        let addr = Arc::as_ptr(&base);
        let grown = insert(base, int(2));
        assert_eq!(Arc::as_ptr(&grown), addr);
        assert_eq!(*grown, BTreeSet::from([int(1), int(2)]));
        let copied = insert(Arc::clone(&grown), int(3));
        assert!(!Arc::ptr_eq(&copied, &grown));
        assert_eq!(grown.len(), 2);
        assert_eq!(copied.len(), 3);
        assert!(Arc::ptr_eq(&insert(Arc::clone(&grown), int(1)), &grown));
        let borrowed = eval_builtin_qual(B::SetInsert, &[Val::Set(grown), int(3)], &program);
        assert!(matches!(borrowed, EvalFlow::Ok(Val::Set(s)) if s == copied));
    }

    #[test]
    fn map_insert_mutates_unique_in_place_and_matches_eval_collection_qual() {
        let program = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("spec");
        let int = |n| Val::Int(IntWidth::U8, n);
        let owned_insert = |m: Arc<BTreeMap<Val, Val>>, k: Val, v: Val| {
            match eval_builtin_owned(B::MapInsert, vec![Val::Map(m), k, v], &program) {
                EvalFlow::Ok(Val::Map(m)) => m,
                _ => panic!("expected Ok(Map)"),
            }
        };
        let borrowed_insert = |m: &Arc<BTreeMap<Val, Val>>, k: Val, v: Val| {
            match eval_collection_qual(B::MapInsert, &[Val::Map(Arc::clone(m)), k, v], &program) {
                Some(EvalFlow::Ok(Val::Map(m))) => m,
                _ => panic!("expected Some(Ok(Map))"),
            }
        };

        let base = Arc::new(BTreeMap::from([(int(1), int(10))]));
        let addr = Arc::as_ptr(&base);
        let expected_new = borrowed_insert(&base, int(2), int(20));
        let grown = owned_insert(base, int(2), int(20));
        assert_eq!(Arc::as_ptr(&grown), addr);
        assert_eq!(grown, expected_new);

        let expected_overwrite = borrowed_insert(&grown, int(1), int(99));
        let overwritten = owned_insert(grown, int(1), int(99));
        assert_eq!(Arc::as_ptr(&overwritten), addr);
        assert_eq!(overwritten, expected_overwrite);

        let shared = Arc::clone(&overwritten);
        let expected_shared = borrowed_insert(&overwritten, int(3), int(30));
        let copied = owned_insert(Arc::clone(&overwritten), int(3), int(30));
        assert!(!Arc::ptr_eq(&copied, &overwritten));
        assert_eq!(copied, expected_shared);
        assert_eq!(overwritten, shared);
        assert!(!overwritten.contains_key(&int(3)));
    }

    #[test]
    fn map_remove_mutates_unique_in_place_and_matches_eval_collection_qual() {
        let program = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("spec");
        let int = |n| Val::Int(IntWidth::U8, n);
        let owned_remove = |m: Arc<BTreeMap<Val, Val>>, k: Val| {
            match eval_builtin_owned(B::MapRemove, vec![Val::Map(m), k], &program) {
                EvalFlow::Ok(Val::Map(m)) => m,
                _ => panic!("expected Ok(Map)"),
            }
        };
        let borrowed_remove = |m: &Arc<BTreeMap<Val, Val>>, k: Val| {
            match eval_collection_qual(B::MapRemove, &[Val::Map(Arc::clone(m)), k], &program) {
                Some(EvalFlow::Ok(Val::Map(m))) => m,
                _ => panic!("expected Some(Ok(Map))"),
            }
        };

        let base = Arc::new(BTreeMap::from([(int(1), int(10)), (int(2), int(20))]));
        let addr = Arc::as_ptr(&base);
        let expected_missing = borrowed_remove(&base, int(9));
        let unchanged = owned_remove(base, int(9));
        assert_eq!(Arc::as_ptr(&unchanged), addr);
        assert_eq!(unchanged, expected_missing);

        let expected_removed = borrowed_remove(&unchanged, int(1));
        let shrunk = owned_remove(unchanged, int(1));
        assert_eq!(Arc::as_ptr(&shrunk), addr);
        assert_eq!(shrunk, expected_removed);

        let shared_missing = owned_remove(Arc::clone(&shrunk), int(9));
        assert!(Arc::ptr_eq(&shared_missing, &shrunk));

        let expected_cow = borrowed_remove(&shrunk, int(2));
        let copied = owned_remove(Arc::clone(&shrunk), int(2));
        assert!(!Arc::ptr_eq(&copied, &shrunk));
        assert_eq!(copied, expected_cow);
        assert_eq!(shrunk.get(&int(2)), Some(&int(20)));
        assert!(copied.is_empty());
    }

    #[test]
    fn list_builtins_maintain_the_tag_in_owned_and_borrowed_forms() {
        let program = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("spec");
        let run = |op: B, args: Vec<Val>| {
            let ok = |flow| match flow {
                EvalFlow::Ok(v) => list(v),
                _ => panic!("builtin refused"),
            };
            let borrowed = ok(eval_builtin_qual(op, &args, &program));
            let owned = ok(eval_builtin_owned(op, args, &program));
            assert_eq!(owned, borrowed);
            assert_eq!(owned.fixed_tag(), borrowed.fixed_tag());
            owned
        };
        let xs = || Val::List(u8s(&[1, 2]));
        let u8_tag = Some(FixedIntTag::U8);
        let push = |v| run(B::ListPush, vec![xs(), v]).fixed_tag();
        assert_eq!(push(Val::Int(IntWidth::U8, 3)), u8_tag);
        assert_eq!(push(Val::Int(IntWidth::U16, 3)), None);
        assert_eq!(run(B::ListConcat, vec![xs(), xs()]).fixed_tag(), u8_tag);
        assert_eq!(
            run(B::ListConcat, vec![xs(), Val::List(vec![Val::Unit].into())]).fixed_tag(),
            None
        );
        let one = || Val::Int(IntWidth::U64, 1);
        assert_eq!(run(B::ListDrop, vec![xs(), one()]).fixed_tag(), u8_tag);
        assert_eq!(run(B::ListTake, vec![xs(), one()]).fixed_tag(), u8_tag);
        assert_eq!(run(B::ListSet, vec![xs(), one(), Val::Unit]).fixed_tag(), None);
        assert!(matches!(
            apply_binop(BinOp::Concat, xs(), xs()),
            EvalFlow::Ok(Val::List(ref l)) if l.fixed_tag() == u8_tag && *l == u8s(&[1, 2, 1, 2])
        ));
    }

    #[test]
    fn list_set_keeps_a_matching_tag_and_clears_it_on_mismatch() {
        let program = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("spec");
        let byte = |n| Val::Int(IntWidth::U8, n);
        let tag = Some(FixedIntTag::U8);
        let base = ListVal::from_coerced(vec![byte(1), byte(2), byte(3)], tag);
        for (val, want) in [
            (byte(9), tag),
            (byte(256), None),
            (Val::Int(IntWidth::U16, 9), None),
            (Val::Unit, None),
        ] {
            let args = |list| vec![Val::List(list), Val::Int(IntWidth::U64, 1), val.clone()];
            let unique = ListVal::from_coerced(base.to_vec(), tag);
            for flow in [
                eval_builtin_owned(B::ListSet, args(unique), &program),
                eval_builtin_owned(B::ListSet, args(base.clone()), &program),
                eval_builtin_qual(B::ListSet, &args(base.clone()), &program),
            ] {
                let EvalFlow::Ok(Val::List(out)) = flow else {
                    panic!("List::set did not return a list");
                };
                assert_eq!(out.to_vec(), [byte(1), val.clone(), byte(3)]);
                assert_eq!(out.fixed_tag(), want);
            }
        }
        assert_eq!(base.to_vec(), [byte(1), byte(2), byte(3)]);
        assert_eq!(base.fixed_tag(), tag);
    }

    fn zeros(n: Val) -> Option<EvalFlow> {
        eval_bytes_qual(B::BytesZeros, &[n])
    }

    #[test]
    fn bytes_zeros_over_budget_is_incomplete_without_allocating() {
        for n in [
            Val::Int(IntWidth::U64, 1 << 40),
            Val::Int(IntWidth::U64, i128::from(u64::MAX)),
            Val::Int(IntWidth::U64, i128::try_from(MAX_BYTES_ALLOC).expect("fits") + 1),
            Val::Z(KayoInt::from_i128(1 << 40)),
        ] {
            assert!(
                matches!(zeros(n), Some(EvalFlow::Incomplete(ref r)) if r == BYTES_ALLOC_LIMIT_REASON)
            );
        }
    }

    #[test]
    fn bytes_zeros_within_budget_and_invalid_lengths_keep_their_outcomes() {
        assert!(matches!(
            zeros(Val::Int(IntWidth::U64, 3)),
            Some(EvalFlow::Ok(Val::Bytes(ref b))) if b.as_slice() == [0, 0, 0]
        ));
        let at_cap = i128::try_from(MAX_BYTES_ALLOC).expect("fits");
        assert!(matches!(
            zeros(Val::Int(IntWidth::U64, at_cap)),
            Some(EvalFlow::Ok(Val::Bytes(ref b))) if b.len() == MAX_BYTES_ALLOC
        ));
        assert!(zeros(Val::Int(IntWidth::I64, -1)).is_none());
        assert!(zeros(Val::Bool(true)).is_none());
    }
}
