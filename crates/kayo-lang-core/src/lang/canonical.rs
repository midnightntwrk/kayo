#![forbid(unsafe_code)]
//! Canonical `kayo-val/1` value rendering shared by every execution leg and the browser facade.

use crate::lang::core_ir::{CoreProgram, IntWidth};
use crate::lang::val::{Val, ordered_entries, ordered_set_elements};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Normative single byte-specified canonical string escaper shared across all execution legs.
///
/// Escapes `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, and ASCII control characters (`0x01..=0x1f`, `0x7f`)
/// as lowercase `\xHH`; emits printable ASCII and valid UTF-8 scalar values verbatim.
#[must_use]
pub fn escape_canonical_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

/// Render a [`Val`] into canonical `kayo-val/1` text (erasing integer width tags).
#[must_use]
pub fn canonicalize_val(val: &Val) -> String {
    canonicalize_val_for(val, None)
}

/// Render a [`Val`] into canonical `kayo-val/1` text using declaration-order key/element
/// ordering for `Map` and `Set` whenever `program` is provided.
#[must_use]
pub fn canonicalize_val_for(val: &Val, program: Option<&CoreProgram>) -> String {
    match val {
        Val::Unit => "unit".to_owned(),
        Val::Z(n) => format!("int({n})"),
        Val::Int(_, n) => format!("int({n})"),
        Val::U256(u) => format!("int({})", u.to_dec_string()),
        Val::F32(f) => format!("f32(0x{:08x})", f.to_bits()),
        Val::F64(f) => format!("f64(0x{:016x})", f.to_bits()),
        Val::Bytes(bs) => {
            let parts: Vec<String> = bs.iter().map(u8::to_string).collect();
            format!("bytes([{}])", parts.join(", "))
        }
        Val::Bool(b) => format!("bool({b})"),
        Val::Str(s) => format!("str(\"{}\")", escape_canonical_str(s)),
        Val::Some(v) => format!("some({})", canonicalize_val_for(v, program)),
        Val::None => "none".to_owned(),
        Val::Ok(v) => format!("ok({})", canonicalize_val_for(v, program)),
        Val::Err(v) => format!("err({})", canonicalize_val_for(v, program)),
        Val::Tuple(a, b) => format!(
            "tuple({}, {})",
            canonicalize_val_for(a, program),
            canonicalize_val_for(b, program)
        ),
        Val::List(xs) => {
            let parts: Vec<String> = xs
                .iter()
                .map(|x| canonicalize_val_for(x, program))
                .collect();
            format!("list([{}])", parts.join(", "))
        }
        Val::Map(entries) => {
            let ordered: Vec<(&Val, &Val)> = match program {
                Some(p) => ordered_entries(entries, p),
                None => entries.iter().collect(),
            };
            let parts: Vec<String> = ordered
                .into_iter()
                .map(|(k, v)| {
                    format!(
                        "{} => {}",
                        canonicalize_val_for(k, program),
                        canonicalize_val_for(v, program)
                    )
                })
                .collect();
            format!("map({{{}}})", parts.join(", "))
        }
        Val::Set(xs) => {
            let ordered: Vec<&Val> = match program {
                Some(p) => ordered_set_elements(xs, p),
                None => xs.iter().collect(),
            };
            let parts: Vec<String> = ordered
                .into_iter()
                .map(|x| canonicalize_val_for(x, program))
                .collect();
            format!("set({{{}}})", parts.join(", "))
        }
        Val::Struct(name, fields) => {
            format!("struct({name}{{{}}})", canonicalize_fields_for(fields, program))
        }
        Val::Ctor(e, v, args) => {
            if args.is_empty() {
                format!("ctor({e}::{v})")
            } else {
                let parts: Vec<String> = args
                    .iter()
                    .map(|x| canonicalize_val_for(x, program))
                    .collect();
                format!("ctor({e}::{v}({}))", parts.join(", "))
            }
        }
        Val::CtorStruct(e, v, fields) => {
            format!(
                "ctor_struct({e}::{v}{{{}}})",
                canonicalize_fields_for(fields, program)
            )
        }
        Val::Step {
            machine,
            tapes,
            state,
            event,
        } => format!(
            "step({machine}, state={}, tapes={{{}}}, event={})",
            canonicalize_val_for(state, program),
            canonicalize_fields_for(tapes, program),
            canonicalize_val_for(event, program)
        ),
    }
}

fn canonicalize_fields_for(fields: &BTreeMap<String, Val>, program: Option<&CoreProgram>) -> String {
    fields
        .iter()
        .map(|(k, v)| format!("{k}: {}", canonicalize_val_for(v, program)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Render a [`Val`] into width-preserving canonical text (`u8(...)`, `u16(...)`, `u32(...)`,
/// `u64(...)`, `i64(...)`, `u256(...)`, `int(...)` for unbounded `Int`) so integer-width
/// disagreements cannot hide behind width-erased `kayo-val/1`.
#[must_use]
pub fn canonicalize_val_typed(val: &Val) -> String {
    match val {
        Val::Unit => "unit".to_owned(),
        Val::Z(n) => format!("int({n})"),
        Val::Int(w, n) => {
            let tag = match w {
                IntWidth::U8 => "u8",
                IntWidth::U16 => "u16",
                IntWidth::U32 => "u32",
                IntWidth::U64 => "u64",
                IntWidth::I64 => "i64",
                IntWidth::U256 => "u256",
                IntWidth::Int => "int",
            };
            format!("{tag}({n})")
        }
        Val::U256(u) => format!("u256({})", u.to_dec_string()),
        Val::F32(f) => format!("f32(0x{:08x})", f.to_bits()),
        Val::F64(f) => format!("f64(0x{:016x})", f.to_bits()),
        Val::Bytes(bs) => {
            let parts: Vec<String> = bs.iter().map(u8::to_string).collect();
            format!("bytes([{}])", parts.join(", "))
        }
        Val::Bool(b) => format!("bool({b})"),
        Val::Str(s) => format!("str(\"{}\")", escape_canonical_str(s)),
        Val::Some(v) => format!("some({})", canonicalize_val_typed(v)),
        Val::None => "none".to_owned(),
        Val::Ok(v) => format!("ok({})", canonicalize_val_typed(v)),
        Val::Err(v) => format!("err({})", canonicalize_val_typed(v)),
        Val::Tuple(a, b) => format!(
            "tuple({}, {})",
            canonicalize_val_typed(a),
            canonicalize_val_typed(b)
        ),
        Val::List(xs) => {
            let parts: Vec<String> = xs.iter().map(canonicalize_val_typed).collect();
            format!("list([{}])", parts.join(", "))
        }
        Val::Map(entries) => {
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{} => {}",
                        canonicalize_val_typed(k),
                        canonicalize_val_typed(v)
                    )
                })
                .collect();
            format!("map({{{}}})", parts.join(", "))
        }
        Val::Set(xs) => {
            let parts: Vec<String> = xs.iter().map(canonicalize_val_typed).collect();
            format!("set({{{}}})", parts.join(", "))
        }
        Val::Struct(name, fields) => {
            let rendered = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", canonicalize_val_typed(v)))
                .collect::<Vec<_>>()
                .join(", ");
            format!("struct({name}{{{rendered}}})")
        }
        Val::Ctor(e, v, args) => {
            if args.is_empty() {
                format!("ctor({e}::{v})")
            } else {
                let parts: Vec<String> = args.iter().map(canonicalize_val_typed).collect();
                format!("ctor({e}::{v}({}))", parts.join(", "))
            }
        }
        Val::CtorStruct(e, v, fields) => {
            let rendered = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", canonicalize_val_typed(v)))
                .collect::<Vec<_>>()
                .join(", ");
            format!("ctor_struct({e}::{v}{{{rendered}}})")
        }
        Val::Step {
            machine,
            tapes,
            state,
            event,
        } => {
            let rendered = tapes
                .iter()
                .map(|(k, v)| format!("{k}: {}", canonicalize_val_typed(v)))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "step({machine}, state={}, tapes={{{rendered}}}, event={})",
                canonicalize_val_typed(state),
                canonicalize_val_typed(event)
            )
        }
    }
}
