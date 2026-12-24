#![forbid(unsafe_code)]
//! Canonical `kayo-val/1` value rendering shared by every execution leg and the browser facade.
//!
//! Rendering writes into one buffer with an explicit work stack, so it is linear in the output
//! size and uses constant host stack for arbitrarily deep values.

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
    escape_canonical_into(&mut out, s);
    out
}

fn escape_canonical_into(out: &mut String, s: &str) {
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
}

/// Render a [`Val`] into canonical `kayo-val/1` text (erasing integer width tags).
#[must_use]
pub fn canonicalize_val(val: &Val) -> String {
    canonicalize_val_for(val, None)
}

/// Render a [`Val`] into canonical `kayo-val/1` text using declaration-order key/element
/// ordering for `Map` and `Set` whenever `program` is provided.
///
/// Evaluation runs the closed form of a program, so `val` is read against
/// [`CoreProgram::executable`]. Values of a machine instance print the name of its template.
#[must_use]
pub fn canonicalize_val_for(val: &Val, program: Option<&CoreProgram>) -> String {
    let program = program.map(|p| p.executable().unwrap_or(p));
    let templates = program
        .iter()
        .flat_map(|p| &p.machines)
        .filter_map(|m| Some((m.name.as_str(), m.template.as_deref()?)))
        .collect();
    render(val, Flavor::Erased(program, &templates))
}

/// Render a [`Val`] into width-preserving canonical text (`u8(...)`, `u16(...)`, `u32(...)`,
/// `u64(...)`, `i64(...)`, `u256(...)`, `int(...)` for unbounded `Int`) so integer-width
/// disagreements cannot hide behind width-erased `kayo-val/1`.
#[must_use]
pub fn canonicalize_val_typed(val: &Val) -> String {
    render(val, Flavor::Typed)
}

#[derive(Clone, Copy)]
enum Flavor<'p> {
    /// `kayo-val/1`, with declaration-order `Map`/`Set` ordering when a program is given.
    ///
    /// The map has the template of every machine instance.
    Erased(Option<&'p CoreProgram>, &'p BTreeMap<&'p str, &'p str>),
    /// Width-preserving integers, `Map`/`Set` in value order.
    Typed,
}

enum Piece<'v> {
    Val(&'v Val),
    Text(&'v str),
}

fn render(root: &Val, flavor: Flavor<'_>) -> String {
    let mut out = String::new();
    let mut stack = vec![Piece::Val(root)];
    while let Some(piece) = stack.pop() {
        match piece {
            Piece::Text(s) => out.push_str(s),
            Piece::Val(v) => {
                let start = stack.len();
                render_node(v, flavor, &mut out, &mut stack);
                stack[start..].reverse();
            }
        }
    }
    out
}

const fn int_width_tag(w: IntWidth) -> &'static str {
    match w {
        IntWidth::U8 => "u8",
        IntWidth::U16 => "u16",
        IntWidth::U32 => "u32",
        IntWidth::U64 => "u64",
        IntWidth::I64 => "i64",
        IntWidth::U256 => "u256",
        IntWidth::Int => "int",
    }
}

/// `items` separated by `, `.
fn push_items<'v>(stack: &mut Vec<Piece<'v>>, items: impl IntoIterator<Item = &'v Val>) {
    for (i, x) in items.into_iter().enumerate() {
        if i > 0 {
            stack.push(Piece::Text(", "));
        }
        stack.push(Piece::Val(x));
    }
}

/// `k: v` fields separated by `, `.
fn push_fields<'v>(stack: &mut Vec<Piece<'v>>, fields: &'v BTreeMap<String, Val>) {
    for (i, (k, v)) in fields.iter().enumerate() {
        if i > 0 {
            stack.push(Piece::Text(", "));
        }
        stack.extend([Piece::Text(k), Piece::Text(": "), Piece::Val(v)]);
    }
}

/// `k => v` entries separated by `, `.
fn push_entries<'v>(stack: &mut Vec<Piece<'v>>, entries: Vec<(&'v Val, &'v Val)>) {
    for (i, (k, v)) in entries.into_iter().enumerate() {
        if i > 0 {
            stack.push(Piece::Text(", "));
        }
        stack.extend([Piece::Val(k), Piece::Text(" => "), Piece::Val(v)]);
    }
}

fn write_bytes(out: &mut String, bs: &[u8]) {
    out.push_str("bytes([");
    for (i, b) in bs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{b}");
    }
    out.push_str("])");
}

/// Writes `v` and returns `true` when `v` holds no nested [`Val`].
fn write_scalar(v: &Val, typed: bool, out: &mut String) -> bool {
    let _ = match v {
        Val::Unit => write!(out, "unit"),
        Val::None => write!(out, "none"),
        Val::Z(n) => write!(out, "int({n})"),
        Val::Int(w, n) => {
            let tag = if typed { int_width_tag(*w) } else { "int" };
            write!(out, "{tag}({n})")
        }
        Val::U256(u) => {
            let tag = if typed { "u256" } else { "int" };
            write!(out, "{tag}({})", u.to_dec_string())
        }
        Val::F32(f) => write!(out, "f32(0x{:08x})", f.to_bits()),
        Val::F64(f) => write!(out, "f64(0x{:016x})", f.to_bits()),
        Val::Bool(b) => write!(out, "bool({b})"),
        Val::Bytes(bs) => {
            write_bytes(out, bs);
            Ok(())
        }
        Val::Str(s) => {
            out.push_str("str(\"");
            escape_canonical_into(out, s);
            write!(out, "\")")
        }
        _ => return false,
    };
    true
}

/// Writes the leading text of `v` to `out` and pushes the rest of `v` onto `stack` in output
/// order; [`render`] reverses the pushed run so it pops in output order.
fn render_node<'v>(
    v: &'v Val,
    flavor: Flavor<'_>,
    out: &mut String,
    stack: &mut Vec<Piece<'v>>,
) {
    let program = match flavor {
        Flavor::Erased(program, _) => program,
        Flavor::Typed => None,
    };
    let source = |name: &'v str| match flavor {
        Flavor::Erased(_, templates) => templates.get(name).copied().unwrap_or(name).to_owned(),
        Flavor::Typed => name.to_owned(),
    };
    if write_scalar(v, matches!(flavor, Flavor::Typed), out) {
        return;
    }
    let (open, close): (&str, &str) = match v {
        Val::Unit
        | Val::None
        | Val::Z(_)
        | Val::Int(..)
        | Val::U256(_)
        | Val::F32(_)
        | Val::F64(_)
        | Val::Bool(_)
        | Val::Bytes(_)
        | Val::Str(_) => return,
        Val::Some(x) => {
            stack.push(Piece::Val(x));
            ("some(", ")")
        }
        Val::Ok(x) => {
            stack.push(Piece::Val(x));
            ("ok(", ")")
        }
        Val::Err(x) => {
            stack.push(Piece::Val(x));
            ("err(", ")")
        }
        Val::Tuple(a, b) => {
            stack.extend([Piece::Val(a), Piece::Text(", "), Piece::Val(b)]);
            ("tuple(", ")")
        }
        Val::List(xs) => {
            push_items(stack, xs.iter());
            ("list([", "])")
        }
        Val::Map(entries) => {
            push_entries(
                stack,
                match program {
                    Some(p) => ordered_entries(entries, p),
                    None => entries.iter().collect(),
                },
            );
            ("map({", "})")
        }
        Val::Set(xs) => {
            match program {
                Some(p) => push_items(stack, ordered_set_elements(xs, p)),
                None => push_items(stack, xs.iter()),
            }
            ("set({", "})")
        }
        Val::Struct(name, fields) => {
            let _ = write!(out, "struct({name}{{");
            push_fields(stack, fields);
            ("", "})")
        }
        Val::Ctor(e, variant, args) => {
            let _ = write!(out, "ctor({}::{variant}", source(e));
            if args.is_empty() {
                ("", ")")
            } else {
                push_items(stack, args.iter());
                ("(", "))")
            }
        }
        Val::CtorStruct(e, variant, fields) => {
            let _ = write!(out, "ctor_struct({}::{variant}{{", source(e));
            push_fields(stack, fields);
            ("", "})")
        }
        Val::Step {
            machine,
            tapes,
            state,
            event,
        } => {
            let _ = write!(out, "step({}, state=", source(machine));
            stack.extend([Piece::Val(state), Piece::Text(", tapes={")]);
            push_fields(stack, tapes);
            stack.extend([Piece::Text("}, event="), Piece::Val(event)]);
            ("", ")")
        }
    };
    out.push_str(open);
    stack.push(Piece::Text(close));
}

#[cfg(test)]
mod tests {
    use super::{canonicalize_val, canonicalize_val_typed};
    use crate::lang::core_ir::IntWidth;
    use crate::lang::val::Val;
    use std::collections::BTreeMap;

    /// Wraps a `u8` leaf in `depth` layers cycling through the compound shapes; returns the
    /// value with its expected erased and typed renderings.
    fn nested(depth: usize) -> (Val, String, String) {
        let mut v = Val::Int(IntWidth::U8, 7);
        let mut prefixes: Vec<&str> = Vec::with_capacity(depth);
        let mut suffixes: Vec<&str> = Vec::with_capacity(depth);
        for i in 0..depth {
            let (prefix, suffix) = match i % 7 {
                0 => {
                    v = Val::Some(Box::new(v));
                    ("some(", ")")
                }
                1 => {
                    v = Val::Ok(Box::new(v));
                    ("ok(", ")")
                }
                2 => {
                    v = Val::Tuple(Box::new(v), Box::new(Val::Unit));
                    ("tuple(", ", unit)")
                }
                3 => {
                    v = Val::Ctor("E".to_owned(), "V".to_owned(), vec![Val::Bool(true), v]);
                    ("ctor(E::V(bool(true), ", "))")
                }
                4 => {
                    let mut fields = BTreeMap::new();
                    fields.insert("a".to_owned(), Val::Str("x\"y".to_owned()));
                    fields.insert("b".to_owned(), v);
                    v = Val::Struct("S".to_owned(), fields);
                    ("struct(S{a: str(\"x\\\"y\"), b: ", "})")
                }
                5 => {
                    let mut tapes = BTreeMap::new();
                    tapes.insert("t".to_owned(), v);
                    v = Val::Step {
                        machine: "M".to_owned(),
                        tapes,
                        state: Box::new(Val::Unit),
                        event: Box::new(Val::None),
                    };
                    ("step(M, state=unit, tapes={t: ", "}, event=none)")
                }
                _ => {
                    v = Val::Err(Box::new(v));
                    ("err(", ")")
                }
            };
            prefixes.push(prefix);
            suffixes.push(suffix);
        }
        let render = |leaf: &str| {
            let mut s: String = prefixes.iter().rev().copied().collect();
            s.push_str(leaf);
            s.extend(suffixes.iter().copied());
            s
        };
        (v, render("int(7)"), render("u8(7)"))
    }

    /// Drops `v` without recursing through its nesting.
    fn dismantle(v: Val) {
        let mut stack = vec![v];
        while let Some(v) = stack.pop() {
            match v {
                Val::Some(x) | Val::Ok(x) | Val::Err(x) => stack.push(*x),
                Val::Tuple(a, b) => stack.extend([*a, *b]),
                Val::Ctor(_, _, args) => stack.extend(args),
                Val::Struct(_, fields) | Val::CtorStruct(_, _, fields) => {
                    stack.extend(fields.into_values());
                }
                Val::Step {
                    tapes,
                    state,
                    event,
                    ..
                } => {
                    stack.extend(tapes.into_values());
                    stack.extend([*state, *event]);
                }
                _ => {}
            }
        }
    }

    #[test]
    fn deep_values_render_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let (v, erased, typed) = nested(5_000);
                assert_eq!(canonicalize_val(&v), erased);
                assert_eq!(canonicalize_val_typed(&v), typed);
                dismantle(v);
            })
            .expect("spawn small-stack thread")
            .join()
            .expect("deep canonicalization must not overflow the stack");
    }

    #[test]
    fn deep_rendering_is_linear() {
        let depth = 200_000;
        let mut v = Val::Unit;
        for _ in 0..depth {
            v = Val::Some(Box::new(v));
        }
        let out = canonicalize_val(&v);
        dismantle(v);
        assert_eq!(out.len(), depth * "some()".len() + "unit".len());
        assert!(out.starts_with("some(some("));
        assert!(out.contains("some(unit))"));
        assert!(out.ends_with(")))"));
    }

    #[test]
    fn shallow_values_keep_their_spelling() {
        let mut fields = BTreeMap::new();
        fields.insert("x".to_owned(), Val::Int(IntWidth::U16, 3));
        let v = Val::List(
            vec![
                Val::Ctor("E".to_owned(), "A".to_owned(), Vec::new()),
                Val::CtorStruct("E".to_owned(), "B".to_owned(), fields),
                Val::Bytes(std::sync::Arc::new(vec![1, 2])),
                Val::Str("a\tb\u{1}".to_owned()),
                Val::List(Vec::new().into()),
            ]
            .into(),
        );
        assert_eq!(
            canonicalize_val(&v),
            "list([ctor(E::A), ctor_struct(E::B{x: int(3)}), bytes([1, 2]), str(\"a\\tb\\x01\"), list([])])"
        );
        assert_eq!(
            canonicalize_val_typed(&v),
            "list([ctor(E::A), ctor_struct(E::B{x: u16(3)}), bytes([1, 2]), str(\"a\\tb\\x01\"), list([])])"
        );
    }
}
