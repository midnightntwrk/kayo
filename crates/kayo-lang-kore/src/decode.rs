#![forbid(unsafe_code)]
#![expect(
    clippy::many_single_char_names,
    clippy::large_stack_frames,
    reason = "one flat match over KORE heads whose bindings mirror constructor arguments"
)]
//! Strict decoding of a ground final KORE term back into a [`Val`].
//!
//! Only the value constructors of the prelude are accepted. Any other head is either an internal
//! sentinel (a lowering bug) or an unreduced function application (an engine that stopped early),
//! and is reported as such rather than guessed at.

use kayo_lang_core::lang::core_ir::IntWidth;
use kayo_lang_core::lang::u256::KayoU256;
use kayo_lang_core::lang::val::Val;
use kayo_kore::{Pattern, Sort};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Decoded final term.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decoded {
    /// Finished with a value.
    Value(Val),
    /// Runtime refusal code.
    Refused(String),
    /// Normative resource-limit incompleteness reason.
    Incomplete(String),
    /// Unreduced function application with this head symbol.
    Residual(String),
    /// Ill-formed final term (internal sentinel, wrong arity, bad literal).
    Malformed(String),
}

const SENTINELS: [&str; 21] = [
    "LblAbr",
    "LblRefused",
    "LblIncomplete",
    "LblPropNone",
    "LblPropErr",
    "LblHNil",
    "LblHBind",
    "LblStepOk",
    "LblStepStuck",
    "LblLNil",
    "LblLCons",
    "LblMNil",
    "LblMCons",
    "LblSNil",
    "LblSCons",
    "LblFNil",
    "LblFCons",
    "LblBNil",
    "LblBCons",
    "LblTyX",
    "LblTyW",
];

type R<T> = Result<T, Decoded>;

fn head(p: &Pattern) -> String {
    match p {
        Pattern::Application { symbol, .. } => symbol.as_str().to_owned(),
        Pattern::DomainValue { .. } => "\\dv".to_owned(),
        other => {
            let s = other.to_kore_string();
            s.chars().take(24).collect()
        }
    }
}

fn bad(p: &Pattern) -> Decoded {
    let h = head(p);
    if SENTINELS.contains(&h.as_str()) || h.starts_with("LblTy") || h.starts_with("LblV") {
        Decoded::Malformed(format!("internal-sentinel:{h}"))
    } else if h.starts_with("Lbl") {
        Decoded::Residual(h)
    } else {
        Decoded::Malformed(format!("non-application:{h}"))
    }
}

fn app(p: &Pattern) -> Option<(&str, &[Pattern])> {
    match p {
        Pattern::Application { symbol, args, .. } => Some((symbol.as_str(), args.as_ref())),
        _ => None,
    }
}

fn dv<'a>(p: &'a Pattern, expected: &str) -> R<&'a str> {
    match p {
        Pattern::DomainValue {
            sort: Sort::Actual { name, args },
            value,
        } if name.as_str() == expected && args.is_empty() => Ok(value.as_str()),
        Pattern::DomainValue { .. } => Err(Decoded::Malformed(format!("expected-sort:{expected}"))),
        other => Err(bad(other)),
    }
}

fn string(p: &Pattern) -> R<String> {
    latin1_utf8(dv(p, "SortString")?)
}

fn int(p: &Pattern) -> R<i128> {
    let s = dv(p, "SortInt")?;
    s.parse::<i128>()
        .map_err(|_| Decoded::Malformed(format!("int-literal-out-of-range:{s}")))
}

/// Characters are bytes (`U+0000..=U+00FF`); reassemble and require UTF-8.
fn latin1_utf8(s: &str) -> R<String> {
    let mut bytes = Vec::with_capacity(s.len());
    for ch in s.chars() {
        let c = u32::from(ch);
        let b =
            u8::try_from(c).map_err(|_| Decoded::Malformed(format!("wide-char-in-string:{c}")))?;
        bytes.push(b);
    }
    String::from_utf8(bytes).map_err(|_| Decoded::Malformed("string-not-utf8".to_owned()))
}

fn width(code: i128) -> R<IntWidth> {
    Ok(match code {
        0 => IntWidth::U8,
        1 => IntWidth::U16,
        2 => IntWidth::U32,
        3 => IntWidth::U64,
        4 => IntWidth::I64,
        5 => IntWidth::U256,
        6 => IntWidth::Int,
        _ => return Err(Decoded::Malformed(format!("bad-width:{code}"))),
    })
}

fn chain<'p>(mut p: &'p Pattern, nil: &str, cons: &str, arity: usize) -> R<Vec<&'p [Pattern]>> {
    let mut out = Vec::new();
    loop {
        match app(p) {
            Some((h, [])) if h == nil => return Ok(out),
            Some((h, args)) if h == cons && args.len() == arity => {
                out.push(&args[..arity - 1]);
                p = &args[arity - 1];
            }
            _ => return Err(bad(p)),
        }
    }
}

fn fields(p: &Pattern) -> R<BTreeMap<String, Val>> {
    let mut out = BTreeMap::new();
    for cell in chain(p, "LblFNil", "LblFCons", 3)? {
        let k = string(&cell[0])?;
        out.insert(k, val(&cell[1])?);
    }
    Ok(out)
}

fn list(p: &Pattern) -> R<Vec<Val>> {
    chain(p, "LblLNil", "LblLCons", 2)?
        .into_iter()
        .map(|c| val(&c[0]))
        .collect()
}

/// Decode one value term.
///
/// # Errors
///
/// Returns the residual/malformed classification of the first non-value subterm.
pub fn val(p: &Pattern) -> R<Val> {
    let Some((h, a)) = app(p) else {
        return Err(bad(p));
    };
    let v = match (h, a) {
        ("LblVUnit", []) => Val::Unit,
        ("LblVBool", [b]) => match dv(b, "SortBool")? {
            "true" => Val::Bool(true),
            "false" => Val::Bool(false),
            other => return Err(Decoded::Malformed(format!("bad-bool:{other}"))),
        },
        ("LblVInt", [w, n]) => {
            let w = width(int(w)?)?;
            if w == IntWidth::Int {
                let s = dv(n, "SortInt")?;
                return s
                    .parse()
                    .map(Val::Z)
                    .map_err(|()| Decoded::Malformed(format!("bad-int:{s}")));
            }
            let n = int(n)?;
            let valid = match w {
                IntWidth::U8 => u8::try_from(n).is_ok(),
                IntWidth::U16 => u16::try_from(n).is_ok(),
                IntWidth::U32 => u32::try_from(n).is_ok(),
                IntWidth::U64 => u64::try_from(n).is_ok(),
                IntWidth::I64 => i64::try_from(n).is_ok(),
                IntWidth::U256 => n >= 0,
                IntWidth::Int => true,
            };
            if !valid {
                return Err(Decoded::Malformed(format!("out-of-range:{w:?}:{n}")));
            }
            Val::Int(w, n)
        }
        ("LblVU256", [n]) => {
            let s = dv(n, "SortInt")?;
            let u = KayoU256::from_str_radix(s, 10)
                .ok_or_else(|| Decoded::Malformed(format!("bad-u256:{s}")))?;
            Val::U256(u)
        }
        ("LblVF32", [n]) => {
            let s = dv(n, "SortInt")?;
            let bits = s
                .parse::<u32>()
                .map_err(|_| Decoded::Malformed(format!("bad-f32:{s}")))?;
            Val::F32(kayo_native_rt::KayoF32::from_bits(bits))
        }
        ("LblVF64", [n]) => {
            let s = dv(n, "SortInt")?;
            let bits = s
                .parse::<u64>()
                .map_err(|_| Decoded::Malformed(format!("bad-f64:{s}")))?;
            Val::F64(kayo_native_rt::KayoF64::from_bits(bits))
        }
        ("LblVBytes", [c]) => {
            let mut bs = Vec::new();
            for cell in chain(c, "LblBNil", "LblBCons", 2)? {
                let b = int(&cell[0])?;
                bs.push(u8::try_from(b).map_err(|_| Decoded::Malformed(format!("bad-byte:{b}")))?);
            }
            Val::Bytes(Arc::new(bs))
        }
        ("LblVStr", [s]) => Val::Str(string(s)?),
        ("LblVSome", [x]) => Val::Some(Box::new(val(x)?)),
        ("LblVNone", []) => Val::None,
        ("LblVOk", [x]) => Val::Ok(Box::new(val(x)?)),
        ("LblVErr", [x]) => Val::Err(Box::new(val(x)?)),
        ("LblVTuple", [x, y]) => Val::Tuple(Box::new(val(x)?), Box::new(val(y)?)),
        ("LblVList", [c]) => Val::List(list(c)?.into()),
        ("LblVMap", [c]) => {
            let mut m = BTreeMap::new();
            for cell in chain(c, "LblMNil", "LblMCons", 3)? {
                m.insert(val(&cell[0])?, val(&cell[1])?);
            }
            Val::Map(Arc::new(m))
        }
        ("LblVSet", [c]) => {
            let mut s = BTreeSet::new();
            for cell in chain(c, "LblSNil", "LblSCons", 2)? {
                s.insert(val(&cell[0])?);
            }
            Val::Set(s)
        }
        ("LblVStruct", [n, f]) => Val::Struct(string(n)?, fields(f)?),
        ("LblVCtor", [e, v, c]) => Val::Ctor(string(e)?, string(v)?, list(c)?),
        ("LblVCtorS", [e, v, f]) => Val::CtorStruct(string(e)?, string(v)?, fields(f)?),
        ("LblVStep", [m, t, s, e]) => Val::Step {
            machine: string(m)?,
            tapes: fields(t)?,
            state: Box::new(val(s)?),
            event: Box::new(val(e)?),
        },
        _ => return Err(bad(p)),
    };
    Ok(v)
}

/// Decode a final `TestMain` / `Test<i>` normal form.
#[must_use]
pub fn decode_final(p: &Pattern) -> Decoded {
    if let Some(("LblAbr", [inner])) = app(p) {
        return match app(inner) {
            Some(("LblRefused", [c])) => match string(c) {
                Ok(code) => Decoded::Refused(code),
                Err(e) => e,
            },
            Some(("LblIncomplete", [c])) => match string(c) {
                Ok(reason) => Decoded::Incomplete(reason),
                Err(e) => e,
            },
            _ => Decoded::Malformed(format!("internal-sentinel:{}", head(inner))),
        };
    }
    match val(p) {
        Ok(v) => Decoded::Value(v),
        Err(e) => e,
    }
}
