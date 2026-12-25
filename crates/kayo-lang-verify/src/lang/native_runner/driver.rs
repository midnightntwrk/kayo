#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{self, Write};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

enum Arg {
    Text(String),
    Bool(bool),
    Array(Vec<Arg>),
}

trait Decode: Sized {
    fn decode(value: &Arg) -> Option<Self>;
}

fn tagged<'a>(value: &'a Arg, expected: &str) -> Option<&'a [Arg]> {
    let Arg::Array(items) = value else {
        return None;
    };
    let [Arg::Text(tag), rest @ ..] = items.as_slice() else {
        return None;
    };
    (tag == expected).then_some(rest)
}

fn tagged_text<'a>(value: &'a Arg, expected: &str) -> Option<&'a str> {
    let [Arg::Text(text)] = tagged(value, expected)? else {
        return None;
    };
    Some(text)
}

fn named<'a>(value: &'a Arg, tag: &str, name: &str) -> Option<&'a [Arg]> {
    let [Arg::Text(actual), rest @ ..] = tagged(value, tag)? else {
        return None;
    };
    (actual == name).then_some(rest)
}

fn field<T: Decode>(fields: &[Arg], index: usize, name: &str) -> Option<T> {
    let Arg::Array(pair) = fields.get(index)? else {
        return None;
    };
    let [Arg::Text(actual), value] = pair.as_slice() else {
        return None;
    };
    if actual != name {
        return None;
    }
    T::decode(value)
}

impl Decode for () {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "unit")?.is_empty().then_some(())
    }
}

impl Decode for String {
    fn decode(value: &Arg) -> Option<Self> {
        tagged_text(value, "str").map(str::to_owned)
    }
}

impl Decode for bool {
    fn decode(value: &Arg) -> Option<Self> {
        let [Arg::Bool(b)] = tagged(value, "bool")? else {
            return None;
        };
        Some(*b)
    }
}

macro_rules! decimal {
    ($($ty:ty: $tag:literal),*) => {$(
        impl Decode for $ty {
            fn decode(value: &Arg) -> Option<Self> {
                tagged_text(value, $tag)?.parse().ok()
            }
        }
    )*};
}

decimal!(u8: "u8", u16: "u16", u32: "u32", u64: "u64", i64: "i64", spec::KayoInt: "int");

impl Decode for spec::KayoU256 {
    fn decode(value: &Arg) -> Option<Self> {
        Self::from_dec_str(tagged_text(value, "u256")?)
    }
}

impl Decode for spec::KayoF32 {
    fn decode(value: &Arg) -> Option<Self> {
        let bits = u32::from_str_radix(tagged_text(value, "f32")?, 16).ok()?;
        Some(Self::from_bits(bits)).filter(|v| v.to_bits() == bits)
    }
}

impl Decode for spec::KayoF64 {
    fn decode(value: &Arg) -> Option<Self> {
        let bits = u64::from_str_radix(tagged_text(value, "f64")?, 16).ok()?;
        Some(Self::from_bits(bits)).filter(|v| v.to_bits() == bits)
    }
}

impl Decode for spec::KayoBytes {
    fn decode(value: &Arg) -> Option<Self> {
        let digits = tagged_text(value, "bytes")?.as_bytes();
        let (pairs, rest) = digits.as_chunks::<2>();
        if !rest.is_empty() {
            return None;
        }
        let nibble = |b: u8| char::from(b).to_digit(16);
        pairs
            .iter()
            .map(|&[hi, lo]| u8::try_from(nibble(hi)? * 16 + nibble(lo)?).ok())
            .collect::<Option<Vec<u8>>>()
            .map(Self)
    }
}

impl<T: Decode> Decode for Box<T> {
    fn decode(value: &Arg) -> Option<Self> {
        T::decode(value).map(Self::new)
    }
}

impl<T: Decode> Decode for Arc<T> {
    fn decode(value: &Arg) -> Option<Self> {
        T::decode(value).map(Self::new)
    }
}

impl<T: Decode> Decode for Option<T> {
    fn decode(value: &Arg) -> Option<Self> {
        if let Some(rest) = tagged(value, "none") {
            return rest.is_empty().then_some(None);
        }
        let [inner] = tagged(value, "some")? else {
            return None;
        };
        T::decode(inner).map(Some)
    }
}

impl<T: Decode, E: Decode> Decode for Result<T, E> {
    fn decode(value: &Arg) -> Option<Self> {
        if let Some([inner]) = tagged(value, "ok") {
            return T::decode(inner).map(Ok);
        }
        let [inner] = tagged(value, "err")? else {
            return None;
        };
        E::decode(inner).map(Err)
    }
}

impl<T: Decode> Decode for Vec<T> {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "list")?.iter().map(T::decode).collect()
    }
}

impl<T: Decode + Ord> Decode for BTreeSet<T> {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "set")?.iter().map(T::decode).collect()
    }
}

impl<K: Decode + Ord, V: Decode> Decode for BTreeMap<K, V> {
    fn decode(value: &Arg) -> Option<Self> {
        tagged(value, "map")?
            .iter()
            .map(|entry| {
                let Arg::Array(pair) = entry else {
                    return None;
                };
                let [k, v] = pair.as_slice() else {
                    return None;
                };
                Some((K::decode(k)?, V::decode(v)?))
            })
            .collect()
    }
}

impl<A: Decode, B: Decode> Decode for (A, B) {
    fn decode(value: &Arg) -> Option<Self> {
        let [a, b] = tagged(value, "tuple")? else {
            return None;
        };
        Some((A::decode(a)?, B::decode(b)?))
    }
}

fn hex(input: &mut &str) -> Option<u16> {
    let (digits, rest) = input.split_at_checked(4)?;
    if !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    *input = rest;
    u16::from_str_radix(digits, 16).ok()
}

fn string(input: &mut &str) -> Option<String> {
    let mut s = String::new();
    loop {
        let end = input.find(['"', '\\'])?;
        let (prefix, rest) = input.split_at(end);
        if prefix.bytes().any(|b| b < 32) {
            return None;
        }
        s.push_str(prefix);
        *input = &rest[1..];
        if rest.starts_with('"') {
            return Some(s);
        }
        let esc = input.chars().next()?;
        *input = &input[esc.len_utf8()..];
        s.push(match esc {
            '"' | '\\' | '/' => esc,
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            'b' => '\x08',
            'f' => '\x0c',
            'u' => {
                let first = hex(input)?;
                if (0xd800..=0xdbff).contains(&first) {
                    *input = input.strip_prefix("\\u")?;
                    char::decode_utf16([first, hex(input)?]).next()?.ok()?
                } else {
                    char::from_u32(first.into())?
                }
            }
            _ => return None,
        });
    }
}

const MAX_NESTING: usize = 4096;

const JSON_WS: [char; 4] = [' ', '\t', '\r', '\n'];

fn take(input: &mut &str, token: &str) -> bool {
    if let Some(rest) = input.trim_start_matches(JSON_WS).strip_prefix(token) {
        *input = rest;
        true
    } else {
        false
    }
}

fn parse(input: &mut &str, depth: usize) -> Option<Arg> {
    if take(input, "\"") {
        Some(Arg::Text(string(input)?))
    } else if take(input, "true") {
        Some(Arg::Bool(true))
    } else if take(input, "false") {
        Some(Arg::Bool(false))
    } else if depth < MAX_NESTING && take(input, "[") {
        let mut items = Vec::new();
        if !take(input, "]") {
            loop {
                items.push(parse(input, depth + 1)?);
                if take(input, "]") {
                    break;
                }
                if !take(input, ",") {
                    return None;
                }
            }
        }
        Some(Arg::Array(items))
    } else {
        None
    }
}

fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\0'..='\x1f' => write!(out, "\\u{:04x}", u32::from(c)).unwrap(),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

const INVALID: &str = r#"{"kind":"error","message":"invalid native runner request"}"#;

const LIMITS_TAG: &str = "__limits";

#[allow(dead_code)]
fn evaluate(call: &Arg) -> String {
    evaluate_call(call, true).unwrap_or_else(|| INVALID.into())
}

#[allow(dead_code)]
fn evaluate_json(call: &Arg) -> String {
    evaluate_call(call, false).unwrap_or_else(|| INVALID.into())
}

fn limit<T: std::str::FromStr>(value: &Arg) -> Option<T> {
    let Arg::Text(text) = value else { return None };
    text.parse().ok()
}

fn evaluate_call(call: &Arg, quote_value: bool) -> Option<String> {
    let Arg::Array(items) = call else {
        return None;
    };
    let (mut hooks, call) = match items.as_slice() {
        [Arg::Text(tag), rest @ ..] if tag == LIMITS_TAG => {
            let [fuel, depth, steps, call @ ..] = rest else {
                return None;
            };
            let hooks = spec::__KayoHooks::__evaluation_with_limits(
                limit(fuel)?,
                limit(depth)?,
                limit(steps)?,
            );
            (hooks, call)
        }
        call => (spec::__KayoHooks::__evaluation(), call),
    };
    bind_hooks(&mut hooks);
    let [Arg::Text(name), args @ ..] = call else {
        return None;
    };
    Some(match dispatch(name, args, &hooks)? {
        Ok(value) if quote_value => format!(r#"{{"kind":"finished","value":{}}}"#, quote(&value)),
        Ok(raw_json) => format!(r#"{{"kind":"finished","value":{raw_json}}}"#),
        Err(code) => {
            let line = hooks.__format_err(code);
            if let Some(reason) = line.strip_prefix("incomplete:") {
                format!(r#"{{"kind":"incomplete","reason":{}}}"#, quote(reason))
            } else {
                let code = line.strip_prefix("refused:").unwrap_or(&line);
                format!(
                    r#"{{"kind":"refused","code":{},"phase":"runtime"}}"#,
                    quote(code)
                )
            }
        }
    })
}

static CASE: AtomicU64 = AtomicU64::new(0);

fn send(line: &str) -> io::Result<()> {
    let mut out = io::stdout().lock();
    out.write_all(line.as_bytes())?;
    out.write_all(b"\n")?;
    out.flush()
}

fn receive() -> io::Result<Option<String>> {
    let mut line = String::new();
    if io::stdin().read_line(&mut line)? == 0 {
        return Ok(None);
    }
    if line.ends_with('\n') {
        line.pop();
    }
    Ok(Some(line))
}

fn parse_line(line: &str) -> Option<Arg> {
    let mut rest = line;
    let value = parse(&mut rest, 0)?;
    rest.trim_start_matches(JSON_WS).is_empty().then_some(value)
}

/// Asks the host to run a hook operation. `None` leaves the operation unbound.
fn call_hook(hook: &str, op: &str, args: &[String]) -> Option<String> {
    let mut frame = format!(r#"{{"id":{},"hook":["#, CASE.load(Ordering::Relaxed));
    frame.push_str(&quote(hook));
    for field in std::iter::once(op).chain(args.iter().map(String::as_str)) {
        frame.push(',');
        frame.push_str(&quote(field));
    }
    frame.push_str("]}");
    send(&frame).ok()?;
    let reply = parse_line(&receive().ok()??)?;
    tagged_text(&reply, "ok").map(str::to_owned)
}

fn case(line: &str) -> Option<(u64, Arg)> {
    let Arg::Array(items) = parse_line(line)? else {
        return None;
    };
    let Ok([Arg::Text(id), call]) = <[Arg; 2]>::try_from(items) else {
        return None;
    };
    Some((id.parse().ok()?, call))
}

fn serve() -> io::Result<()> {
    while let Some(line) = receive()? {
        if let Some((id, call)) = case(&line) {
            CASE.store(id, Ordering::Relaxed);
            send(&format!(r#"{{"id":{id},"body":{}}}"#, response(&call)))?;
        } else {
            send(&format!(r#"{{"id":null,"body":{INVALID}}}"#))?;
        }
    }
    Ok(())
}

fn main() {
    let served = thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(serve)
        .expect("spawn native worker")
        .join();
    if !matches!(served, Ok(Ok(()))) {
        std::process::exit(101);
    }
}
