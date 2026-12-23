#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::io::{self, BufRead, Write};
use std::thread;

enum Arg {
    Text(String),
    Bool(bool),
    Array(Vec<Arg>),
}

trait Decode: Sized {
    fn decode(value: &Arg) -> Option<Self>;
}

impl Decode for String {
    fn decode(value: &Arg) -> Option<Self> {
        let Arg::Text(s) = value else { return None };
        Some(s.clone())
    }
}

impl Decode for bool {
    fn decode(value: &Arg) -> Option<Self> {
        let Arg::Bool(b) = value else { return None };
        Some(*b)
    }
}

macro_rules! decimal {
    ($($ty:ty),*) => {$(
        impl Decode for $ty {
            fn decode(value: &Arg) -> Option<Self> {
                let Arg::Text(s) = value else { return None };
                s.parse().ok()
            }
        }
    )*};
}

decimal!(u8, u16, u32, u64, i64, usize, spec::KayoInt);

impl Decode for spec::KayoU256 {
    fn decode(value: &Arg) -> Option<Self> {
        let Arg::Text(s) = value else { return None };
        Self::from_dec_str(s)
    }
}

impl<T: Decode> Decode for Vec<T> {
    fn decode(value: &Arg) -> Option<Self> {
        let Arg::Array(items) = value else {
            return None;
        };
        items.iter().map(T::decode).collect()
    }
}

impl<A: Decode, B: Decode> Decode for (A, B) {
    fn decode(value: &Arg) -> Option<Self> {
        let Arg::Array(items) = value else {
            return None;
        };
        let [a, b] = items.as_slice() else {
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
    } else if depth < 128 && take(input, "[") {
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

fn evaluate(call: &Arg) -> String {
    evaluate_call(call).unwrap_or_else(|| INVALID.into())
}

fn evaluate_call(call: &Arg) -> Option<String> {
    let Arg::Array(items) = call else {
        return None;
    };
    let (hooks, call) = match items.as_slice() {
        [Arg::Text(tag), rest @ ..] if tag == LIMITS_TAG => {
            let [fuel, depth, steps, call @ ..] = rest else {
                return None;
            };
            let hooks = spec::__KayoHooks::__evaluation_with_limits(
                Decode::decode(fuel)?,
                Decode::decode(depth)?,
                Decode::decode(steps)?,
            );
            (hooks, call)
        }
        call => (spec::__KayoHooks::__evaluation(), call),
    };
    let [Arg::Text(name), args @ ..] = call else {
        return None;
    };
    Some(match dispatch(name, args, &hooks)? {
        Ok(value) => format!(r#"{{"kind":"finished","value":{}}}"#, quote(&value)),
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

fn batch(calls: &[Arg]) -> Vec<String> {
    let n = thread::available_parallelism()
        .map_or(1, usize::from)
        .min(8)
        .min(calls.len());
    let mut results = vec![String::new(); calls.len()];
    let queue = std::sync::Mutex::new(calls.iter().zip(&mut results));
    thread::scope(|scope| {
        for _ in 0..n {
            thread::Builder::new()
                .stack_size(256 * 1024 * 1024)
                .spawn_scoped(scope, || {
                    loop {
                        let next = queue.lock().unwrap().next();
                        let Some((call, slot)) = next else { break };
                        *slot = response(call);
                    }
                })
                .expect("spawn native worker");
        }
    });
    results
}

fn main() -> io::Result<()> {
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut rest = line.as_str();
        match parse(&mut rest, 0) {
            Some(ref call @ Arg::Array(ref items))
                if rest.trim_start_matches(JSON_WS).is_empty() =>
            {
                let calls = if matches!(items.first(), Some(Arg::Text(_))) {
                    std::slice::from_ref(call)
                } else {
                    items
                };
                for outcome in batch(calls) {
                    writeln!(output, "{outcome}")?;
                }
            }
            _ => writeln!(output, "{INVALID}")?,
        }
        output.flush()?;
    }
    Ok(())
}
