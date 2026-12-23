//! Additional pure builtin hook evaluators (`ID.*`, `BUFFER.*`, `STRING.floatFormat`, `JSON.*`,
//! `KREFLECTION.*`, `RANGEMAP.*`, and `RAT.*`) supporting strictly-symbolic simplification.

use std::cmp::Ordering;
use std::sync::Arc;

use kayo_hooks::{ExactFloat, ExactFloatError, HookId, MIntValue, SmallInt, descriptor};

use crate::native::definedness::Apartness;
use crate::native::hooks_eval::{HookEval, charge_hook_memory};
use crate::native::simplify::PollTracker;
use crate::native::symbol::{SortId, SortRef, Symbol, SymbolTable};
use crate::native::term::{Term, TermKind, cmp_term};

pub(crate) fn eval_id_hook(name: &str, result_sort: SortId, args: &[Term]) -> HookEval {
    match (name, args) {
        ("ID.string2token", [a]) => match a.kind() {
            TermKind::String(s) => {
                HookEval::Result(Term::valid_domain_value(result_sort, Arc::clone(s)))
            }
            _ => HookEval::Symbolic,
        },
        ("ID.token2string", [a]) => match a.kind() {
            TermKind::DomainValue { value, .. } => {
                HookEval::Result(Term::string_literal(result_sort, Arc::clone(value)))
            }
            TermKind::String(s) => {
                HookEval::Result(Term::string_literal(result_sort, Arc::clone(s)))
            }
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

fn is_hook_named(symbol: &Symbol, expected: &str) -> bool {
    symbol
        .hook()
        .and_then(descriptor)
        .is_some_and(|d| d.canonical_name == expected)
}

fn collect_buffer_segments(term: &Term, out: &mut Vec<Arc<str>>) -> bool {
    let mut cur = term;
    let mut rev_chunks: Vec<Arc<str>> = Vec::new();
    loop {
        match cur.kind() {
            TermKind::Application { symbol, args }
                if args.is_empty() && is_hook_named(symbol, "BUFFER.empty") =>
            {
                for chunk in rev_chunks.into_iter().rev() {
                    out.push(chunk);
                }
                return true;
            }
            TermKind::Application { symbol, args }
                if args.len() == 2 && is_hook_named(symbol, "BUFFER.concat") =>
            {
                let TermKind::String(chunk) = args[1].kind() else {
                    return false;
                };
                rev_chunks.push(Arc::clone(chunk));
                cur = &args[0];
            }
            _ => return false,
        }
    }
}

pub(crate) fn eval_buffer_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    symbol: &Symbol,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, args) {
        ("BUFFER.toString", [buf]) => {
            let mut chunks = Vec::new();
            if !collect_buffer_segments(buf, &mut chunks) {
                return HookEval::Symbolic;
            }
            let total_len: usize = chunks.iter().fold(0usize, |acc, s| acc.saturating_add(s.len()));
            if let Err(halt) = charge_hook_memory(
                u64::try_from(total_len).unwrap_or(u64::MAX),
                polls,
                "BUFFER.toString",
            ) {
                return halt;
            }
            let mut combined = String::new();
            if combined.try_reserve_exact(total_len).is_err() {
                return HookEval::MemoryLimit(format!(
                    "BUFFER.toString failed to allocate {total_len} bytes"
                ));
            }
            for chunk in chunks {
                combined.push_str(&chunk);
            }
            HookEval::Result(Term::string_literal(result_sort, combined))
        }
        ("BUFFER.concat", [buf, chunk_term]) => {
            let TermKind::String(chunk) = chunk_term.kind() else {
                return HookEval::Symbolic;
            };
            if chunk.is_empty() {
                return HookEval::Result(buf.clone());
            }
            if let TermKind::Application {
                symbol: inner_sym,
                args: inner_args,
            } = buf.kind()
                && inner_args.len() == 2
                && is_hook_named(inner_sym, "BUFFER.concat")
                && let TermKind::String(prev) = inner_args[1].kind()
            {
                let total_len = prev.len().saturating_add(chunk.len());
                if let Err(halt) = charge_hook_memory(
                    u64::try_from(total_len).unwrap_or(u64::MAX),
                    polls,
                    "BUFFER.concat",
                ) {
                    return halt;
                }
                let mut merged = String::new();
                if merged.try_reserve_exact(total_len).is_err() {
                    return HookEval::MemoryLimit(format!(
                        "BUFFER.concat failed to allocate {total_len} bytes"
                    ));
                }
                merged.push_str(prev);
                merged.push_str(chunk);
                return HookEval::Result(Term::application(
                    symbol.clone(),
                    [
                        inner_args[0].clone(),
                        Term::string_literal(chunk_term.sort(), merged),
                    ],
                ));
            }
            HookEval::Symbolic
        }
        _ => HookEval::Symbolic,
    }
}

pub(crate) fn eval_string_float_format(
    result_sort: SortId,
    float_term: &Term,
    fmt_term: &Term,
) -> HookEval {
    let (TermKind::DomainValue { value, .. }, TermKind::String(spec)) =
        (float_term.kind(), fmt_term.kind())
    else {
        return HookEval::Symbolic;
    };
    let val = match ExactFloat::parse(value) {
        Ok(Some(f)) => f,
        Ok(None) => return HookEval::Symbolic,
        Err(ExactFloatError::HostRefused(msg)) => return HookEval::HostRefused(msg),
    };
    let spec_str = spec.as_ref();
    // Under KORE strict reading (`t797`), hex `%Ra`/`%RA` on finite nonzero floats leaves the
    // leading hex digit implementation-chosen (`floatformat-hex-leading-digit = "rest"`).
    if matches!(spec_str, "%Ra" | "%RA")
        && !val.is_nan()
        && !val.is_infinite()
        && !val.is_zero()
        && !crate::native::tls::ExecutionTls::reading_policy().allow_implementation_choice
    {
        return HookEval::Symbolic;
    }
    match val.format_mpfr(spec_str) {
        Some(formatted) => HookEval::Result(Term::string_literal(result_sort, formatted)),
        None => HookEval::Symbolic,
    }
}

pub(crate) fn eval_kreflection_hook(
    _name: &str,
    _result_sort: SortId,
    _args: &[Term],
    _table: &SymbolTable,
) -> HookEval {
    HookEval::Symbolic
}

struct JsonScanner<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth_exceeded: bool,
}

impl<'a> JsonScanner<'a> {
    const fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
            depth_exceeded: false,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn parse_root(&mut self) -> Option<()> {
        if self.bytes.contains(&0) {
            return None;
        }
        self.skip_ws();
        self.parse_value(0)?;
        self.skip_ws();
        if self.pos == self.bytes.len() {
            Some(())
        } else {
            None
        }
    }

    fn parse_value(&mut self, depth: usize) -> Option<()> {
        if depth > 256 {
            self.depth_exceeded = true;
            return None;
        }
        self.skip_ws();
        let &b = self.bytes.get(self.pos)?;
        match b {
            b'n' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"null") {
                    self.pos += 4;
                    Some(())
                } else {
                    None
                }
            }
            b't' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                    self.pos += 4;
                    Some(())
                } else {
                    None
                }
            }
            b'f' => {
                if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                    self.pos += 5;
                    Some(())
                } else {
                    None
                }
            }
            b'"' => self.parse_string(),
            b'[' => self.parse_array(depth + 1),
            b'{' => self.parse_object(depth + 1),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => None,
        }
    }

    /// Validates one JSON string literal in a single linear pass without decoding it.
    ///
    /// The input is a `&str`, so every byte of a multi-byte code point is `>= 0x80` and can be
    /// skipped individually: only `"`, `\`, and control bytes are significant.
    fn parse_string(&mut self) -> Option<()> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return None;
        }
        self.pos += 1;
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => {
                    self.pos += 1;
                    return Some(());
                }
                0..=0x1f => return None,
                b'\\' => {
                    self.pos += 1;
                    let esc = *self.bytes.get(self.pos)?;
                    self.pos += 1;
                    match esc {
                        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code)
                                && self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u")
                            {
                                let saved = self.pos;
                                self.pos += 2;
                                if !self
                                    .parse_hex4()
                                    .is_some_and(|low| (0xDC00..=0xDFFF).contains(&low))
                                {
                                    self.pos = saved;
                                }
                            }
                        }
                        _ => return None,
                    }
                }
                _ => self.pos += 1,
            }
        }
        None
    }

    fn parse_hex4(&mut self) -> Option<u16> {
        let slice = self.bytes.get(self.pos..self.pos + 4)?;
        let text = std::str::from_utf8(slice).ok()?;
        let val = u16::from_str_radix(text, 16).ok()?;
        self.pos += 4;
        Some(val)
    }

    fn parse_number(&mut self) -> Option<()> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let first = *self.bytes.get(self.pos)?;
        if first == b'0' {
            self.pos += 1;
        } else if first.is_ascii_digit() {
            while self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                self.pos += 1;
            }
        } else {
            return None;
        }
        let mut is_float = false;
        if self.bytes.get(self.pos) == Some(&b'.') {
            is_float = true;
            self.pos += 1;
            if !self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                return None;
            }
            while self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                self.pos += 1;
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                return None;
            }
            while self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                self.pos += 1;
            }
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos]).ok()?;
        if is_float {
            let _ = raw.parse::<f64>().ok()?;
            Some(())
        } else {
            SmallInt::parse_radix(raw, 10).ok().map(|_| ())
        }
    }

    fn parse_array(&mut self, depth: usize) -> Option<()> {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Some(());
        }
        loop {
            self.parse_value(depth)?;
            self.skip_ws();
            match self.bytes.get(self.pos)? {
                b',' => {
                    self.pos += 1;
                }
                b']' => {
                    self.pos += 1;
                    return Some(());
                }
                _ => return None,
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Option<()> {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Some(());
        }
        loop {
            self.skip_ws();
            self.parse_string()?;
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return None;
            }
            self.pos += 1;
            self.parse_value(depth)?;
            self.skip_ws();
            match self.bytes.get(self.pos)? {
                b',' => {
                    self.pos += 1;
                }
                b'}' => {
                    self.pos += 1;
                    return Some(());
                }
                _ => return None,
            }
        }
    }
}

pub(crate) fn is_valid_rfc8259_json(s: &str) -> bool {
    JsonScanner::new(s).parse_root().is_some()
}

pub(crate) fn eval_json_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    _table: &SymbolTable,
) -> HookEval {
    match (name, args) {
        ("JSON.isValid", [a]) => match a.kind() {
            TermKind::String(s) => {
                let mut scanner = JsonScanner::new(s);
                let ok = scanner.parse_root().is_some();
                if scanner.depth_exceeded {
                    return HookEval::HostRefused(
                        "JSON nesting depth exceeds host limit 256".to_owned(),
                    );
                }
                HookEval::Result(Term::bool_literal(result_sort, ok))
            }
            _ => HookEval::Symbolic,
        },
        ("JSON.string2json" | "JSON.parse", [a]) => match a.kind() {
            TermKind::String(s) => {
                let mut scanner = JsonScanner::new(s);
                let ok = scanner.parse_root().is_some();
                if scanner.depth_exceeded {
                    HookEval::HostRefused(
                        "JSON nesting depth exceeds host limit 256".to_owned(),
                    )
                } else if !ok {
                    HookEval::Bottom(result_sort)
                } else {
                    HookEval::Symbolic
                }
            }
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RangeKey {
    Int {
        val: SmallInt,
        raw: Term,
    },
    MInt {
        val: MIntValue,
        raw: Term,
    },
}

enum RangeKeyParse {
    Key(RangeKey),
    InvalidDomain,
    Symbolic,
}

impl RangeKey {
    fn from_term(term: &Term, table: &SymbolTable) -> RangeKeyParse {
        let unwrapped = match term.kind() {
            TermKind::Injection { from, to, child } => {
                if from == to {
                    return RangeKeyParse::Symbolic;
                }
                child
            }
            _ => term,
        };
        match unwrapped.kind() {
            TermKind::Int(n) => RangeKeyParse::Key(Self::Int {
                val: n.clone(),
                raw: term.clone(),
            }),
            TermKind::DomainValue { sort, value } if table.mint_bitwidth(*sort).is_some() => {
                match MIntValue::parse_literal(value) {
                    Ok(mv) => RangeKeyParse::Key(Self::MInt {
                        val: mv,
                        raw: term.clone(),
                    }),
                    Err(_) => RangeKeyParse::InvalidDomain,
                }
            }
            TermKind::String(_) | TermKind::Bool(_) | TermKind::Bytes(_) => {
                if table.inj_collapse_enabled() {
                    RangeKeyParse::InvalidDomain
                } else {
                    RangeKeyParse::Symbolic
                }
            }
            _ => RangeKeyParse::Symbolic,
        }
    }

    fn cmp_same_domain(&self, other: &Self) -> Option<Ordering> {
        match (self, other) {
            (Self::Int { val: a, .. }, Self::Int { val: b, .. }) => Some(a.cmp(b)),
            (Self::MInt { val: a, .. }, Self::MInt { val: b, .. })
                if a.width() == b.width() =>
            {
                Some(a.uvalue().cmp(&b.uvalue()))
            }
            _ => None,
        }
    }

    const fn raw(&self) -> &Term {
        match self {
            Self::Int { raw, .. } | Self::MInt { raw, .. } => raw,
        }
    }
}

#[derive(Clone, Debug)]
struct RangeEntry {
    lo: RangeKey,
    hi: RangeKey,
    val: Term,
}

enum RangeParseResult {
    Valid(Vec<RangeEntry>),
    Bottom,
    Symbolic,
}

enum RangeTermParse {
    Range(RangeKey, RangeKey),
    Invalid,
    Symbolic,
}

fn parse_range_term(term: &Term, table: &SymbolTable) -> RangeTermParse {
    let inner = match term.kind() {
        TermKind::Injection { child, .. } => child,
        _ => term,
    };
    let TermKind::Application { symbol, args } = inner.kind() else {
        return RangeTermParse::Symbolic;
    };
    if symbol.name() != "LblRangeMap'Coln'Range" || args.len() != 2 {
        return RangeTermParse::Symbolic;
    }
    match (
        RangeKey::from_term(&args[0], table),
        RangeKey::from_term(&args[1], table),
    ) {
        (RangeKeyParse::Key(lo), RangeKeyParse::Key(hi)) => {
            if lo.cmp_same_domain(&hi).is_some() {
                RangeTermParse::Range(lo, hi)
            } else {
                RangeTermParse::Invalid
            }
        }
        (RangeKeyParse::InvalidDomain, _) | (_, RangeKeyParse::InvalidDomain) => {
            RangeTermParse::Invalid
        }
        _ => RangeTermParse::Symbolic,
    }
}

fn merge_range_entries(mut entries: Vec<RangeEntry>, reject_overlap: bool) -> Option<Vec<RangeEntry>> {
    if entries.is_empty() {
        return Some(entries);
    }
    for entry in entries.iter().skip(1) {
        entries[0].lo.cmp_same_domain(&entry.lo)?;
    }
    entries.sort_by(|a, b| {
        a.lo.cmp_same_domain(&b.lo)
            .unwrap_or(Ordering::Equal)
            .then_with(|| a.hi.cmp_same_domain(&b.hi).unwrap_or(Ordering::Equal))
    });
    let mut out: Vec<RangeEntry> = Vec::with_capacity(entries.len());
    for entry in entries {
        if let Some(prev) = out.last_mut() {
            let cmp = prev.hi.cmp_same_domain(&entry.lo)?;
            match cmp {
                Ordering::Greater => {
                    if reject_overlap {
                        return None;
                    }
                }
                Ordering::Equal if prev.val == entry.val => {
                    prev.hi = entry.hi;
                    continue;
                }
                _ => {}
            }
        }
        out.push(entry);
    }
    Some(out)
}

fn parse_rangemap_term(term: &Term, table: &SymbolTable) -> RangeParseResult {
    let mut raw_entries = Vec::new();
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Bottom { .. } => return RangeParseResult::Bottom,
            TermKind::Application { symbol, args } => {
                if args.is_empty() && is_hook_named(symbol, "RANGEMAP.unit") {
                    continue;
                }
                if args.len() == 2 && is_hook_named(symbol, "RANGEMAP.elementRng") {
                    match parse_range_term(&args[0], table) {
                        RangeTermParse::Range(lo, hi) => {
                            if lo.cmp_same_domain(&hi) != Some(Ordering::Less) {
                                return RangeParseResult::Bottom;
                            }
                            raw_entries.push(RangeEntry {
                                lo,
                                hi,
                                val: args[1].clone(),
                            });
                            continue;
                        }
                        RangeTermParse::Invalid => return RangeParseResult::Bottom,
                        RangeTermParse::Symbolic => return RangeParseResult::Symbolic,
                    }
                }
                if args.len() == 2 && is_hook_named(symbol, "RANGEMAP.concat") {
                    stack.push(&args[1]);
                    stack.push(&args[0]);
                    continue;
                }
                return RangeParseResult::Symbolic;
            }
            _ => return RangeParseResult::Symbolic,
        }
    }
    match merge_range_entries(raw_entries, true) {
        Some(merged) => RangeParseResult::Valid(merged),
        None => RangeParseResult::Bottom,
    }
}

fn extract_rangemap_choice_arg(term: &Term) -> Option<&Term> {
    if let TermKind::Application { symbol, args } = term.kind()
        && args.len() == 1
        && is_hook_named(symbol, "RANGEMAP.choice")
    {
        return Some(&args[0]);
    }
    None
}

fn range_entries_same(a: &[RangeEntry], b: &[RangeEntry]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(ea, eb)| {
            ea.lo.cmp_same_domain(&eb.lo) == Some(Ordering::Equal)
                && ea.hi.cmp_same_domain(&eb.hi) == Some(Ordering::Equal)
                && ea.val == eb.val
        })
}

fn range_entries_disjoint(a: &[RangeEntry], b: &[RangeEntry]) -> bool {
    for ea in a {
        for eb in b {
            let Some(c1) = ea.hi.cmp_same_domain(&eb.lo) else {
                return false;
            };
            let Some(c2) = eb.hi.cmp_same_domain(&ea.lo) else {
                return false;
            };
            if c1 == Ordering::Greater && c2 == Ordering::Greater {
                return false;
            }
        }
    }
    true
}

fn rangemap_key_inner_sort(entries: &[RangeEntry]) -> Option<SortId> {
    let first = entries.first()?;
    let raw = first.lo.raw();
    match raw.kind() {
        TermKind::Injection { from, .. } => Some(*from),
        _ => Some(raw.sort()),
    }
}

fn check_choice_vs_term_apart(map_arg: &Term, other: &Term, table: &SymbolTable) -> Apartness {
    let RangeParseResult::Valid(entries) = parse_rangemap_term(map_arg, table) else {
        return Apartness::Unknown;
    };
    if entries.is_empty() {
        return Apartness::Unknown;
    }
    if let RangeKeyParse::Key(k) = RangeKey::from_term(other, table) {
        for e in &entries {
            let Some(c1) = e.lo.cmp_same_domain(&k) else {
                return Apartness::Unknown;
            };
            let Some(c2) = k.cmp_same_domain(&e.hi) else {
                return Apartness::Unknown;
            };
            if c1 != Ordering::Greater && c2 == Ordering::Less {
                return Apartness::Unknown;
            }
        }
        return Apartness::Apart;
    }
    if let TermKind::Injection { from, .. } = other.kind()
        && let Some(key_sort) = rangemap_key_inner_sort(&entries)
        && !table.is_subsort(*from, key_sort)
        && !table.is_subsort(key_sort, *from)
    {
        return Apartness::Apart;
    }
    Apartness::Unknown
}

pub(crate) fn is_valid_defined_rangemap(term: &Term, table: &SymbolTable) -> bool {
    matches!(
        parse_rangemap_term(term, table),
        RangeParseResult::Valid(entries) if entries.iter().all(|e| e.val.is_ceil_free())
    )
}

pub(crate) fn is_nonempty_valid_rangemap(term: &Term, table: &SymbolTable) -> bool {
    matches!(
        parse_rangemap_term(term, table),
        RangeParseResult::Valid(entries)
            if !entries.is_empty() && entries.iter().all(|e| e.val.is_ceil_free())
    )
}

pub(crate) fn rangemap_choice_apartness(
    left: &Term,
    right: &Term,
    table: &SymbolTable,
) -> Apartness {
    match (
        extract_rangemap_choice_arg(left),
        extract_rangemap_choice_arg(right),
    ) {
        (Some(ma), Some(mb)) => {
            let (RangeParseResult::Valid(ea), RangeParseResult::Valid(eb)) = (
                parse_rangemap_term(ma, table),
                parse_rangemap_term(mb, table),
            ) else {
                return Apartness::Unknown;
            };
            if ea.is_empty() || eb.is_empty() {
                return Apartness::Unknown;
            }
            if range_entries_same(&ea, &eb) {
                return Apartness::Equal;
            }
            if range_entries_disjoint(&ea, &eb) {
                return Apartness::Apart;
            }
            Apartness::Unknown
        }
        (Some(m), None) => check_choice_vs_term_apart(m, right, table),
        (None, Some(m)) => check_choice_vs_term_apart(m, left, table),
        (None, None) => Apartness::Unknown,
    }
}

fn find_hooked_symbol_for_sort(
    table: &SymbolTable,
    hook_name: &str,
    result_sort: SortId,
) -> Option<Symbol> {
    let target_id: HookId = kayo_hooks::lookup_hook(hook_name)?.id;
    let total = table.symbol_count();
    for idx in 0..total {
        let Ok(raw) = u32::try_from(idx) else {
            break;
        };
        if let Some(sym) = table.symbol(crate::native::symbol::SymbolId::new(raw))
            && sym.hook() == Some(target_id)
            && sym.result_sort() == result_sort
        {
            return Some(sym.clone());
        }
    }
    None
}

fn build_range_term(lo: &RangeKey, hi: &RangeKey, table: &SymbolTable) -> Option<Term> {
    let range_sym = table.symbol_by_name("LblRangeMap'Coln'Range")?.clone();
    Some(Term::application(
        range_sym,
        [lo.raw().clone(), hi.raw().clone()],
    ))
}

fn rebuild_rangemap_term(
    entries: &[RangeEntry],
    result_sort: SortId,
    table: &SymbolTable,
) -> Option<Term> {
    let unit_sym = find_hooked_symbol_for_sort(table, "RANGEMAP.unit", result_sort)?;
    if entries.is_empty() {
        return Some(Term::application(unit_sym, []));
    }
    let elem_sym = find_hooked_symbol_for_sort(table, "RANGEMAP.elementRng", result_sort)?;
    let concat_sym = find_hooked_symbol_for_sort(table, "RANGEMAP.concat", result_sort)?;
    let mut parts = Vec::with_capacity(entries.len());
    for entry in entries {
        let rng = build_range_term(&entry.lo, &entry.hi, table)?;
        parts.push(Term::application(elem_sym.clone(), [rng, entry.val.clone()]));
    }
    let mut iter = parts.into_iter();
    let mut acc = iter.next()?;
    for next in iter {
        acc = Term::application(concat_sym.clone(), [acc, next]);
    }
    Some(acc)
}

fn subtract_range(entries: &[RangeEntry], cut_lo: &RangeKey, cut_hi: &RangeKey) -> Option<Vec<RangeEntry>> {
    let mut out = Vec::with_capacity(entries.len() + 1);
    for entry in entries {
        let hi_le_cut_lo = entry.hi.cmp_same_domain(cut_lo)? != Ordering::Greater;
        let cut_hi_le_lo = cut_hi.cmp_same_domain(&entry.lo)? != Ordering::Greater;
        if hi_le_cut_lo || cut_hi_le_lo {
            out.push(entry.clone());
            continue;
        }
        if entry.lo.cmp_same_domain(cut_lo)? == Ordering::Less {
            out.push(RangeEntry {
                lo: entry.lo.clone(),
                hi: cut_lo.clone(),
                val: entry.val.clone(),
            });
        }
        if cut_hi.cmp_same_domain(&entry.hi)? == Ordering::Less {
            out.push(RangeEntry {
                lo: cut_hi.clone(),
                hi: entry.hi.clone(),
                val: entry.val.clone(),
            });
        }
    }
    Some(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "complete RANGEMAP.* pure hook dispatch table"
)]
pub(crate) fn eval_rangemap_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    table: &SymbolTable,
) -> HookEval {
    match (name, args) {
        ("RANGEMAP.elementRng", [rng, _]) => match parse_range_term(rng, table) {
            RangeTermParse::Invalid => HookEval::Result(Term::bottom(result_sort)),
            RangeTermParse::Range(lo, hi)
                if lo.cmp_same_domain(&hi) != Some(Ordering::Less) =>
            {
                HookEval::Result(Term::bottom(result_sort))
            }
            _ => HookEval::Symbolic,
        },
        ("RANGEMAP.concat", [a, b]) => match (parse_rangemap_term(a, table), parse_rangemap_term(b, table)) {
            (RangeParseResult::Bottom, _) | (_, RangeParseResult::Bottom) => {
                HookEval::Result(Term::bottom(result_sort))
            }
            (RangeParseResult::Valid(ea), RangeParseResult::Valid(eb)) => {
                if ea.is_empty() {
                    return HookEval::Result(b.clone());
                }
                if eb.is_empty() {
                    return HookEval::Result(a.clone());
                }
                let mut combined = ea;
                combined.extend(eb);
                if merge_range_entries(combined, true).is_none() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("RANGEMAP.in_keys", [key, map]) => {
            let k = match RangeKey::from_term(key, table) {
                RangeKeyParse::Key(k) => k,
                RangeKeyParse::InvalidDomain => {
                    return match parse_rangemap_term(map, table) {
                        RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                        RangeParseResult::Valid(_) => {
                            HookEval::Result(Term::bool_literal(result_sort, false))
                        }
                        RangeParseResult::Symbolic => HookEval::Symbolic,
                    };
                }
                RangeKeyParse::Symbolic => return HookEval::Symbolic,
            };
            match parse_rangemap_term(map, table) {
                RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                RangeParseResult::Symbolic => HookEval::Symbolic,
                RangeParseResult::Valid(entries) => {
                    for e in &entries {
                        let Some(c1) = e.lo.cmp_same_domain(&k) else {
                            return HookEval::Symbolic;
                        };
                        let Some(c2) = k.cmp_same_domain(&e.hi) else {
                            return HookEval::Symbolic;
                        };
                        if c1 != Ordering::Greater && c2 == Ordering::Less {
                            return HookEval::Result(Term::bool_literal(result_sort, true));
                        }
                    }
                    HookEval::Result(Term::bool_literal(result_sort, false))
                }
            }
        }
        ("RANGEMAP.lookup", [map, key]) => {
            let k = match RangeKey::from_term(key, table) {
                RangeKeyParse::Key(k) => k,
                RangeKeyParse::InvalidDomain => {
                    return match parse_rangemap_term(map, table) {
                        RangeParseResult::Bottom | RangeParseResult::Valid(_) => {
                            HookEval::Result(Term::bottom(result_sort))
                        }
                        RangeParseResult::Symbolic => HookEval::Symbolic,
                    };
                }
                RangeKeyParse::Symbolic => return HookEval::Symbolic,
            };
            match parse_rangemap_term(map, table) {
                RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                RangeParseResult::Symbolic => HookEval::Symbolic,
                RangeParseResult::Valid(entries) => {
                    for e in &entries {
                        let Some(c1) = e.lo.cmp_same_domain(&k) else {
                            return HookEval::Symbolic;
                        };
                        let Some(c2) = k.cmp_same_domain(&e.hi) else {
                            return HookEval::Symbolic;
                        };
                        if c1 != Ordering::Greater && c2 == Ordering::Less {
                            return HookEval::Result(e.val.clone());
                        }
                    }
                    HookEval::Result(Term::bottom(result_sort))
                }
            }
        }
        ("RANGEMAP.lookupOrDefault", [map, key, default_val]) => {
            let k = match RangeKey::from_term(key, table) {
                RangeKeyParse::Key(k) => k,
                RangeKeyParse::InvalidDomain => {
                    return match parse_rangemap_term(map, table) {
                        RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                        RangeParseResult::Valid(_) => HookEval::Result(default_val.clone()),
                        RangeParseResult::Symbolic => HookEval::Symbolic,
                    };
                }
                RangeKeyParse::Symbolic => return HookEval::Symbolic,
            };
            match parse_rangemap_term(map, table) {
                RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                RangeParseResult::Symbolic => HookEval::Symbolic,
                RangeParseResult::Valid(entries) => {
                    for e in &entries {
                        let Some(c1) = e.lo.cmp_same_domain(&k) else {
                            return HookEval::Symbolic;
                        };
                        let Some(c2) = k.cmp_same_domain(&e.hi) else {
                            return HookEval::Symbolic;
                        };
                        if c1 != Ordering::Greater && c2 == Ordering::Less {
                            return HookEval::Result(e.val.clone());
                        }
                    }
                    HookEval::Result(default_val.clone())
                }
            }
        }
        ("RANGEMAP.find_range", [map, key]) => {
            let k = match RangeKey::from_term(key, table) {
                RangeKeyParse::Key(k) => k,
                RangeKeyParse::InvalidDomain => {
                    return match parse_rangemap_term(map, table) {
                        RangeParseResult::Bottom | RangeParseResult::Valid(_) => {
                            HookEval::Result(Term::bottom(result_sort))
                        }
                        RangeParseResult::Symbolic => HookEval::Symbolic,
                    };
                }
                RangeKeyParse::Symbolic => return HookEval::Symbolic,
            };
            match parse_rangemap_term(map, table) {
                RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                RangeParseResult::Symbolic => HookEval::Symbolic,
                RangeParseResult::Valid(entries) => {
                    for e in &entries {
                        let Some(c1) = e.lo.cmp_same_domain(&k) else {
                            return HookEval::Symbolic;
                        };
                        let Some(c2) = k.cmp_same_domain(&e.hi) else {
                            return HookEval::Symbolic;
                        };
                        if c1 != Ordering::Greater && c2 == Ordering::Less {
                            return match build_range_term(&e.lo, &e.hi, table) {
                                Some(rng) => HookEval::Result(rng),
                                None => HookEval::Symbolic,
                            };
                        }
                    }
                    HookEval::Result(Term::bottom(result_sort))
                }
            }
        }
        ("RANGEMAP.size", [map]) => match parse_rangemap_term(map, table) {
            RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
            RangeParseResult::Symbolic => HookEval::Symbolic,
            RangeParseResult::Valid(entries) => {
                HookEval::Result(Term::int_literal(result_sort, entries.len()))
            }
        },
        ("RANGEMAP.choice", [map]) => match parse_rangemap_term(map, table) {
            RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
            RangeParseResult::Symbolic => HookEval::Symbolic,
            RangeParseResult::Valid(entries) => {
                if entries.is_empty() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                if entries.len() > 1 {
                    return HookEval::Symbolic;
                }
                let first = &entries[0];
                if !first.val.is_ceil_free() {
                    return HookEval::Symbolic;
                }
                match build_range_term(&first.lo, &first.hi, table) {
                    Some(rng) => HookEval::Result(rng),
                    None => HookEval::Symbolic,
                }
            }
        },
        ("RANGEMAP.keys", [map]) => match parse_rangemap_term(map, table) {
            RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
            RangeParseResult::Symbolic => HookEval::Symbolic,
            RangeParseResult::Valid(entries) => {
                let elem_sort = table.sort_by_name("SortKItem").map(SortRef::id);
                let mut set_elems = Vec::with_capacity(entries.len());
                for e in &entries {
                    let Some(rng) = build_range_term(&e.lo, &e.hi, table) else {
                        return HookEval::Symbolic;
                    };
                    let item = match elem_sort {
                        Some(ki) if ki != rng.sort() => Term::injection(rng.sort(), ki, rng),
                        _ => rng,
                    };
                    set_elems.push(item);
                }
                set_elems.sort_by(cmp_term);
                HookEval::Result(Term::builtin_set(result_sort, set_elems))
            }
        },
        ("RANGEMAP.keys_list", [map]) => match parse_rangemap_term(map, table) {
            RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
            RangeParseResult::Valid(entries) if entries.len() <= 1 => {
                let elem_sort = table.sort_by_name("SortKItem").map(SortRef::id);
                let mut list_items = Vec::with_capacity(entries.len());
                for e in &entries {
                    if !e.val.is_ceil_free() {
                        return HookEval::Symbolic;
                    }
                    let Some(rng) = build_range_term(&e.lo, &e.hi, table) else {
                        return HookEval::Symbolic;
                    };
                    let item = match elem_sort {
                        Some(ki) if ki != rng.sort() => Term::injection(rng.sort(), ki, rng),
                        _ => rng,
                    };
                    list_items.push(item);
                }
                HookEval::Result(Term::builtin_list(result_sort, list_items))
            }
            RangeParseResult::Symbolic | RangeParseResult::Valid(_) => HookEval::Symbolic,
        },
        ("RANGEMAP.values", [map]) => match parse_rangemap_term(map, table) {
            RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
            RangeParseResult::Valid(entries)
                if entries.len() <= 1 || entries.windows(2).all(|w| w[0].val == w[1].val) =>
            {
                let vals: Vec<Term> = entries.into_iter().map(|e| e.val).collect();
                HookEval::Result(Term::builtin_list(result_sort, vals))
            }
            RangeParseResult::Symbolic | RangeParseResult::Valid(_) => HookEval::Symbolic,
        },
        ("RANGEMAP.updateRng", [map, rng, val]) => {
            let (lo, hi) = match parse_range_term(rng, table) {
                RangeTermParse::Range(lo, hi) => (lo, hi),
                RangeTermParse::Invalid => return HookEval::Result(Term::bottom(result_sort)),
                RangeTermParse::Symbolic => return HookEval::Symbolic,
            };
            if lo.cmp_same_domain(&hi) != Some(Ordering::Less) {
                return HookEval::Result(Term::bottom(result_sort));
            }
            match parse_rangemap_term(map, table) {
                RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                RangeParseResult::Symbolic => HookEval::Symbolic,
                RangeParseResult::Valid(entries) => {
                    let Some(mut remaining) = subtract_range(&entries, &lo, &hi) else {
                        return HookEval::Symbolic;
                    };
                    remaining.push(RangeEntry {
                        lo,
                        hi,
                        val: val.clone(),
                    });
                    let Some(merged) = merge_range_entries(remaining, true) else {
                        return HookEval::Symbolic;
                    };
                    match rebuild_rangemap_term(&merged, result_sort, table) {
                        Some(rebuilt) => HookEval::Result(rebuilt),
                        None => HookEval::Symbolic,
                    }
                }
            }
        }
        ("RANGEMAP.removeRng", [map, rng]) => {
            let (lo, hi) = match parse_range_term(rng, table) {
                RangeTermParse::Range(lo, hi) => (lo, hi),
                RangeTermParse::Invalid => return HookEval::Result(Term::bottom(result_sort)),
                RangeTermParse::Symbolic => return HookEval::Symbolic,
            };
            match parse_rangemap_term(map, table) {
                RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                RangeParseResult::Symbolic => HookEval::Symbolic,
                RangeParseResult::Valid(entries) => {
                    if lo.cmp_same_domain(&hi) != Some(Ordering::Less) {
                        return HookEval::Result(map.clone());
                    }
                    let Some(remaining) = subtract_range(&entries, &lo, &hi) else {
                        return HookEval::Symbolic;
                    };
                    let Some(merged) = merge_range_entries(remaining, true) else {
                        return HookEval::Symbolic;
                    };
                    match rebuild_rangemap_term(&merged, result_sort, table) {
                        Some(rebuilt) => HookEval::Result(rebuilt),
                        None => HookEval::Symbolic,
                    }
                }
            }
        }
        ("RANGEMAP.removeAll", [map, set]) => {
            let TermKind::BuiltinSet { elements, .. } = set.kind() else {
                return HookEval::Symbolic;
            };
            match parse_rangemap_term(map, table) {
                RangeParseResult::Bottom => HookEval::Result(Term::bottom(result_sort)),
                RangeParseResult::Symbolic => HookEval::Symbolic,
                RangeParseResult::Valid(mut entries) => {
                    for elem in elements {
                        let (lo, hi) = match parse_range_term(elem, table) {
                            RangeTermParse::Range(lo, hi) => (lo, hi),
                            RangeTermParse::Invalid => {
                                return HookEval::Result(Term::bottom(result_sort));
                            }
                            RangeTermParse::Symbolic => return HookEval::Symbolic,
                        };
                        if lo.cmp_same_domain(&hi) == Some(Ordering::Less) {
                            let Some(next) = subtract_range(&entries, &lo, &hi) else {
                                return HookEval::Symbolic;
                            };
                            entries = next;
                        }
                    }
                    let Some(merged) = merge_range_entries(entries, true) else {
                        return HookEval::Symbolic;
                    };
                    match rebuild_rangemap_term(&merged, result_sort, table) {
                        Some(rebuilt) => HookEval::Result(rebuilt),
                        None => HookEval::Symbolic,
                    }
                }
            }
        }
        ("RANGEMAP.updateAll", [m1, m2]) => {
            match (parse_rangemap_term(m1, table), parse_rangemap_term(m2, table)) {
                (RangeParseResult::Bottom, _) | (_, RangeParseResult::Bottom) => {
                    HookEval::Result(Term::bottom(result_sort))
                }
                (RangeParseResult::Valid(mut e1), RangeParseResult::Valid(e2)) => {
                    for entry in &e2 {
                        let Some(next) = subtract_range(&e1, &entry.lo, &entry.hi) else {
                            return HookEval::Symbolic;
                        };
                        e1 = next;
                    }
                    e1.extend(e2);
                    let Some(merged) = merge_range_entries(e1, true) else {
                        return HookEval::Symbolic;
                    };
                    match rebuild_rangemap_term(&merged, result_sort, table) {
                        Some(rebuilt) => HookEval::Result(rebuilt),
                        None => HookEval::Symbolic,
                    }
                }
                _ => HookEval::Symbolic,
            }
        }
        ("RANGEMAP.difference", [m1, m2]) => {
            match (parse_rangemap_term(m1, table), parse_rangemap_term(m2, table)) {
                (RangeParseResult::Bottom, _) | (_, RangeParseResult::Bottom) => {
                    HookEval::Result(Term::bottom(result_sort))
                }
                (RangeParseResult::Valid(mut e1), RangeParseResult::Valid(e2)) => {
                    for entry in &e2 {
                        let mut next = Vec::with_capacity(e1.len() + 1);
                        for existing in &e1 {
                            if existing.val == entry.val {
                                let Some(sub) = subtract_range(
                                    std::slice::from_ref(existing),
                                    &entry.lo,
                                    &entry.hi,
                                ) else {
                                    return HookEval::Symbolic;
                                };
                                next.extend(sub);
                            } else {
                                next.push(existing.clone());
                            }
                        }
                        e1 = next;
                    }
                    let Some(merged) = merge_range_entries(e1, true) else {
                        return HookEval::Symbolic;
                    };
                    match rebuild_rangemap_term(&merged, result_sort, table) {
                        Some(rebuilt) => HookEval::Result(rebuilt),
                        None => HookEval::Symbolic,
                    }
                }
                _ => HookEval::Symbolic,
            }
        }
        ("RANGEMAP.inclusion", [m1, m2]) => {
            match (parse_rangemap_term(m1, table), parse_rangemap_term(m2, table)) {
                (RangeParseResult::Bottom, _) | (_, RangeParseResult::Bottom) => {
                    HookEval::Result(Term::bottom(result_sort))
                }
                (RangeParseResult::Valid(e1), RangeParseResult::Valid(e2)) => {
                    for a in &e1 {
                        let covered = e2.iter().any(|b| {
                            b.val == a.val
                                && b.lo.cmp_same_domain(&a.lo).is_some_and(|c| c != Ordering::Greater)
                                && a.hi.cmp_same_domain(&b.hi).is_some_and(|c| c != Ordering::Greater)
                        });
                        if !covered {
                            return HookEval::Result(Term::bool_literal(result_sort, false));
                        }
                    }
                    HookEval::Result(Term::bool_literal(result_sort, true))
                }
                _ => HookEval::Symbolic,
            }
        }
        _ => HookEval::Symbolic,
    }
}

fn gcd_small(a: &SmallInt, b: &SmallInt) -> SmallInt {
    let mut x = a.abs();
    let mut y = b.abs();
    while !y.is_zero() {
        let Ok(rem) = x.emod(&y) else {
            return SmallInt::ONE;
        };
        x = y;
        y = rem;
    }
    if x.is_zero() { SmallInt::ONE } else { x }
}

fn normalize_rat(num: SmallInt, den: SmallInt) -> Option<(SmallInt, SmallInt)> {
    if den.is_zero() {
        return None;
    }
    let (n, d) = if den.is_negative() {
        (SmallInt::ZERO.sub(&num), SmallInt::ZERO.sub(&den))
    } else {
        (num, den)
    };
    let g = gcd_small(&n, &d);
    Some((n.tdiv(&g).ok()?, d.tdiv(&g).ok()?))
}

/// A `Rat` value in the canonical form of `rat.md`.
struct CanonicalRat {
    num: SmallInt,
    den: SmallInt,
    int_sort: SortId,
    ctor: Option<Symbol>,
}

/// Reads a canonical `Rat`: `inj{SortInt, SortRat}(N)` as `N / 1`, or `<I, J>Rat` with
/// `I ≠ 0`, `J ≥ 2`, and `gcd(I, J) = 1`.
///
/// Any other shape is left to the `rat.md` rules, whose `==Rat` is syntactic.
fn parse_rat_term(term: &Term) -> Option<CanonicalRat> {
    match term.kind() {
        TermKind::Injection { child, .. } => {
            let TermKind::Int(num) = child.kind() else {
                return None;
            };
            Some(CanonicalRat {
                num: num.clone(),
                den: SmallInt::ONE,
                int_sort: child.sort(),
                ctor: None,
            })
        }
        TermKind::Application { symbol, args } => {
            let [num_term, den_term] = &args[..] else {
                return None;
            };
            let (TermKind::Int(num), TermKind::Int(den)) = (num_term.kind(), den_term.kind())
            else {
                return None;
            };
            let canonical = is_rat_constructor_shape(symbol)
                && num_term.sort() == den_term.sort()
                && !num.is_zero()
                && *den > SmallInt::ONE
                && gcd_small(num, den) == SmallInt::ONE;
            canonical.then(|| CanonicalRat {
                num: num.clone(),
                den: den.clone(),
                int_sort: num_term.sort(),
                ctor: Some(symbol.clone()),
            })
        }
        _ => None,
    }
}

fn is_rat_constructor_shape(symbol: &Symbol) -> bool {
    symbol.arity() == 2
        && symbol.is_constructor()
        && !symbol.is_function()
        && !symbol.is_hooked()
        && !symbol.is_overloaded()
}

/// Resolves the `syntax Rat ::= "<" Int "," Int ">Rat"` constructor: the unique non-hooked
/// constructor `Int × Int → Rat`.
fn resolve_rat_constructor(table: &SymbolTable, int_sort: SortId, rat_sort: SortId) -> Option<Symbol> {
    let mut candidates = table.symbols().iter().filter(|symbol| {
        is_rat_constructor_shape(symbol)
            && symbol.result_sort() == rat_sort
            && symbol.arg_sorts() == [int_sort, int_sort]
    });
    let ctor = candidates.next()?;
    candidates.next().is_none().then(|| ctor.clone())
}

/// Target sorts and constructor for a `Rat` hook result.
struct RatShape<'a> {
    rat_sort: SortId,
    int_sort: SortId,
    ctor: Option<Symbol>,
    table: &'a SymbolTable,
}

impl RatShape<'_> {
    /// Builds the canonical form of `num / den`: `inj{SortInt, SortRat}(n)` when the reduced
    /// denominator is `1` (`makeRat(0, J) => 0`, `makeRat(I, J, D) => I /Int D` when `J ==Int D`),
    /// and `<n, d>Rat` otherwise.
    fn result(&self, num: SmallInt, den: SmallInt) -> HookEval {
        let Some((n, d)) = normalize_rat(num, den) else {
            return HookEval::Result(Term::bottom(self.rat_sort));
        };
        if d == SmallInt::ONE {
            return HookEval::Result(Term::injection(
                self.int_sort,
                self.rat_sort,
                Term::int_literal(self.int_sort, n),
            ));
        }
        let Some(ctor) = self
            .ctor
            .clone()
            .or_else(|| resolve_rat_constructor(self.table, self.int_sort, self.rat_sort))
        else {
            return HookEval::Symbolic;
        };
        HookEval::Result(Term::application(
            ctor,
            [Term::int_literal(self.int_sort, n), Term::int_literal(self.int_sort, d)],
        ))
    }
}

pub(crate) fn eval_rat_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    table: &SymbolTable,
) -> HookEval {
    match (name, args) {
        ("RAT.pow", [base_term, exp_term]) => {
            let (Some(base), TermKind::Int(exp_val)) = (parse_rat_term(base_term), exp_term.kind())
            else {
                return HookEval::Symbolic;
            };
            if base_term.sort() != result_sort {
                return HookEval::Symbolic;
            }
            let shape = RatShape {
                rat_sort: result_sort,
                int_sort: base.int_sort,
                ctor: base.ctor,
                table,
            };
            if exp_val.is_negative() {
                if base.num.is_zero() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                let pos_exp = exp_val.abs();
                let (Ok(num), Ok(den)) = (base.den.pow(&pos_exp), base.num.pow(&pos_exp)) else {
                    return HookEval::Symbolic;
                };
                return shape.result(num, den);
            }
            let (Ok(num), Ok(den)) = (base.num.pow(exp_val), base.den.pow(exp_val)) else {
                return HookEval::Symbolic;
            };
            shape.result(num, den)
        }
        (op, [lhs_term, rhs_term]) => {
            let (Some(lhs_rat), Some(rhs_rat)) = (parse_rat_term(lhs_term), parse_rat_term(rhs_term))
            else {
                return HookEval::Symbolic;
            };
            let rat_sort = lhs_term.sort();
            if rhs_term.sort() != rat_sort || lhs_rat.int_sort != rhs_rat.int_sort {
                return HookEval::Symbolic;
            }
            let shape = RatShape {
                rat_sort,
                int_sort: lhs_rat.int_sort,
                ctor: lhs_rat.ctor.or(rhs_rat.ctor),
                table,
            };
            let (n1, d1, n2, d2) = (lhs_rat.num, lhs_rat.den, rhs_rat.num, rhs_rat.den);
            let lhs = n1.mul(&d2);
            let rhs = n2.mul(&d1);
            let arithmetic = matches!(
                op,
                "RAT.add" | "RAT.sub" | "RAT.mul" | "RAT.div" | "RAT.min" | "RAT.max"
            );
            if arithmetic && result_sort != rat_sort {
                return HookEval::Symbolic;
            }
            match op {
                "RAT.add" => shape.result(lhs.add(&rhs), d1.mul(&d2)),
                "RAT.sub" => shape.result(lhs.sub(&rhs), d1.mul(&d2)),
                "RAT.mul" => shape.result(n1.mul(&n2), d1.mul(&d2)),
                "RAT.div" => {
                    if n2.is_zero() {
                        return HookEval::Result(Term::bottom(result_sort));
                    }
                    shape.result(n1.mul(&d2), d1.mul(&n2))
                }
                "RAT.eq" => HookEval::Result(Term::bool_literal(result_sort, lhs == rhs)),
                "RAT.ne" => HookEval::Result(Term::bool_literal(result_sort, lhs != rhs)),
                "RAT.lt" => HookEval::Result(Term::bool_literal(result_sort, lhs < rhs)),
                "RAT.le" => HookEval::Result(Term::bool_literal(result_sort, lhs <= rhs)),
                "RAT.gt" => HookEval::Result(Term::bool_literal(result_sort, lhs > rhs)),
                "RAT.ge" => HookEval::Result(Term::bool_literal(result_sort, lhs >= rhs)),
                "RAT.min" => {
                    let (num, den) = if lhs <= rhs { (n1, d1) } else { (n2, d2) };
                    shape.result(num, den)
                }
                "RAT.max" => {
                    let (num, den) = if lhs >= rhs { (n1, d1) } else { (n2, d2) };
                    shape.result(num, den)
                }
                _ => HookEval::Symbolic,
            }
        }
        _ => HookEval::Symbolic,
    }
}

#[cfg(test)]
mod rat_tests {
    use super::eval_rat_hook;
    use crate::native::hooks_eval::HookEval;
    use crate::native::symbol::{DefinitionEpoch, SortId, Symbol, SymbolFlags, SymbolTable};
    use crate::native::term::{Term, TermKind};

    struct RatFx {
        table: SymbolTable,
        int: SortId,
        boolean: SortId,
        rat_sort: SortId,
        rat: Symbol,
    }

    fn fx() -> RatFx {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let int = table.intern_sort("SortInt").id();
        let boolean = table.intern_sort("SortBool").id();
        let rat_sort = table.intern_sort("SortRat").id();
        let rat = table.intern_symbol("Lblrat", &[int, int], rat_sort, SymbolFlags::CONSTRUCTOR, None);
        RatFx {
            table,
            int,
            boolean,
            rat_sort,
            rat,
        }
    }

    fn q(fx: &RatFx, n: i64, d: i64) -> Term {
        Term::application(
            fx.rat.clone(),
            [Term::int_literal(fx.int, n), Term::int_literal(fx.int, d)],
        )
    }

    fn int(fx: &RatFx, n: i64) -> Term {
        Term::injection(fx.int, fx.rat_sort, Term::int_literal(fx.int, n))
    }

    fn eval(fx: &RatFx, op: &str, l: &Term, r: &Term) -> HookEval {
        eval_rat_hook(op, fx.rat_sort, &[l.clone(), r.clone()], &fx.table)
    }

    fn value(fx: &RatFx, op: &str, l: &Term, r: &Term) -> Term {
        match eval(fx, op, l, r) {
            HookEval::Result(t) => t,
            other => panic!("{op} did not evaluate: {other:?}"),
        }
    }

    fn truth(fx: &RatFx, op: &str, l: &Term, r: &Term) -> bool {
        match eval_rat_hook(op, fx.boolean, &[l.clone(), r.clone()], &fx.table) {
            HookEval::Result(t) => match t.kind() {
                TermKind::Bool(b) => *b,
                other => panic!("{op} returned non-bool {other:?}"),
            },
            other => panic!("{op} did not evaluate: {other:?}"),
        }
    }

    #[test]
    fn rat_comparisons_on_canonical_values() {
        let fx = fx();
        let minus_half = q(&fx, -1, 2);
        let third = q(&fx, 1, 3);
        assert!(truth(&fx, "RAT.lt", &minus_half, &third), "-1/2 < 1/3");
        assert!(!truth(&fx, "RAT.gt", &minus_half, &third));
        assert!(truth(&fx, "RAT.le", &minus_half, &third));
        assert!(!truth(&fx, "RAT.ge", &minus_half, &third));
        assert!(truth(&fx, "RAT.gt", &third, &minus_half));
        assert!(truth(&fx, "RAT.eq", &minus_half, &q(&fx, -1, 2)));
        assert!(truth(&fx, "RAT.lt", &q(&fx, -2, 3), &q(&fx, -1, 3)), "-2/3 < -1/3");
        assert!(truth(&fx, "RAT.gt", &int(&fx, 1), &third), "1 > 1/3");
        assert!(truth(&fx, "RAT.eq", &int(&fx, 0), &int(&fx, 0)));
        assert!(truth(&fx, "RAT.ne", &int(&fx, 1), &third));
    }

    #[test]
    fn rat_non_canonical_inputs_stay_symbolic() {
        let fx = fx();
        let third = q(&fx, 1, 3);
        for non_canonical in [q(&fx, 1, -2), q(&fx, 2, 4), q(&fx, 2, 2), q(&fx, 3, 1), q(&fx, 0, 5)]
        {
            assert!(
                matches!(eval(&fx, "RAT.add", &non_canonical, &third), HookEval::Symbolic),
                "non-canonical {non_canonical:?} must be left to the rat.md rules"
            );
            assert!(matches!(
                eval_rat_hook("RAT.eq", fx.boolean, &[non_canonical, third.clone()], &fx.table),
                HookEval::Symbolic
            ));
        }
    }

    #[test]
    fn rat_results_are_canonical() {
        let fx = fx();
        let half = q(&fx, 1, 2);
        assert_eq!(value(&fx, "RAT.add", &half, &half), int(&fx, 1), "1/2 + 1/2 = 1");
        assert_eq!(value(&fx, "RAT.sub", &half, &half), int(&fx, 0), "1/2 - 1/2 = 0");
        assert_eq!(value(&fx, "RAT.mul", &half, &int(&fx, 4)), int(&fx, 2), "1/2 * 4 = 2");
        assert_eq!(
            value(&fx, "RAT.add", &q(&fx, 1, 3), &q(&fx, 1, 6)),
            half,
            "1/3 + 1/6 = 1/2"
        );
        assert_eq!(
            value(&fx, "RAT.div", &int(&fx, 1), &int(&fx, 2)),
            half,
            "1 / 2 resolves the <_,_>Rat constructor from the symbol table"
        );
        assert_eq!(value(&fx, "RAT.div", &int(&fx, 2), &int(&fx, 1)), int(&fx, 2));
        assert_eq!(value(&fx, "RAT.div", &int(&fx, -1), &int(&fx, -2)), half);
        assert!(matches!(
            value(&fx, "RAT.div", &half, &int(&fx, 0)).kind(),
            TermKind::Bottom { .. }
        ));
        let exp = |n: i64| Term::int_literal(fx.int, n);
        assert_eq!(value(&fx, "RAT.pow", &half, &exp(0)), int(&fx, 1), "X ^Rat 0 = 1");
        assert_eq!(value(&fx, "RAT.pow", &half, &exp(-2)), int(&fx, 4), "(1/2) ^Rat -2 = 4");
        assert_eq!(value(&fx, "RAT.pow", &half, &exp(2)), q(&fx, 1, 4));
    }

    #[test]
    fn rat_min_max_return_canonical_operands() {
        let fx = fx();
        let minus_half = q(&fx, -1, 2);
        let third = q(&fx, 1, 3);
        assert_eq!(value(&fx, "RAT.min", &minus_half, &third), minus_half);
        assert_eq!(value(&fx, "RAT.max", &minus_half, &third), third);
        assert_eq!(value(&fx, "RAT.max", &int(&fx, 1), &third), int(&fx, 1));
    }

    #[test]
    fn rat_constructor_resolution_fails_closed_when_ambiguous() {
        let mut fx = fx();
        let int_sort = fx.int;
        let rat_sort = fx.rat_sort;
        let _ = fx.table.intern_symbol(
            "LblotherRat",
            &[int_sort, int_sort],
            rat_sort,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        assert!(matches!(
            eval(&fx, "RAT.div", &int(&fx, 1), &int(&fx, 2)),
            HookEval::Symbolic
        ));
        assert_eq!(value(&fx, "RAT.div", &int(&fx, 4), &int(&fx, 2)), int(&fx, 2));
        assert_eq!(
            value(&fx, "RAT.add", &q(&fx, 1, 3), &q(&fx, 1, 3)),
            q(&fx, 2, 3),
            "an operand supplies the constructor"
        );
    }
}
