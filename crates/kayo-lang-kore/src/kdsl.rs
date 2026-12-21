#![forbid(unsafe_code)]
//! Sort-checked textual DSL for KORE equations.
//!
//! Every symbol is declared with `sym NAME(P, ...) : R attrs` where sorts are `V` (`SortVal`),
//! `I` (`SortInt`), `B` (`SortBool`), or `T` (`SortString`). Equations are written as
//! `LHS => RHS @PRIO [if GUARD]` or `LHS => RHS @owise`. Symbols start with an uppercase letter and
//! render as `Lbl<NAME>{}`; variables start with a lowercase letter and render as `Var<name>`
//! with their sort inferred from the argument position they occupy. Integer, string, and boolean
//! literals render as domain values of the sort expected at their position.

use kayo_kore::string::unquote_strict;
use kayo_kore::{Attributes, Identifier, Pattern, Sentence, Sort, quote_str};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::BitXor as _;

#[derive(Default)]
struct FastStrHasher(u64);

impl Hasher for FastStrHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        let mut h = self.0;
        while bytes.len() >= 8 {
            let word = u64::from_ne_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            h = h.rotate_left(5).bitxor(word).wrapping_mul(K);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let word = u64::from(u32::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]));
            h = h.rotate_left(5).bitxor(word).wrapping_mul(K);
            bytes = &bytes[4..];
        }
        for &b in bytes {
            h = h.rotate_left(5).bitxor(u64::from(b)).wrapping_mul(K);
        }
        self.0 = h;
    }
}

type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastStrHasher>>;

/// KORE sort used by the DSL.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KSort {
    /// `SortVal{}`
    Val,
    /// `SortInt{}`
    Int,
    /// `SortBool{}`
    Bool,
    /// `SortString{}`
    Str,
    /// `SortMCfg{}` (machine configurations in `KAYO-MACHINE`).
    Cfg,
}

impl KSort {
    const fn kore(self) -> &'static str {
        match self {
            Self::Val => "SortVal{}",
            Self::Int => "SortInt{}",
            Self::Bool => "SortBool{}",
            Self::Str => "SortString{}",
            Self::Cfg => "SortMCfg{}",
        }
    }

    fn kore_sort(self) -> Sort {
        use std::sync::OnceLock;
        static SORTS: OnceLock<[Sort; 5]> = OnceLock::new();
        let sorts = SORTS.get_or_init(|| {
            [
                Sort::concrete("SortVal"),
                Sort::concrete("SortInt"),
                Sort::concrete("SortBool"),
                Sort::concrete("SortString"),
                Sort::concrete("SortMCfg"),
            ]
        });
        let idx = match self {
            Self::Val => 0,
            Self::Int => 1,
            Self::Bool => 2,
            Self::Str => 3,
            Self::Cfg => 4,
        };
        sorts[idx].clone()
    }

    fn parse(tok: &str) -> Option<Self> {
        match tok {
            "V" => Some(Self::Val),
            "I" => Some(Self::Int),
            "B" => Some(Self::Bool),
            "T" => Some(Self::Str),
            "C" => Some(Self::Cfg),
            _ => None,
        }
    }
}

/// Declared symbol kind.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymKind {
    /// `constructor{}(), functional{}(), injective{}()`
    Ctor,
    /// `function{}()` (optionally `total{}()`).
    Func {
        /// Whether marked `total{}()`.
        total: bool,
    },
    /// Hooked builtin function.
    Hook {
        /// Hook name (`INT.add`).
        hook: String,
        /// Whether marked `total{}()`.
        total: bool,
    },
}

/// Symbol signature.
#[derive(Debug, Clone)]
pub struct SymSig {
    /// Parameter sorts.
    pub params: Vec<KSort>,
    /// Result sort.
    pub result: KSort,
    /// Kind.
    pub kind: SymKind,
    /// Pre-interned KORE symbol identifier (`Lbl<name>`).
    pub(crate) lbl_ident: Identifier,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Term {
    App(String, Vec<Term>),
    Var(String),
    Int(String),
    Str(String),
    RawStr(String),
    Bool(bool),
}

impl Term {
    /// Application `name(args...)` of a declared symbol.
    pub(crate) fn app(name: impl Into<String>, args: Vec<Self>) -> Self {
        Self::App(name.into(), args)
    }

    /// DSL variable `name` (sort inferred from its argument position).
    pub(crate) fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    fn heads(&self, out: &mut BTreeSet<String>) {
        if let Self::App(name, args) = self {
            out.insert(name.clone());
            for a in args {
                a.heads(out);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EqnAttr {
    Owise,
    Priority(u32),
}

struct Eqn {
    head: String,
    sort: KSort,
    lhs: Term,
    rhs: Term,
    guard: Option<Term>,
    attr: EqnAttr,
}

struct Rewrite {
    lhs: Term,
    rhs: Term,
    prio: u32,
}

/// DSL compilation unit accumulating declarations and equations.
#[derive(Default)]
pub struct Unit {
    syms: FastMap<String, SymSig>,
    order: Vec<String>,
    eqs: Vec<Eqn>,
    rewrites: Vec<Rewrite>,
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'\'' || b == b'-'
}

struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.src.get(self.pos).copied()
    }

    fn eat(&mut self, s: &str) -> bool {
        self.skip_ws();
        if self.src[self.pos..].starts_with(s.as_bytes()) {
            self.pos += s.len();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, s: &str) -> Result<(), String> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!("expected `{s}` at byte {}", self.pos))
        }
    }

    fn ident(&mut self) -> Result<String, String> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.src.len() && is_ident_byte(self.src[self.pos]) {
            self.pos += 1;
        }
        if start == self.pos {
            return Err(format!("expected identifier at byte {start}"));
        }
        Ok(String::from_utf8_lossy(&self.src[start..self.pos]).into_owned())
    }

    fn term(&mut self) -> Result<Term, String> {
        match self.peek() {
            Some(b'"') => {
                let start = self.pos + 1;
                let mut i = start;
                while i < self.src.len() && self.src[i] != b'"' {
                    if self.src[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                if i >= self.src.len() {
                    return Err("unterminated string literal".to_owned());
                }
                self.pos = i + 1;
                Ok(Term::Str(
                    String::from_utf8_lossy(&self.src[start..i]).into_owned(),
                ))
            }
            Some(b) if b == b'-' || b.is_ascii_digit() => {
                let start = self.pos;
                self.pos += 1;
                while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                Ok(Term::Int(
                    String::from_utf8_lossy(&self.src[start..self.pos]).into_owned(),
                ))
            }
            Some(b) if b.is_ascii_uppercase() => {
                let name = self.ident()?;
                self.expect("(")?;
                let mut args = Vec::new();
                if !self.eat(")") {
                    loop {
                        args.push(self.term()?);
                        if self.eat(")") {
                            break;
                        }
                        self.expect(",")?;
                    }
                }
                Ok(Term::App(name, args))
            }
            Some(b) if b.is_ascii_lowercase() => {
                let name = self.ident()?;
                match name.as_str() {
                    "true" => Ok(Term::Bool(true)),
                    "false" => Ok(Term::Bool(false)),
                    _ => Ok(Term::Var(name)),
                }
            }
            other => Err(format!(
                "unexpected {:?} at byte {}",
                other.map(char::from),
                self.pos
            )),
        }
    }
}

type ParsedEquation = (Term, Term, String, Option<Term>);

fn parse_equation_line(line: &str) -> Result<ParsedEquation, String> {
    let mut lx = Lexer::new(line);
    let lhs = lx.term()?;
    lx.expect("=>")?;
    let rhs = lx.term()?;
    lx.expect("@")?;
    let attr = lx.ident()?;
    let guard = if lx.eat("if") { Some(lx.term()?) } else { None };
    lx.skip_ws();
    if lx.pos != lx.src.len() {
        return Err(format!("trailing input at byte {}", lx.pos));
    }
    Ok((lhs, rhs, attr, guard))
}

fn parse_eqn_attr(attr: &str) -> Result<EqnAttr, String> {
    if attr == "owise" {
        return Ok(EqnAttr::Owise);
    }
    attr.parse()
        .map(EqnAttr::Priority)
        .map_err(|_| format!("bad attribute `{attr}`"))
}

impl Unit {
    /// Start a unit that can reference (but does not re-emit) every symbol of `base`.
    #[must_use]
    pub fn importing(base: &Self) -> Self {
        Self {
            syms: base.syms.clone(),
            order: Vec::new(),
            eqs: Vec::new(),
            rewrites: Vec::new(),
        }
    }

    /// Declare a symbol (`sym` line body without the leading keyword).
    ///
    /// # Errors
    ///
    /// Returns an error on malformed declarations or conflicting redeclarations.
    pub fn declare(
        &mut self,
        name: &str,
        params: &[KSort],
        result: KSort,
        kind: SymKind,
    ) -> Result<(), String> {
        let sig = SymSig {
            params: params.to_vec(),
            result,
            kind,
            lbl_ident: Identifier::new(format!("Lbl{name}")),
        };
        if let Some(prev) = self.syms.get(name) {
            if prev.params == sig.params && prev.result == sig.result && prev.kind == sig.kind {
                return Ok(());
            }
            return Err(format!("conflicting declaration of symbol `{name}`"));
        }
        self.syms.insert(name.to_owned(), sig);
        self.order.push(name.to_owned());
        Ok(())
    }

    /// Whether `name` is already declared.
    #[must_use]
    pub fn has(&self, name: &str) -> bool {
        self.syms.contains_key(name)
    }

    /// Feed DSL source text (declarations and equations).
    ///
    /// # Errors
    ///
    /// Returns an error describing the first malformed or ill-sorted line.
    pub fn feed(&mut self, src: &str) -> Result<(), String> {
        let mut pending_eqs = Vec::new();
        for raw in src.lines() {
            let line = raw.trim();
            if line.is_empty() || line.starts_with("//") {
                continue;
            }
            if let Some(rest) = line.strip_prefix("sym ") {
                self.parse_decl(rest)
                    .map_err(|e| format!("{e} in `{line}`"))?;
            } else {
                pending_eqs.push(line.to_owned());
            }
        }
        for line in pending_eqs {
            self.equation(&line)?;
        }
        Ok(())
    }

    fn parse_decl(&mut self, rest: &str) -> Result<(), String> {
        let mut lx = Lexer::new(rest);
        let name = lx.ident()?;
        lx.expect("(")?;
        let mut params = Vec::new();
        if !lx.eat(")") {
            loop {
                let s = lx.ident()?;
                params.push(KSort::parse(&s).ok_or_else(|| format!("bad sort `{s}`"))?);
                if lx.eat(")") {
                    break;
                }
                lx.expect(",")?;
            }
        }
        lx.expect(":")?;
        let rs = lx.ident()?;
        let result = KSort::parse(&rs).ok_or_else(|| format!("bad sort `{rs}`"))?;
        let attrs: Vec<&str> = std::str::from_utf8(&lx.src[lx.pos..])
            .unwrap_or("")
            .split_whitespace()
            .collect();
        let total = attrs.contains(&"total");
        let kind = if attrs.contains(&"ctor") {
            SymKind::Ctor
        } else if let Some(h) = attrs.iter().find_map(|a| a.strip_prefix("hook:")) {
            SymKind::Hook {
                hook: h.to_owned(),
                total,
            }
        } else {
            SymKind::Func { total }
        };
        self.declare(&name, &params, result, kind)
    }

    /// Add one equation line `LHS => RHS @PRIO [if GUARD]`.
    ///
    /// # Errors
    ///
    /// Returns an error on malformed or ill-sorted equations.
    pub fn equation(&mut self, line: &str) -> Result<(), String> {
        let rendered = self
            .render_equation(line)
            .map_err(|e| format!("{e} in `{line}`"))?;
        self.eqs.push(rendered);
        Ok(())
    }

    /// Add a typed equation `lhs => rhs [if guard]` after the same head, sort, and priority checks
    /// as [`Self::equation`], without textual parsing.
    ///
    /// # Errors
    ///
    /// Returns an error when the left-hand side is not an application of a declared non-constructor
    /// symbol, when any subterm is ill-sorted, or when the priority is not below 200.
    pub(crate) fn push_eq_checked(
        &mut self,
        lhs: Term,
        rhs: Term,
        guard: Option<Term>,
        attr: EqnAttr,
    ) -> Result<(), String> {
        let head = if let Term::App(head, _) = &lhs {
            head.clone()
        } else {
            String::new()
        };
        let eqn = self
            .build_eqn(lhs, rhs, guard, attr)
            .map_err(|e| format!("{e} in typed equation for `{head}`"))?;
        self.eqs.push(eqn);
        Ok(())
    }

    /// Add one `\rewrites` axiom `LHS ~> RHS` between `SortMCfg` terms.
    ///
    /// # Errors
    ///
    /// Returns an error on malformed or ill-sorted rewrites.
    pub fn rewrite(&mut self, line: &str, prio: u32) -> Result<(), String> {
        let mut lx = Lexer::new(line);
        let lhs = lx.term()?;
        lx.expect("~>")?;
        let rhs = lx.term()?;
        let mut vars = FastMap::default();
        self.check_term(&lhs, KSort::Cfg, &mut vars)?;
        self.check_term(&rhs, KSort::Cfg, &mut vars)?;
        self.rewrites.push(Rewrite { lhs, rhs, prio });
        Ok(())
    }

    fn render_equation(&self, line: &str) -> Result<Eqn, String> {
        let (lhs, rhs, attr, guard) = parse_equation_line(line)?;
        match parse_eqn_attr(&attr) {
            Ok(parsed_attr) => self.build_eqn(lhs, rhs, guard, parsed_attr),
            Err(e) => {
                self.check_eqn(&lhs, &rhs, guard.as_ref())?;
                Err(e)
            }
        }
    }

    /// Single source of truth for equation well-formedness shared by the textual and typed paths.
    fn build_eqn(
        &self,
        lhs: Term,
        rhs: Term,
        guard: Option<Term>,
        attr: EqnAttr,
    ) -> Result<Eqn, String> {
        let sort = self.check_eqn(&lhs, &rhs, guard.as_ref())?;
        if let EqnAttr::Priority(p) = attr
            && p >= 200
        {
            return Err(format!("priority {p} must stay below 200"));
        }
        let Term::App(head, _) = &lhs else {
            return Err("equation LHS must be an application".to_owned());
        };
        Ok(Eqn {
            head: head.clone(),
            sort,
            lhs,
            rhs,
            guard,
            attr,
        })
    }

    fn check_eqn(&self, lhs: &Term, rhs: &Term, guard: Option<&Term>) -> Result<KSort, String> {
        let Term::App(head, _) = lhs else {
            return Err("equation LHS must be an application".to_owned());
        };
        let sig = self
            .syms
            .get(head)
            .ok_or_else(|| format!("undeclared symbol `{head}`"))?;
        if matches!(sig.kind, SymKind::Ctor) {
            return Err(format!("equation head `{head}` is a constructor"));
        }
        let sort = sig.result;
        let mut vars = FastMap::default();
        self.check_term(lhs, sort, &mut vars)?;
        self.check_term(rhs, sort, &mut vars)?;
        if let Some(gt) = guard {
            self.check_term(gt, KSort::Bool, &mut vars)?;
        }
        Ok(sort)
    }

    fn check_term<'a>(
        &self,
        t: &'a Term,
        expected: KSort,
        vars: &mut FastMap<&'a str, KSort>,
    ) -> Result<(), String> {
        match t {
            Term::App(name, args) => {
                let sig = self
                    .syms
                    .get(name)
                    .ok_or_else(|| format!("undeclared symbol `{name}`"))?;
                if sig.result != expected {
                    return Err(format!(
                        "`{name}` has sort {:?} where {expected:?} is expected",
                        sig.result
                    ));
                }
                if sig.params.len() != args.len() {
                    return Err(format!(
                        "`{name}` expects {} arguments, got {}",
                        sig.params.len(),
                        args.len()
                    ));
                }
                for (a, s) in args.iter().zip(&sig.params) {
                    self.check_term(a, *s, vars)?;
                }
                Ok(())
            }
            Term::Var(v) => {
                if let Some(&prev) = vars.get(v.as_str())
                    && prev != expected
                {
                    return Err(format!(
                        "variable `{v}` used at sorts {prev:?} and {expected:?}"
                    ));
                }
                vars.insert(v.as_str(), expected);
                Ok(())
            }
            Term::Int(n) => {
                if expected != KSort::Int {
                    return Err(format!("integer literal {n} at sort {expected:?}"));
                }
                Ok(())
            }
            Term::Str(_) | Term::RawStr(_) => {
                if expected != KSort::Str {
                    return Err(format!("string literal at sort {expected:?}"));
                }
                Ok(())
            }
            Term::Bool(_) => {
                if expected != KSort::Bool {
                    return Err(format!("boolean literal at sort {expected:?}"));
                }
                Ok(())
            }
        }
    }

    fn write_term(&self, t: &Term, expected: KSort, out: &mut String) {
        match t {
            Term::App(name, args) => {
                let sig = &self.syms[name];
                out.push_str("Lbl");
                out.push_str(name);
                out.push_str("{}(");
                for (i, (a, s)) in args.iter().zip(&sig.params).enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    self.write_term(a, *s, out);
                }
                out.push(')');
            }
            Term::Var(v) => {
                out.push_str("Var");
                out.push_str(v);
                out.push(':');
                out.push_str(expected.kore());
            }
            Term::Int(n) => {
                out.push_str("\\dv{SortInt{}}(\"");
                out.push_str(n);
                out.push_str("\")");
            }
            Term::Str(s) => {
                out.push_str("\\dv{SortString{}}(\"");
                out.push_str(s);
                out.push_str("\")");
            }
            Term::RawStr(s) => {
                out.push_str("\\dv{SortString{}}(");
                out.push_str(&quote_str(s));
                out.push(')');
            }
            Term::Bool(b) => {
                out.push_str(if *b {
                    "\\dv{SortBool{}}(\"true\")"
                } else {
                    "\\dv{SortBool{}}(\"false\")"
                });
            }
        }
    }

    /// Render all declarations (in declaration order) followed by all equations.
    #[must_use]
    pub fn render_module_body(&self) -> String {
        self.render_filtered(None)
    }

    /// Every symbol mentioned by this unit's own equations and rewrites, plus every symbol it
    /// declares.
    #[must_use]
    pub fn mentioned(&self) -> BTreeSet<String> {
        let mut out: BTreeSet<String> = self.order.iter().cloned().collect();
        for r in &self.rewrites {
            r.lhs.heads(&mut out);
            r.rhs.heads(&mut out);
        }
        for e in &self.eqs {
            e.lhs.heads(&mut out);
            e.rhs.heads(&mut out);
            if let Some(gt) = &e.guard {
                gt.heads(&mut out);
            }
        }
        out
    }

    /// Close `roots` under "an equation headed by a reached symbol mentions another symbol".
    #[must_use]
    pub fn reach(&self, roots: BTreeSet<String>) -> BTreeSet<String> {
        let mut by_head: BTreeMap<&str, Vec<&Eqn>> = BTreeMap::new();
        for e in &self.eqs {
            by_head.entry(e.head.as_str()).or_default().push(e);
        }
        let mut seen = roots;
        let mut work: Vec<String> = seen.iter().cloned().collect();
        let mut refs = BTreeSet::new();
        while let Some(s) = work.pop() {
            for e in by_head.get(s.as_str()).into_iter().flatten() {
                refs.clear();
                e.lhs.heads(&mut refs);
                e.rhs.heads(&mut refs);
                if let Some(gt) = &e.guard {
                    gt.heads(&mut refs);
                }
                for r in &refs {
                    if seen.insert(r.clone()) {
                        work.push(r.clone());
                    }
                }
            }
        }
        seen
    }

    /// Render only the declarations and equations of symbols in `keep`.
    #[must_use]
    pub fn render_reachable(&self, keep: &BTreeSet<String>) -> String {
        self.render_filtered(Some(keep))
    }

    fn render_filtered(&self, keep: Option<&BTreeSet<String>>) -> String {
        let kept = |n: &str| keep.is_none_or(|k| k.contains(n));
        let mut out = String::new();
        for name in self.order.iter().filter(|n| kept(n)) {
            let sig = &self.syms[name];
            let params: Vec<&str> = sig.params.iter().map(|s| s.kore()).collect();
            let head = format!(
                "Lbl{name}{{}}({}) : {}",
                params.join(", "),
                sig.result.kore()
            );
            let _ = match &sig.kind {
                SymKind::Ctor => writeln!(
                    out,
                    "  symbol {head} [constructor{{}}(), functional{{}}(), injective{{}}()]"
                ),
                SymKind::Func { total } => writeln!(
                    out,
                    "  symbol {head} [function{{}}(){}]",
                    if *total { ", total{}()" } else { "" }
                ),
                SymKind::Hook { hook, total } => writeln!(
                    out,
                    "  hooked-symbol {head} [function{{}}(){}, hook{{}}(\"{hook}\")]",
                    if *total { ", total{}()" } else { "" }
                ),
            };
        }
        for e in self.eqs.iter().filter(|e| kept(&e.head)) {
            out.push_str("  axiom{R} \\implies{R}(");
            if let Some(gt) = &e.guard {
                out.push_str("\\equals{SortBool{}, R}(");
                self.write_term(gt, KSort::Bool, &mut out);
                out.push_str(", \\dv{SortBool{}}(\"true\"))");
            } else {
                out.push_str("\\top{R}()");
            }
            out.push_str(", \\equals{");
            out.push_str(e.sort.kore());
            out.push_str(", R}(");
            self.write_term(&e.lhs, e.sort, &mut out);
            out.push_str(", ");
            self.write_term(&e.rhs, e.sort, &mut out);
            out.push_str(")) [");
            match e.attr {
                EqnAttr::Owise => out.push_str("owise{}()"),
                EqnAttr::Priority(p) => {
                    let _ = write!(out, "priority{{}}(\"{p}\")");
                }
            }
            out.push_str("]\n");
        }
        out
    }

    /// Render the `\rewrites` axioms.
    #[must_use]
    pub fn render_rewrites(&self) -> String {
        let mut out = String::new();
        for r in &self.rewrites {
            out.push_str("  axiom{} \\rewrites{SortMCfg{}}(");
            self.write_term(&r.lhs, KSort::Cfg, &mut out);
            out.push_str(", ");
            self.write_term(&r.rhs, KSort::Cfg, &mut out);
            let _ = writeln!(out, ") [priority{{}}(\"{}\")]", r.prio);
        }
        out
    }

    /// Build typed KORE [`Sentence`] AST nodes directly in-process (zero KORE text parsing).
    ///
    /// # Errors
    /// Returns an error if a string literal fails KORE unquoting or a symbol is missing.
    ///
    /// # Panics
    /// Panics if a scoped worker thread panics while converting equations.
    pub fn to_kore_sentences(
        &self,
        keep: Option<&BTreeSet<String>>,
    ) -> Result<Vec<Sentence>, String> {
        let kept = |n: &str| keep.is_none_or(|k| k.contains(n));
        let mut out = Vec::with_capacity(self.order.len() + self.eqs.len());
        for name in self.order.iter().filter(|n| kept(n)) {
            let sig = &self.syms[name];
            let symbol = sig.lbl_ident.clone();
            let arg_sorts: Box<[Sort]> = sig.params.iter().map(|s| s.kore_sort()).collect();
            let result_sort = sig.result.kore_sort();
            match &sig.kind {
                SymKind::Ctor => out.push(Sentence::SymbolDecl {
                    symbol,
                    sort_vars: Box::new([]),
                    arg_sorts,
                    result_sort,
                    attributes: Attributes(vec![
                        attr_flag("constructor"),
                        attr_flag("functional"),
                        attr_flag("injective"),
                    ]),
                }),
                SymKind::Func { total } => {
                    let mut attrs = vec![attr_flag("function")];
                    if *total {
                        attrs.push(attr_flag("total"));
                    }
                    out.push(Sentence::SymbolDecl {
                        symbol,
                        sort_vars: Box::new([]),
                        arg_sorts,
                        result_sort,
                        attributes: Attributes(attrs),
                    });
                }
                SymKind::Hook { hook, total } => {
                    let mut attrs = vec![attr_flag("function")];
                    if *total {
                        attrs.push(attr_flag("total"));
                    }
                    attrs.push(attr_string("hook", hook));
                    out.push(Sentence::HookedSymbolDecl {
                        symbol,
                        sort_vars: Box::new([]),
                        arg_sorts,
                        result_sort,
                        attributes: Attributes(attrs),
                    });
                }
            }
        }
        if keep.is_none() {
            let parts = kayo_par::map_chunks(&self.eqs, 4096, 4, |chunk| {
                let sort_r = Sort::variable("R");
                let mut var_cache: FastMap<&str, Identifier> = FastMap::default();
                let mut local: Vec<Sentence> = Vec::with_capacity(chunk.len());
                for e in chunk {
                    local.push(self.eqn_to_sentence(e, &sort_r, &mut var_cache)?);
                }
                Ok::<_, String>(local)
            });
            for part in parts {
                out.extend(part?);
            }
            return Ok(out);
        }
        let sort_r = Sort::variable("R");
        let mut var_cache: FastMap<&str, Identifier> = FastMap::default();
        for e in self.eqs.iter().filter(|e| kept(&e.head)) {
            out.push(self.eqn_to_sentence(e, &sort_r, &mut var_cache)?);
        }
        Ok(out)
    }

    fn eqn_to_sentence<'a>(
        &self,
        e: &'a Eqn,
        sort_r: &Sort,
        var_cache: &mut FastMap<&'a str, Identifier>,
    ) -> Result<Sentence, String> {
        static SORT_VAR_R: std::sync::OnceLock<Identifier> = std::sync::OnceLock::new();
        let lhs = self.term_to_pattern(&e.lhs, e.sort, var_cache)?;
        let rhs = self.term_to_pattern(&e.rhs, e.sort, var_cache)?;
        let guard = match &e.guard {
            Some(gt) => Pattern::Equals {
                operand_sort: Box::new(KSort::Bool.kore_sort()),
                result_sort: sort_r.clone(),
                left: Box::new(self.term_to_pattern(gt, KSort::Bool, var_cache)?),
                right: Box::new(Pattern::DomainValue {
                    sort: KSort::Bool.kore_sort(),
                    value: "true".to_owned(),
                }),
            },
            None => Pattern::Top {
                sort: sort_r.clone(),
            },
        };
        let eq_pat = Pattern::Equals {
            operand_sort: Box::new(e.sort.kore_sort()),
            result_sort: sort_r.clone(),
            left: Box::new(lhs),
            right: Box::new(rhs),
        };
        let attr = match e.attr {
            EqnAttr::Owise => {
                static OWISE: std::sync::OnceLock<Pattern> = std::sync::OnceLock::new();
                OWISE.get_or_init(|| attr_flag("owise")).clone()
            }
            EqnAttr::Priority(20) => {
                static PRIO20: std::sync::OnceLock<Pattern> = std::sync::OnceLock::new();
                PRIO20.get_or_init(|| attr_string("priority", "20")).clone()
            }
            EqnAttr::Priority(p) => attr_string("priority", &p.to_string()),
        };
        let r_ident = SORT_VAR_R.get_or_init(|| Identifier::new("R")).clone();
        Ok(Sentence::Axiom {
            sort_vars: Box::new([r_ident]),
            pattern: Box::new(Pattern::Implies {
                sort: sort_r.clone(),
                left: Box::new(guard),
                right: Box::new(eq_pat),
            }),
            attributes: Attributes(vec![attr]),
        })
    }

    /// Build typed KORE `\rewrites` [`Sentence`] AST nodes directly in-process.
    ///
    /// # Errors
    /// Returns an error if a term cannot be converted.
    pub fn to_kore_rewrites(&self) -> Result<Vec<Sentence>, String> {
        let mut out = Vec::with_capacity(self.rewrites.len());
        let mut var_cache: FastMap<&str, Identifier> = FastMap::default();
        for r in &self.rewrites {
            let lhs = self.term_to_pattern(&r.lhs, KSort::Cfg, &mut var_cache)?;
            let rhs = self.term_to_pattern(&r.rhs, KSort::Cfg, &mut var_cache)?;
            out.push(Sentence::Axiom {
                sort_vars: Box::new([]),
                pattern: Box::new(Pattern::Rewrites {
                    sort: KSort::Cfg.kore_sort(),
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                }),
                attributes: Attributes(vec![attr_string("priority", &r.prio.to_string())]),
            });
        }
        Ok(out)
    }

    fn term_to_pattern<'a>(
        &self,
        t: &'a Term,
        expected: KSort,
        var_cache: &mut FastMap<&'a str, Identifier>,
    ) -> Result<Pattern, String> {
        match t {
            Term::App(name, args) => {
                let sig = self
                    .syms
                    .get(name)
                    .ok_or_else(|| format!("undeclared symbol `{name}`"))?;
                let mut pat_args = Vec::with_capacity(args.len());
                for (a, s) in args.iter().zip(&sig.params) {
                    pat_args.push(self.term_to_pattern(a, *s, var_cache)?);
                }
                Ok(Pattern::Application {
                    symbol: sig.lbl_ident.clone(),
                    sort_args: Box::new([]),
                    args: pat_args.into_boxed_slice(),
                })
            }
            Term::Var(v) => {
                let name = if let Some(cached) = var_cache.get(v.as_str()) {
                    cached.clone()
                } else {
                    let id = Identifier::new(format!("Var{v}"));
                    var_cache.insert(v.as_str(), id.clone());
                    id
                };
                Ok(Pattern::ElementVariable {
                    name,
                    sort: expected.kore_sort(),
                })
            }
            Term::Int(n) => Ok(Pattern::DomainValue {
                sort: KSort::Int.kore_sort(),
                value: n.clone(),
            }),
            Term::Str(s) => {
                let decoded = unquote_strict(&format!("\"{s}\""), 0)
                    .map_err(|err| format!("invalid KORE string literal `{s}`: {err}"))?;
                Ok(Pattern::DomainValue {
                    sort: KSort::Str.kore_sort(),
                    value: decoded,
                })
            }
            Term::RawStr(s) => Ok(Pattern::DomainValue {
                sort: KSort::Str.kore_sort(),
                value: s.clone(),
            }),
            Term::Bool(b) => Ok(Pattern::DomainValue {
                sort: KSort::Bool.kore_sort(),
                value: if *b { "true" } else { "false" }.to_owned(),
            }),
        }
    }
}

pub(crate) fn attr_flag(name: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(name),
        sort_args: Box::new([]),
        args: Box::new([]),
    }
}

pub(crate) fn attr_string(name: &str, value: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(name),
        sort_args: Box::new([]),
        args: Box::new([Pattern::StringLiteral(value.to_owned())]),
    }
}

#[cfg(test)]
impl Unit {
    /// Equations headed by `head` as `(lhs, rhs, guard, attr)`, in insertion order.
    pub(crate) fn test_equations(
        &self,
        head: &str,
    ) -> Vec<(&Term, &Term, Option<&Term>, EqnAttr)> {
        self.eqs
            .iter()
            .filter(|e| e.head == head)
            .map(|e| (&e.lhs, &e.rhs, e.guard.as_ref(), e.attr))
            .collect()
    }

    /// Every distinct equation head.
    pub(crate) fn test_equation_heads(&self) -> BTreeSet<&str> {
        self.eqs.iter().map(|e| e.head.as_str()).collect()
    }

    /// Every `\rewrites` axiom as `(lhs, rhs)`.
    pub(crate) fn test_rewrites(&self) -> Vec<(&Term, &Term)> {
        self.rewrites.iter().map(|r| (&r.lhs, &r.rhs)).collect()
    }
}

#[cfg(test)]
mod checked_eq_tests {
    use super::{EqnAttr, KSort, SymKind, Term, Unit, parse_eqn_attr, parse_equation_line};

    const DECLS: &str = "\
sym Wrap(V) : V ctor
sym Pair(V, V) : V ctor
sym MkInt(I) : V ctor
sym MkStr(T) : V ctor
sym MkBool(B) : V ctor
sym F(V) : V total
sym G(V, I) : V
sym IsZ(I) : B total
sym Len(T) : I total
sym Add(I, I) : I hook:INT.add total
";

    const EQUATIONS: &[&str] = &[
        "F(Wrap(x)) => x @20",
        "F(Pair(a, b)) => Pair(b, a) @0",
        "F(x) => x @owise",
        "G(MkInt(n), k) => MkInt(Add(n, k)) @50 if IsZ(k)",
        "G(MkInt(n), -7) => MkInt(-12) @199",
        "G(MkStr(s), k) => MkInt(Len(s)) @20 if IsZ(Len(\"a\\\"b\"))",
        "G(MkBool(true), k) => MkBool(false) @20",
        "G(x, k) => x @owise if IsZ(Add(k, 1))",
        "IsZ(0) => true @20",
        "IsZ(n) => false @owise",
        "Len(\"\") => 0 @20",
    ];

    fn base() -> Unit {
        let mut u = Unit::default();
        u.feed(DECLS).expect("decls");
        u
    }

    fn typed_push(u: &mut Unit, line: &str) -> Result<(), String> {
        let (lhs, rhs, attr, guard) = parse_equation_line(line)?;
        let attr = parse_eqn_attr(&attr)?;
        u.push_eq_checked(lhs, rhs, guard, attr)
    }

    #[test]
    fn typed_and_textual_equations_emit_identical_kore() {
        let mut textual = base();
        let mut typed = base();
        for line in EQUATIONS {
            textual.equation(line).expect(line);
            typed_push(&mut typed, line).expect(line);
        }
        assert_eq!(textual.render_module_body(), typed.render_module_body());
        assert_eq!(
            textual.to_kore_sentences(None).expect("textual sentences"),
            typed.to_kore_sentences(None).expect("typed sentences")
        );
        let keep = textual.reach(["F".to_owned()].into_iter().collect());
        assert_eq!(keep, typed.reach(["F".to_owned()].into_iter().collect()));
        assert_eq!(
            textual.render_reachable(&keep),
            typed.render_reachable(&keep)
        );
        assert_eq!(
            textual.to_kore_sentences(Some(&keep)).expect("textual kept"),
            typed.to_kore_sentences(Some(&keep)).expect("typed kept")
        );
        assert_eq!(textual.mentioned(), typed.mentioned());
    }

    #[test]
    fn builders_construct_the_parsed_terms() {
        let (lhs, rhs, attr, guard) =
            parse_equation_line("G(MkInt(n), -7) => MkInt(Add(n, 3)) @20 if IsZ(n)")
                .expect("parse");
        assert_eq!(
            lhs,
            Term::app(
                "G",
                vec![
                    Term::app("MkInt", vec![Term::var("n")]),
                    Term::Int("-7".to_owned())
                ]
            )
        );
        assert_eq!(
            rhs,
            Term::app(
                "MkInt",
                vec![Term::app(
                    "Add",
                    vec![Term::var("n"), Term::Int("3".to_owned())]
                )]
            )
        );
        assert_eq!(guard, Some(Term::app("IsZ", vec![Term::var("n")])));
        assert_eq!(parse_eqn_attr(&attr), Ok(EqnAttr::Priority(20)));
        assert_eq!(parse_eqn_attr("owise"), Ok(EqnAttr::Owise));
        assert!(parse_eqn_attr("high").is_err());
    }

    #[test]
    fn typed_path_rejects_what_the_textual_path_rejects() {
        let rejected: &[(Term, Term, Option<Term>, EqnAttr, &str)] = &[
            (
                Term::app("Wrap", vec![Term::var("x")]),
                Term::var("x"),
                None,
                EqnAttr::Priority(20),
                "Wrap(x) => x @20",
            ),
            (
                Term::var("x"),
                Term::var("x"),
                None,
                EqnAttr::Priority(20),
                "x => x @20",
            ),
            (
                Term::app("Nope", vec![]),
                Term::var("x"),
                None,
                EqnAttr::Priority(20),
                "Nope() => x @20",
            ),
            (
                Term::app("F", vec![Term::var("x")]),
                Term::Int("1".to_owned()),
                None,
                EqnAttr::Priority(20),
                "F(x) => 1 @20",
            ),
            (
                Term::app("G", vec![Term::var("x"), Term::var("x")]),
                Term::var("x"),
                None,
                EqnAttr::Priority(20),
                "G(x, x) => x @20",
            ),
            (
                Term::app("F", vec![Term::var("x"), Term::var("y")]),
                Term::var("x"),
                None,
                EqnAttr::Priority(20),
                "F(x, y) => x @20",
            ),
            (
                Term::app("F", vec![Term::var("x")]),
                Term::var("x"),
                Some(Term::app("Len", vec![Term::Str(String::new())])),
                EqnAttr::Priority(20),
                "F(x) => x @20 if Len(\"\")",
            ),
            (
                Term::app("F", vec![Term::var("x")]),
                Term::var("x"),
                None,
                EqnAttr::Priority(200),
                "F(x) => x @200",
            ),
            (
                Term::app("F", vec![Term::var("x")]),
                Term::var("x"),
                None,
                EqnAttr::Priority(u32::MAX),
                "F(x) => x @4294967295",
            ),
        ];
        for (lhs, rhs, guard, attr, line) in rejected {
            let mut typed = base();
            let typed_err = typed
                .push_eq_checked(lhs.clone(), rhs.clone(), guard.clone(), *attr)
                .expect_err(line);
            let mut textual = base();
            let textual_err = textual.equation(line).expect_err(line);
            let strip = |msg: &str| msg.split(" in ").next().unwrap_or_default().to_owned();
            assert_eq!(strip(&typed_err), strip(&textual_err), "{line}");
            assert!(
                typed_err.contains("in typed equation for"),
                "{typed_err}"
            );
            assert_eq!(typed.render_module_body(), base().render_module_body());
        }
    }

    #[test]
    fn textual_error_precedence_is_unchanged() {
        let mut u = base();
        let err = u.equation("Wrap(x) => x @bogus").expect_err("ctor head");
        assert!(err.starts_with("equation head `Wrap` is a constructor"), "{err}");
        let err = u.equation("F(x) => x @bogus").expect_err("bad attr");
        assert!(err.starts_with("bad attribute `bogus`"), "{err}");
        let err = u.equation("F(x) => 1 @300").expect_err("sort before prio");
        assert!(err.starts_with("integer literal 1 at sort Val"), "{err}");
        let err = u.equation("F(x) => x @20 junk").expect_err("trailing");
        assert!(err.starts_with("trailing input"), "{err}");
    }

    #[test]
    fn typed_equations_respect_imported_symbols() {
        let base = base();
        let mut child = Unit::importing(&base);
        child
            .declare("H", &[KSort::Val], KSort::Val, SymKind::Func { total: true })
            .expect("declare");
        child
            .push_eq_checked(
                Term::app("H", vec![Term::var("x")]),
                Term::app("F", vec![Term::var("x")]),
                None,
                EqnAttr::Priority(20),
            )
            .expect("imported F is usable");
        let mut textual = Unit::importing(&base);
        textual
            .declare("H", &[KSort::Val], KSort::Val, SymKind::Func { total: true })
            .expect("declare");
        textual.equation("H(x) => F(x) @20").expect("textual");
        assert_eq!(child.render_module_body(), textual.render_module_body());
        assert!(!child.render_module_body().contains("symbol LblF"));
    }
}
