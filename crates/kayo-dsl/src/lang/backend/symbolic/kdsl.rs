#![forbid(unsafe_code)]
//! Sort-checked textual DSL for KORE equations.
//!
//! Every symbol is declared with `sym NAME(P, ...) : R attrs` where sorts are `V` (`SortVal`),
//! `I` (`SortInt`), `B` (`SortBool`), or `T` (`SortString`). Equations are written as
//! `LHS => RHS @PRIO [if GUARD]` or `LHS => RHS @owise`. Symbols start with an uppercase letter and
//! render as `Lbl<NAME>{}`; variables start with a lowercase letter and render as `Var<name>`
//! with their sort inferred from the argument position they occupy. Integer, string, and boolean
//! literals render as domain values of the sort expected at their position.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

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
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Term {
    App(String, Vec<Term>),
    Var(String),
    Int(String),
    Str(String),
    Bool(bool),
}

impl Term {
    fn heads(&self, out: &mut BTreeSet<String>) {
        if let Self::App(name, args) = self {
            out.insert(name.clone());
            for a in args {
                a.heads(out);
            }
        }
    }
}

struct Eqn {
    head: String,
    refs: BTreeSet<String>,
    text: String,
}

/// DSL compilation unit accumulating declarations and equations.
#[derive(Default)]
pub struct Unit {
    syms: BTreeMap<String, SymSig>,
    order: Vec<String>,
    eqs: Vec<Eqn>,
    rewrites: Vec<String>,
    rewrite_refs: BTreeSet<String>,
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

impl Unit {
    /// Start a unit that can reference (but does not re-emit) every symbol of `base`.
    #[must_use]
    pub fn importing(base: &Self) -> Self {
        Self {
            syms: base.syms.clone(),
            order: Vec::new(),
            eqs: Vec::new(),
            rewrites: Vec::new(),
            rewrite_refs: BTreeSet::new(),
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
        let mut vars = BTreeMap::new();
        let l = self.render(&lhs, KSort::Cfg, &mut vars)?;
        let r = self.render(&rhs, KSort::Cfg, &mut vars)?;
        lhs.heads(&mut self.rewrite_refs);
        rhs.heads(&mut self.rewrite_refs);
        self.rewrites.push(format!(
            "  axiom{{}} \\rewrites{{SortMCfg{{}}}}({l}, {r}) [priority{{}}(\"{prio}\")]"
        ));
        Ok(())
    }

    fn render_equation(&self, line: &str) -> Result<Eqn, String> {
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
        let Term::App(head, _) = &lhs else {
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
        let mut vars = BTreeMap::new();
        let l = self.render(&lhs, sort, &mut vars)?;
        let r = self.render(&rhs, sort, &mut vars)?;
        let g = match &guard {
            Some(gt) => format!(
                "\\equals{{SortBool{{}}, R}}({}, \\dv{{SortBool{{}}}}(\"true\"))",
                self.render(gt, KSort::Bool, &mut vars)?
            ),
            None => "\\top{R}()".to_owned(),
        };
        let attr_s = if attr == "owise" {
            "owise{}()".to_owned()
        } else {
            let p: u32 = attr
                .parse()
                .map_err(|_| format!("bad attribute `{attr}`"))?;
            if p >= 200 {
                return Err(format!("priority {p} must stay below 200"));
            }
            format!("priority{{}}(\"{p}\")")
        };
        let mut refs = BTreeSet::new();
        lhs.heads(&mut refs);
        rhs.heads(&mut refs);
        if let Some(gt) = &guard {
            gt.heads(&mut refs);
        }
        Ok(Eqn {
            head: head.clone(),
            refs,
            text: format!(
                "  axiom{{R}} \\implies{{R}}({g}, \\equals{{{}, R}}({l}, {r})) [{attr_s}]",
                sort.kore()
            ),
        })
    }

    fn render(
        &self,
        t: &Term,
        expected: KSort,
        vars: &mut BTreeMap<String, KSort>,
    ) -> Result<String, String> {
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
                let mut out = format!("Lbl{name}{{}}(");
                for (i, (a, s)) in args.iter().zip(&sig.params).enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&self.render(a, *s, vars)?);
                }
                out.push(')');
                Ok(out)
            }
            Term::Var(v) => {
                if let Some(prev) = vars.get(v)
                    && *prev != expected
                {
                    return Err(format!(
                        "variable `{v}` used at sorts {prev:?} and {expected:?}"
                    ));
                }
                vars.insert(v.clone(), expected);
                Ok(format!("Var{v}:{}", expected.kore()))
            }
            Term::Int(n) => {
                if expected != KSort::Int {
                    return Err(format!("integer literal {n} at sort {expected:?}"));
                }
                Ok(format!("\\dv{{SortInt{{}}}}(\"{n}\")"))
            }
            Term::Str(s) => {
                if expected != KSort::Str {
                    return Err(format!("string literal at sort {expected:?}"));
                }
                Ok(format!("\\dv{{SortString{{}}}}(\"{s}\")"))
            }
            Term::Bool(b) => {
                if expected != KSort::Bool {
                    return Err(format!("boolean literal at sort {expected:?}"));
                }
                Ok(format!("\\dv{{SortBool{{}}}}(\"{b}\")"))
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
        out.extend(self.rewrite_refs.iter().cloned());
        for e in &self.eqs {
            out.extend(e.refs.iter().cloned());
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
        while let Some(s) = work.pop() {
            for e in by_head.get(s.as_str()).into_iter().flatten() {
                for r in &e.refs {
                    if seen.insert(r.clone()) {
                        work.push(r.clone());
                    }
                }
            }
        }
        seen
    }

    /// Heads of this unit's equations, restricted to `keep` when given.
    #[must_use]
    pub fn equation_heads(&self, keep: Option<&BTreeSet<String>>) -> BTreeSet<String> {
        self.eqs
            .iter()
            .filter(|e| keep.is_none_or(|k| k.contains(&e.head)))
            .map(|e| e.head.clone())
            .collect()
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
            out.push_str(&e.text);
            out.push('\n');
        }
        out
    }

    /// Render the `\rewrites` axioms.
    #[must_use]
    pub fn render_rewrites(&self) -> String {
        let mut out = String::new();
        for r in &self.rewrites {
            out.push_str(r);
            out.push('\n');
        }
        out
    }
}
