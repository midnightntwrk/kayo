#![forbid(unsafe_code)]
//! Self-contained `#![no_std]` Pratt parser and token highlighter codegen for `CoreGrammar`
//! in `NativeLayer` (`A3`).

use crate::lang::backend::native::types::{TypeCtx, rust_ident};
use crate::lang::core_ir::{Assoc, CoreGrammar, GrammarItem, GrammarRepeat, GrammarRhs, TypeExpr};
use crate::lang::grammar_lr::{CfgAction, CfgSym, LrAction, LrTable, TokenDfa, cached_lalr1_table};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

macro_rules! packed_table_runtime {
    ($($src:tt)*) => {
        #[cfg(test)]
        #[expect(dead_code, reason = "some runtime helpers are exercised in emitted native code")]
        mod packed_rt {
            $($src)*
        }

        const PACKED_RUNTIME_SRC: &str = stringify!($($src)*);
    };
}

packed_table_runtime! {
    pub(super) fn csr_find(rows: &[u32], keys: &[u32], at: usize, wanted: usize) -> Option<usize> {
        let from = usize::try_from(*rows.get(at)?).ok()?;
        let to = usize::try_from(*rows.get(at.checked_add(1)?)?).ok()?;
        let wanted = u32::try_from(wanted).ok()?;
        let found = keys.get(from..to)?.binary_search(&wanted).ok()?;
        from.checked_add(found)
    }

    pub(super) fn dfa_step(rows: &[u32], trans: &[(u8, u8, u32)], state: u32, byte: u8) -> Option<u32> {
        let state = usize::try_from(state).ok()?;
        let from = usize::try_from(*rows.get(state)?).ok()?;
        let to = usize::try_from(*rows.get(state.checked_add(1)?)?).ok()?;
        let ranges = trans.get(from..to)?;
        let &(first, _, next) = ranges.get(ranges.partition_point(|&(_, last, _)| last < byte))?;
        (first <= byte).then_some(next)
    }

    pub(super) fn dfa_prefix(rows: &[u32], trans: &[(u8, u8, u32)], accept: &[bool], start: u32, s: &str) -> usize {
        let mut state = start;
        let mut end = 0;
        for (i, byte) in s.bytes().enumerate() {
            let Some(next) = dfa_step(rows, trans, state, byte) else { break; };
            state = next;
            if usize::try_from(state).ok().and_then(|ix| accept.get(ix)) == Some(&true) {
                end = i + 1;
            }
        }
        end
    }

    pub(super) fn dfa_non_accepting_walk(
        rows: &[u32],
        trans: &[(u8, u8, u32)],
        accept: &[bool],
        start: u32,
        rest: &str,
    ) -> usize {
        let mut state = start;
        let mut walked = 0usize;
        let mut last_boundary_walked = 0usize;
        let mut last_boundary_accept = false;
        for &byte in rest.as_bytes() {
            let Some(next) = dfa_step(rows, trans, state, byte) else { break; };
            state = next;
            walked += 1;
            if rest.is_char_boundary(walked) {
                last_boundary_walked = walked;
                last_boundary_accept =
                    usize::try_from(state).ok().and_then(|ix| accept.get(ix)) == Some(&true);
            }
        }
        if last_boundary_walked > 0 && !last_boundary_accept {
            last_boundary_walked
        } else {
            0
        }
    }
}

/// Target of DFA transitions whose declared next state does not exist; it has no row and never
/// accepts, so scanning stops after it exactly as an unmatched transition would.
const DEAD_DFA_STATE: u32 = u32::MAX;

/// Row-compressed sparse table: row `r` owns the ascending `keys[rows[r]..rows[r + 1]]` and the
/// parallel slice of `vals`.
struct Csr<V> {
    rows: Vec<u32>,
    keys: Vec<u32>,
    vals: Vec<V>,
}

impl<V> Csr<V> {
    fn pack<T>(table: &[BTreeMap<usize, T>], mut encode: impl FnMut(&T) -> V) -> Self {
        let mut csr = Self {
            rows: vec![0],
            keys: Vec::new(),
            vals: Vec::new(),
        };
        for row in table {
            for (&key, cell) in row {
                csr.keys.push(table_index(key));
                csr.vals.push(encode(cell));
            }
            csr.rows.push(table_index(csr.keys.len()));
        }
        csr
    }
}

fn table_index(n: usize) -> u32 {
    u32::try_from(n).expect("native grammar table index fits in u32")
}

/// `0` = error, `> 0` = `Shift(n - 1)`, `< 0` = `Reduce(-n - 1)`, `i32::MAX` = accept,
/// `i32::MIN` = non-associative error.
fn lr_action_code(act: LrAction) -> i32 {
    let offset = |n: usize| {
        i32::try_from(n)
            .ok()
            .and_then(|n| n.checked_add(1))
            .expect("LR table index fits in i32")
    };
    match act {
        LrAction::Shift(target) => offset(target),
        LrAction::Reduce(prod) => -offset(prod),
        LrAction::Accept => i32::MAX,
        LrAction::NonAssocError => i32::MIN,
    }
}

/// Token automata of one grammar packed into one shared transition table, with the states of
/// each automaton offset by the states packed before it.
struct PackedDfas {
    rows: Vec<u32>,
    trans: Vec<(u8, u8, u32)>,
    accept: Vec<bool>,
    /// Global start state per token, or `None` when the token has no DFA.
    starts: Vec<Option<u32>>,
}

impl PackedDfas {
    fn from_grammar(g: &CoreGrammar) -> Self {
        let mut packed = Self {
            rows: vec![0],
            trans: Vec::new(),
            accept: Vec::new(),
            starts: Vec::with_capacity(g.tokens.len()),
        };
        for spec in &g.tokens {
            let compiled;
            let dfa = if let Some(dfa) = g.token_dfas.get(&spec.name) {
                Some(dfa)
            } else {
                compiled = crate::lang::grammar_lr::compile_token_dfa(&spec.pattern).ok();
                compiled.as_ref()
            };
            let start = dfa.map(|dfa| packed.push(dfa));
            packed.starts.push(start);
        }
        packed
    }

    /// Appends `dfa` and returns its global start state. Each state's transitions are normalized
    /// to the disjoint ascending byte ranges that first-match selection over the declared ranges
    /// yields.
    fn push(&mut self, dfa: &TokenDfa) -> u32 {
        let base = self.accept.len();
        let len = dfa.states.len();
        let global = |local: u32| {
            usize::try_from(local)
                .ok()
                .filter(|&local| local < len)
                .map_or(DEAD_DFA_STATE, |local| table_index(base + local))
        };
        for state in &dfa.states {
            let mut next_by_byte = [None; 256];
            for &(lo, hi, next) in state.transitions.iter().rev() {
                for byte in lo..=hi {
                    next_by_byte[usize::from(byte)] = Some(global(next));
                }
            }
            let row_start = self.trans.len();
            for (byte, target) in (0..=u8::MAX).zip(next_by_byte) {
                let Some(next) = target else {
                    continue;
                };
                let extends = self.trans.len() > row_start
                    && self.trans.last().is_some_and(|&(_, hi, prev)| {
                        prev == next && hi.checked_add(1) == Some(byte)
                    });
                if extends && let Some(last) = self.trans.last_mut() {
                    last.1 = byte;
                } else {
                    self.trans.push((byte, byte, next));
                }
            }
            self.accept.push(state.accept);
            self.rows.push(table_index(self.trans.len()));
        }
        global(dfa.start)
    }
}

fn emit_static_slice<T: std::fmt::Display>(
    out: &mut String,
    name: &str,
    ty: &str,
    items: impl IntoIterator<Item = T>,
) {
    let _ = write!(out, "pub(super) static {name}: &[{ty}] = &[");
    for (i, item) in items.into_iter().enumerate() {
        if i.is_multiple_of(24) {
            out.push_str("\n    ");
        }
        let _ = write!(out, "{item},");
    }
    out.push_str("\n];\n");
}

/// Emits `mod __kayo_tables_<G>`: the `LALR(1)` action and goto tables, the literal terminal map,
/// and every token DFA as static arrays plus their lookup helpers, so emitted code size and rustc
/// work stay linear in the table size.
fn emit_packed_tables(out: &mut String, g: &CoreGrammar, table: &LrTable, dfas: &PackedDfas) {
    let actions = Csr::pack(&table.actions, |&act| lr_action_code(act));
    let gotos = Csr::pack(&table.gotos, |&target| table_index(target));
    let mut literals: Vec<(&str, usize)> = table
        .cfg
        .lit_to_term
        .iter()
        .map(|(lit, &tid)| (lit.as_str(), tid))
        .collect();
    literals.sort_unstable();
    let _ = writeln!(out, "#[allow(dead_code)]\nmod __kayo_tables_{} {{", g.name);
    out.push_str(PACKED_RUNTIME_SRC);
    out.push('\n');
    emit_static_slice(out, "ACT_ROWS", "u32", &actions.rows);
    emit_static_slice(out, "ACT_KEYS", "u32", &actions.keys);
    emit_static_slice(
        out,
        "ACT_VALS",
        "i32",
        actions.vals.iter().map(|&code| match code {
            i32::MIN => "i32::MIN".to_owned(),
            i32::MAX => "i32::MAX".to_owned(),
            _ => code.to_string(),
        }),
    );
    emit_static_slice(out, "GOTO_ROWS", "u32", &gotos.rows);
    emit_static_slice(out, "GOTO_KEYS", "u32", &gotos.keys);
    emit_static_slice(out, "GOTO_VALS", "u32", &gotos.vals);
    emit_static_slice(
        out,
        "LITS",
        "(&str, u32)",
        literals.iter().map(|(lit, tid)| format!("({lit:?}, {tid})")),
    );
    emit_static_slice(out, "DFA_ROWS", "u32", &dfas.rows);
    emit_static_slice(
        out,
        "DFA_TRANS",
        "(u8, u8, u32)",
        dfas.trans
            .iter()
            .map(|(lo, hi, next)| format!("({lo}, {hi}, {next})")),
    );
    emit_static_slice(out, "DFA_ACCEPT", "bool", &dfas.accept);
    emit_static_slice(
        out,
        "TERM_KINDS",
        "&str",
        table
            .cfg
            .terms
            .iter()
            .map(|t| format!("{:?}", crate::lang::syntax_tree::cfg_term_kind_name(t))),
    );
    emit_static_slice(
        out,
        "PROD_META",
        "(u32, u32, &str)",
        table.cfg.prods.iter().map(|p| {
            let lhs_name = table
                .cfg
                .nonterms
                .get(p.lhs)
                .map_or("", |nt| nt.name.as_str());
            format!(
                "({}, {}, {lhs_name:?})",
                table_index(p.lhs),
                table_index(p.rhs.len())
            )
        }),
    );
    out.push_str("}\n\n");
}

/// Emit `<Grammar>_parse`, `<Grammar>_parse_str`, `<Grammar>_lex`, and `<Grammar>_highlight`
/// (plus internal `__kayo_fn_` wrappers) for `g`.
pub fn emit_grammar_native(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    let ast_rust = grammar_ast_rust_type(&g.ast_ty, ctx);
    let table = cached_lalr1_table(g);
    let dfas = PackedDfas::from_grammar(g);
    emit_packed_tables(out, g, &table, &dfas);
    emit_token_matcher_helpers(out, g, &dfas.starts);
    emit_lex_fn(out, g);
    emit_highlight_fn(out, g);
    emit_multi_nonterm_lr_parser(out, g, ctx, &table, &dfas);
    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_parse_str(src: String) -> Result<Option<{ast_rust}>, &'static str> {{\n    Ok(__kayo_parse_str_with_span_{gname}(&src)?.map(|(ast, _, _)| ast))\n}}\n"
    );
    emit_cst_and_unparse_fns(out, g, ctx);

    emit_wrappers(out, g, ctx);
}

pub(super) fn emit_wrappers(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    let ast_rust = grammar_ast_rust_type(&g.ast_ty, ctx);
    let _ = writeln!(
        out,
        "pub fn {}_lex(src: String) -> Vec<String> {{ __kayo_fn_{gname}_lex(src).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_parse(toks: Vec<String>) -> Option<{ast_rust}> {{ __kayo_fn_{gname}_parse(toks).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_parse_str(src: String) -> Option<{ast_rust}> {{ __kayo_fn_{gname}_parse_str(src).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_parse_cst(src: String) -> Option<Cst<{ast_rust}>> {{ __kayo_fn_{gname}_parse_cst(src).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_parse_arena(src: String) -> Result<SyntaxArena, String> {{ __kayo_fn_{gname}_parse_arena(src).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_unparse_cst(cst: Cst<{ast_rust}>) -> String {{ __kayo_fn_{gname}_unparse_cst(cst).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_unparse(ast: {ast_rust}) -> String {{ __kayo_fn_{gname}_unparse(ast).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_highlight(toks: Vec<String>) -> Vec<(String, String)> {{ __kayo_fn_{gname}_highlight(toks).expect(\"kayo refusal\") }}\n",
        rust_ident(gname)
    );
}

fn emit_lex_fn(out: &mut String, g: &CoreGrammar) {
    let gname = &g.name;
    let sym_lits = crate::lang::grammar_lr::symbolic_literals(g);
    let lits_arr: Vec<String> = sym_lits.iter().map(|s| format!("{s:?}")).collect();
    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_lex(src: String) -> Result<Vec<String>, &'static str> {{"
    );
    let _ = writeln!(
        out,
        "    const SYM_LITS: &[&str] = &[{}];",
        lits_arr.join(", ")
    );
    out.push_str(
        r#"    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() { i += 1; continue; }
        if bytes[i..].starts_with(b"//") && !SYM_LITS.contains(&"//") {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' { i += 1; }
            continue;
        }
        if bytes[i..].starts_with(b"/*") && !SYM_LITS.contains(&"/*") {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') { i += 1; }
            i = (i + 2).min(bytes.len());
            continue;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() { i += 2; continue; }
                if bytes[i] == b'"' { i += 1; break; }
                i += 1;
            }
            out.push(String::from(&src[start..i]));
            continue;
        }
        if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
            let start = i;
            i += 2;
            while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') { i += 1; }
            out.push(String::from(&src[start..i]));
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') { i += 1; }
            out.push(String::from(&src[start..i]));
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') { i += 1; }
            if let Some(&lit) = SYM_LITS.iter().find(|&&lit| src[start..].starts_with(lit)) {
                i = i.max(start + lit.len());
            }
            out.push(String::from(&src[start..i]));
            continue;
        }
        let rest = &src[i..];
        if let Some(&m) = SYM_LITS.iter().find(|&&lit| rest.starts_with(lit)) {
            out.push(String::from(m));
            i += m.len();
            continue;
        }
        if let Some(ch) = rest.chars().next() {
            let mut s = String::new();
            s.push(ch);
            out.push(s);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    Ok(out)
}
"#,
    );
}

fn emit_token_matcher_helpers(out: &mut String, g: &CoreGrammar, starts: &[Option<u32>]) {
    let gname = &g.name;
    let t = format!("__kayo_tables_{gname}");
    for (idx, spec) in g.tokens.iter().enumerate() {
        let _ = writeln!(out, "fn __kayo_tok_dfa_{gname}_{idx}(s: &str) -> bool {{");
        let _ = writeln!(out, "    !s.is_empty() && __kayo_prefix_{gname}_{idx}(s) == s.len()\n}}");
        let _ = writeln!(out, "fn __kayo_prefix_{gname}_{idx}(s: &str) -> usize {{");
        if let Some(start) = starts.get(idx).copied().flatten() {
            let _ = writeln!(
                out,
                "    {t}::dfa_prefix({t}::DFA_ROWS, {t}::DFA_TRANS, {t}::DFA_ACCEPT, {start}, s)\n}}\n"
            );
        } else {
            let _ = writeln!(out, "    if s.starts_with({:?}) {{ {} }} else {{ 0 }}\n}}\n", spec.pattern, spec.pattern.len());
        }
    }
}

fn emit_highlight_fn(out: &mut String, g: &CoreGrammar) {
    let gname = &g.name;
    let classes = crate::lang::cst::GrammarLiteralClasses::from_grammar(g);
    let kw_lits = &classes.keywords;
    let op_lits = &classes.operators;
    let punct_lits = &classes.punctuation;

    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_highlight(toks: Vec<String>) -> Result<Vec<(String, String)>, &'static str> {{"
    );
    out.push_str("    let mut out = Vec::with_capacity(toks.len());\n");
    out.push_str("    for t in toks {\n");
    out.push_str("        let cls = ");
    if !punct_lits.is_empty() {
        let ps: Vec<String> = punct_lits.iter().map(|s| format!("{s:?}")).collect();
        let _ = write!(
            out,
            "if matches!(t.as_str(), {}) {{ \"punctuation\" }} else ",
            ps.join(" | ")
        );
    }
    if !kw_lits.is_empty() {
        let ks: Vec<String> = kw_lits.iter().map(|s| format!("{s:?}")).collect();
        let _ = write!(
            out,
            "if matches!(t.as_str(), {}) {{ \"keyword\" }} else ",
            ks.join(" | ")
        );
    }
    if !op_lits.is_empty() {
        let os: Vec<String> = op_lits.iter().map(|s| format!("{s:?}")).collect();
        let _ = write!(
            out,
            "if matches!(t.as_str(), {}) {{ \"operator\" }} else ",
            os.join(" | ")
        );
    }
    for (idx, tok) in g.tokens.iter().enumerate() {
        if tok.is_skip {
            continue;
        }
        let scope = if tok.scope.is_empty() {
            "token"
        } else {
            tok.scope.as_str()
        };
        let _ = write!(
            out,
            "if __kayo_tok_dfa_{gname}_{idx}(&t) {{ {scope:?} }} else "
        );
    }
    out.push_str("{ \"unknown\" };\n");
    out.push_str("        out.push((t, String::from(cls)));\n");
    out.push_str("    }\n    Ok(out)\n}\n\n");
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "self-contained table-driven LALR(1) Rust codegen for multi-nonterminal grammars"
)]
fn emit_multi_nonterm_lr_parser(
    out: &mut String,
    g: &CoreGrammar,
    ctx: &TypeCtx,
    table: &LrTable,
    dfas: &PackedDfas,
) {
    let gname = &g.name;
    let ast = &g.ast_ty;
    let ast_rust = grammar_ast_rust_type(ast, ctx);
    let t = format!("__kayo_tables_{gname}");
    let val_enum = format!("__KayoLrVal_{gname}");

    // 1. Emit tagged stack value enum (keyed by unique AST type name so nonterminals sharing an
    //    AST type pass values through seamlessly!)
    let unique_ast_tys: BTreeSet<&str> = g.nonterms.iter().map(|nt| nt.ast_ty.as_str()).collect();
    let _ = writeln!(out, "#[derive(Clone, Debug)]");
    let _ = writeln!(out, "enum {val_enum} {{");
    out.push_str("    Unit,\n");
    out.push_str("    Bool(bool),\n");
    out.push_str("    Str(String),\n");
    out.push_str("    Int(KayoInt),\n    Wide(KayoU256),\n");
    out.push_str("    Opt(Option<Box<Self>>),\n");
    out.push_str("    List(Vec<Self>),\n");
    for ty in &unique_ast_tys {
        if matches!(
            *ty,
            "Str" | "Bool" | "Int" | "U8" | "U16" | "U32" | "U64" | "I64" | "U256" | "Unit"
        ) {
            continue;
        }
        let _ = writeln!(out, "    Ast_{ty}({}),", grammar_ast_rust_type(ty, ctx));
    }
    out.push_str("}\n\n");

    if let Some(slots) = &ctx.coverage {
        let _ = writeln!(
            out,
            "impl {val_enum} {{ fn child(&self, parent: usize) {{ match self {{"
        );
        let mut seen = BTreeSet::new();
        for rule in g.nonterms.iter().flat_map(|nt| &nt.rules) {
            let (en, vn, pat) = match &rule.rhs {
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                } => (enum_name, variant, "(..)"),
                GrammarRhs::UnitCtor { enum_name, variant } => (enum_name, variant, ""),
                GrammarRhs::BracketVar(_) => continue,
            };
            if seen.insert((en, vn)) {
                let id = slots.id(&format!("grammar_parse::{gname}::{en}::{vn}"));
                let en_rust = ctx.rust_named_type(en);
                let _ = writeln!(
                    out,
                    "Self::Ast_{en}({en_rust}::{vn}{pat}) => __cov::path(parent,{id}),"
                );
            }
        }
        out.push_str("_ => {} } }\n");
        // Emit slot-aware Tribble helper `child_slot` for exact CoreEval == Native parity.
        let _ = writeln!(
            out,
            "fn child_slot(&self, parent_key: &str, nt_slot: usize) {{ let ck: &str = match self {{"
        );
        seen.clear();
        for rule in g.nonterms.iter().flat_map(|nt| &nt.rules) {
            let (en, vn, pat) = match &rule.rhs {
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                } => (enum_name, variant, "(..)"),
                GrammarRhs::UnitCtor { enum_name, variant } => (enum_name, variant, ""),
                GrammarRhs::BracketVar(_) => continue,
            };
            if seen.insert((en, vn)) {
                let ck = format!("{gname}::{en}::{vn}");
                let en_rust = ctx.rust_named_type(en);
                let _ = writeln!(out, "Self::Ast_{en}({en_rust}::{vn}{pat}) => {ck:?},");
            }
        }
        out.push_str("_ => return, };\nmatch (parent_key, nt_slot, ck) {\n");
        for (parent, slot, child) in &slots.schema.static_syntax_slots {
            if parent.starts_with(&format!("{gname}::"))
                && let Some(sid) = slots.try_id(&crate::lang::coverage::CoverageSchema::syntax_slot_id(
                    parent, *slot, child,
                ))
            {
                let _ = writeln!(
                    out,
                    "({parent:?}, {slot}, {child:?}) => __cov::mark_parse({sid}),"
                );
            }
        }
        out.push_str("_ => {}\n} } }\n");

        // Negative LR(1) & lexer boundary coverage helpers for exact CoreEval == Native parity.
        let _ = writeln!(
            out,
            "fn __kayo_cov_non_assoc_{gname}(state: usize, tid: usize) {{ match (state, tid) {{"
        );
        let mut seen_non_assoc: BTreeSet<(usize, usize)> = BTreeSet::new();
        for &cell in &table.resolved_conflicts {
            if cell.kind == crate::lang::grammar_lr::ResolvedConflictKind::NonAssocReject
                && seen_non_assoc.insert((cell.state, cell.lookahead_term))
                && let Some(key) =
                    crate::lang::cst_runtime::grammar_non_assoc_key_at(g, cell.state, cell.lookahead_term)
                && let Some(sid) = slots.try_id(&format!("lr_non_assoc::{gname}::{key}"))
            {
                let _ = writeln!(
                    out,
                    "({}, {}) => __cov::mark_parse({sid}),",
                    cell.state, cell.lookahead_term
                );
            }
        }
        out.push_str("_ => {} } }\n");

        let _ = writeln!(
            out,
            "fn __kayo_cov_lr_err_{gname}(state: usize) {{ match state {{"
        );
        let mut by_slot: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for st in 0..table.actions.len() {
            if let Some(nt) = crate::lang::cst_runtime::grammar_lr_error_nt_class(g, st)
                && let Some(sid) = slots.try_id(&format!("lr_error::{gname}::{nt}"))
            {
                by_slot.entry(sid).or_default().push(st);
            }
        }
        for (sid, sts) in by_slot {
            let pat = sts
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" | ");
            let _ = writeln!(out, "{pat} => __cov::mark_parse({sid}),");
        }
        out.push_str("_ => {} } }\n");

        // Merge-hazard boundary helper (zero allocations).
        let _ = writeln!(
            out,
            "fn __kayo_cov_merge_hazard_{gname}(prev: &str, cur: &str) {{"
        );
        let prefix = format!("tok_boundary::{gname}::merge_hazard::");
        for bkey in &slots.schema.static_lexer_boundaries {
            if let Some(lit) = bkey.strip_prefix(&prefix)
                && let Some(sid) = slots.try_id(bkey)
            {
                let _ = writeln!(
                    out,
                    "if prev.len() + cur.len() == {} && {lit:?}.starts_with(prev) && {lit:?}.ends_with(cur) {{ __cov::mark_parse({sid}); }}",
                    lit.len()
                );
            }
        }
        out.push_str("}\n");

        // Nullable-empty token boundary helper for `G_parse` token-list inputs.
        let _ = writeln!(
            out,
            "fn __kayo_cov_nullable_empty_{gname}(state: usize) {{"
        );
        for spec in &g.tokens {
            if !spec.is_skip
                && let Some(&tid) = table.cfg.tok_to_term.get(&spec.name)
                && g.token_dfas.get(&spec.name).is_some_and(|dfa| {
                    dfa.states
                        .get(dfa.start as usize)
                        .is_some_and(|st| st.accept)
                })
                && let Some(sid) =
                    slots.try_id(&format!("tok_boundary::{gname}::{}::nullable_empty", spec.name))
            {
                let _ = writeln!(
                    out,
                    "if __kayo_lr_act_{gname}(state, {tid}) != 0 {{ __cov::mark_parse({sid}); }}"
                );
            }
        }
        out.push_str("}\n");

        // Non-accepting DFA prefix classifier using PackedDfas (exact parity with `grammar_classify_lex_prefix`).
        let single_byte_valid = crate::lang::cst_runtime::grammar_single_byte_valid(g);
        let shadowed_bytes: Vec<String> = single_byte_valid
            .iter()
            .enumerate()
            .filter(|&(_, &v)| v)
            .map(|(b, _)| b.to_string())
            .collect();
        let first_shadowed_expr = if shadowed_bytes.is_empty() {
            "false".to_owned()
        } else {
            format!("matches!(bytes[0], {})", shadowed_bytes.join(" | "))
        };
        let _ = writeln!(
            out,
            "fn __kayo_cov_lex_prefix_{gname}(state: usize, rest: &str) -> bool {{\n    let _ = state;\n    let bytes = rest.as_bytes();\n    if bytes.is_empty() {{ return false; }}\n    let __first_1b = {first_shadowed_expr};\n    let _ = __first_1b;\n    let mut __best_w: usize = 0;\n    let mut __best_sids: Vec<usize> = Vec::new();"
        );
        for (tok_idx, comment_idx, _) in crate::lang::cst_runtime::grammar_skip_comment_specs(g) {
            if let Some(sid) =
                slots.try_id(&format!("lex_prefix::{gname}::comment_{comment_idx}"))
                && let Some(Some(start)) = dfas.starts.get(tok_idx)
            {
                let _ = writeln!(
                    out,
                    "    {{ let __w = {t}::dfa_non_accepting_walk({t}::DFA_ROWS, {t}::DFA_TRANS, {t}::DFA_ACCEPT, {start}, rest); if __w > 0 && !(__w == 1 && __first_1b) {{ if __w > __best_w {{ __best_w = __w; __best_sids.clear(); __best_sids.push({sid}); }} else if __w == __best_w {{ __best_sids.push({sid}); }} }} }}"
                );
            }
        }
        for (tok_idx, spec) in g.tokens.iter().enumerate() {
            if !spec.is_skip
                && let Some(&tid) = table.cfg.tok_to_term.get(&spec.name)
                && let Some(sid) = slots.try_id(&format!("lex_prefix::{gname}::{}", spec.name))
                && let Some(Some(start)) = dfas.starts.get(tok_idx)
            {
                let _ = writeln!(
                    out,
                    "    if __kayo_lr_act_{gname}(state, {tid}) != 0 {{ let __w = {t}::dfa_non_accepting_walk({t}::DFA_ROWS, {t}::DFA_TRANS, {t}::DFA_ACCEPT, {start}, rest); if __w > 0 {{ if __w > __best_w {{ __best_w = __w; __best_sids.clear(); __best_sids.push({sid}); }} else if __w == __best_w {{ __best_sids.push({sid}); }} }} }}"
                );
            }
        }
        out.push_str("    let _ = __best_w;\n    if __best_sids.is_empty() { false } else { for __sid in __best_sids { __cov::mark_parse(__sid); } true }\n}\n");
    }

    // 2. Action lookup over the packed table: (state, tid) -> `lr_action_code`, 0 when absent.
    let _ = writeln!(
        out,
        "fn __kayo_lr_act_{gname}(state: usize, tid: usize) -> i32 {{\n    {t}::csr_find({t}::ACT_ROWS, {t}::ACT_KEYS, state, tid).and_then(|i| {t}::ACT_VALS.get(i).copied()).unwrap_or(0)\n}}\n"
    );

    // 3. Goto lookup over the packed table: (state, nt_idx) -> next state.
    let _ = writeln!(
        out,
        "fn __kayo_lr_goto_{gname}(state: usize, nt: usize) -> Option<usize> {{\n    {t}::csr_find({t}::GOTO_ROWS, {t}::GOTO_KEYS, state, nt).and_then(|i| {t}::GOTO_VALS.get(i)).map(|&next| next as usize)\n}}\n"
    );

    // 4. Emit contextual token classifier with exact integer width range checks
    let _ = writeln!(
        out,
        "fn __kayo_lr_classify_{gname}(state: usize, tok: &str) -> Option<(usize, {val_enum})> {{"
    );
    let _ = writeln!(
        out,
        "    let lit_tid: Option<usize> = {t}::LITS.binary_search_by(|&(lit, _)| str::cmp(lit, tok)).ok().map(|i| {t}::LITS[i].1 as usize);"
    );
    let _ = writeln!(
        out,
        "    if let Some(tid) = lit_tid {{ if __kayo_lr_act_{gname}(state, tid) != 0 {{ return Some((tid, {val_enum}::Str(String::from(tok)))); }} }}"
    );
    for (idx, spec) in g.tokens.iter().enumerate() {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        let _ = writeln!(
            out,
            "    if __kayo_lr_act_{gname}(state, {tid}) != 0 && __kayo_tok_dfa_{gname}_{idx}(tok) {{"
        );
        emit_native_tok_parse(out, &val_enum, tid, &spec.ty, "tok", None);
        out.push_str("    }\n");
    }
    out.push_str("    None\n}\n\n");

    // 4b. Emit Van Wyk & Schwerdfeger (2007) context-aware DFA scanner & trivia skipper for
    //     `G_parse_str` and `G_parse_cst` (100% parity with `CoreEval`, `CST`, and `Lean`).
    emit_native_van_wyk_scanner(out, g, table, ctx, &val_enum);

    // 5. Shared LR reduction helper + pre-tokenized `G_parse` + context-aware `G_parse_str`
    emit_native_lr_reduce(out, g, table, ctx, &val_enum);

    let accept_unpack = emit_accept_unpack(&val_enum, ast);

    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_parse(mut toks: Vec<String>) -> Result<Option<{ast_rust}>, &'static str> {{"
    );
    out.push_str("    let mut states: Vec<usize> = vec![0];\n");
    let _ = writeln!(out, "    let mut vals: Vec<{val_enum}> = Vec::new();");
    out.push_str("    let mut pos = 0usize;\n");
    out.push_str("    loop {\n");
    out.push_str("        let Some(&st) = states.last() else { return Ok(None); };\n");
    // `grammar.parse_split`: split at the longest proper prefix `__kayo_lr_classify_{g}` accepts.
    let _ = writeln!(
        out,
        "        let (tid, tok_val) = if pos < toks.len() {{\n            if let Some(pair) = __kayo_lr_classify_{gname}(st, &toks[pos]) {{\n                pair\n            }} else {{\n                {nullable_hook}\n                let cur = toks[pos].clone();\n                let mut hit = None;\n                for split_at in (1..cur.len()).rev() {{\n                    if !cur.is_char_boundary(split_at) {{ continue; }}\n                    let prefix = &cur[..split_at];\n                    if let Some(pair) = __kayo_lr_classify_{gname}(st, prefix) {{\n                        let rest = String::from(&cur[split_at..]);\n                        toks[pos] = String::from(prefix);\n                        toks.insert(pos + 1, rest);\n                        hit = Some(pair);\n                        break;\n                    }}\n                }}\n                let Some(pair) = hit else {{ {parse_err_hook} return Ok(None); }};\n                pair\n            }}\n        }} else {{ (0usize, {val_enum}::Unit) }};",
        nullable_hook = if ctx.coverage.is_some() {
            format!("if toks[pos].is_empty() {{ __kayo_cov_nullable_empty_{gname}(st); }}")
        } else {
            String::new()
        },
        parse_err_hook = if ctx.coverage.is_some() {
            format!("if !__kayo_cov_lex_prefix_{gname}(st, &cur) {{ __kayo_cov_lr_err_{gname}(st); }}")
        } else {
            String::new()
        }
    );
    let _ = writeln!(out, "        let act = __kayo_lr_act_{gname}(st, tid);");
    if ctx.coverage.is_some() {
        let _ = writeln!(
            out,
            "        if act == 0 {{ __kayo_cov_lr_err_{gname}(st); return Ok(None); }}\n        if act == i32::MIN {{ __kayo_cov_non_assoc_{gname}(st, tid); return Ok(None); }}"
        );
    } else {
        out.push_str("        if act == 0 || act == i32::MIN { return Ok(None); }\n");
    }
    let _ = writeln!(
        out,
        "        if act == i32::MAX {{\n            return Ok(vals.pop().and_then(|__v| {accept_unpack}));\n        }}"
    );
    out.push_str("        if act > 0 {\n            states.push((act - 1) as usize);\n            vals.push(tok_val);\n            pos += 1;\n            continue;\n        }\n");
    let _ = writeln!(
        out,
        "        if !__kayo_lr_reduce_{gname}((-act - 1) as usize, &mut states, &mut vals, None) {{ return Ok(None); }}\n    }}\n}}\n"
    );

    let _ = writeln!(
        out,
        "fn __kayo_parse_str_with_span_{gname}(src: &str) -> Result<Option<({ast_rust}, usize, usize)>, &'static str> {{"
    );
    let skip_err_0 = if ctx.coverage.is_some() {
        format!("if let Some(__r) = src.get(__fp..) {{ if !__kayo_cov_lex_prefix_{gname}(0, __r) {{ __kayo_cov_lr_err_{gname}(0); }} }} ")
    } else {
        String::new()
    };
    let _ = writeln!(
        out,
        "    let start = match __kayo_skip_trivia_{gname}(src, 0) {{ Ok(__p) => __p, Err(__fp) => {{ let _ = __fp; {skip_err_0}return Ok(None); }} }};"
    );
    out.push_str("    let mut states: Vec<usize> = vec![0];\n");
    let _ = writeln!(out, "    let mut vals: Vec<{val_enum}> = Vec::new();");
    out.push_str("    let mut spans: Vec<(usize, usize)> = Vec::new();\n");
    out.push_str("    let mut pos = start;\n");
    if ctx.coverage.is_some() {
        out.push_str("    let mut prev_tok: Option<&str> = None;\n");
    }
    out.push_str("    loop {\n");
    out.push_str("        let Some(&st) = states.last() else { return Ok(None); };\n");
    let scan_err = if ctx.coverage.is_some() {
        format!("let __hit = src.get(pos..).is_some_and(|__r| __kayo_cov_lex_prefix_{gname}(st, __r)); if !__hit {{ __kayo_cov_lr_err_{gname}(st); }} ")
    } else {
        String::new()
    };
    let _ = writeln!(
        out,
        "        let Some((tid, next_pos, tok_val)) = __kayo_scan_at_{gname}(st, src, pos) else {{ {scan_err}return Ok(None); }};"
    );
    let _ = writeln!(out, "        let act = __kayo_lr_act_{gname}(st, tid);");
    if ctx.coverage.is_some() {
        let _ = writeln!(
            out,
            "        if act == 0 {{ __kayo_cov_lr_err_{gname}(st); return Ok(None); }}\n        if act == i32::MIN {{ __kayo_cov_non_assoc_{gname}(st, tid); return Ok(None); }}"
        );
    } else {
        out.push_str("        if act == 0 || act == i32::MIN { return Ok(None); }\n");
    }
    let _ = writeln!(
        out,
        "        if act == i32::MAX {{\n            let (__rs, __re) = spans.pop().unwrap_or((start, start));\n            return Ok(vals.pop().and_then(|__v| {accept_unpack}).map(|ast| (ast, __rs, __re)));\n        }}"
    );
    let prev_update = if ctx.coverage.is_some() {
        format!(
            "let __cur_tok = &src[pos..next_pos]; if let Some(__p) = prev_tok {{ if !__cur_tok.is_empty() {{ __kayo_cov_merge_hazard_{gname}(__p, __cur_tok); }} }} if !__cur_tok.is_empty() {{ prev_tok = Some(__cur_tok); }} "
        )
    } else {
        String::new()
    };
    let skip_err_next = if ctx.coverage.is_some() {
        format!("let __next_st = (act - 1) as usize; if let Some(__r) = src.get(__fp..) {{ if !__kayo_cov_lex_prefix_{gname}(__next_st, __r) {{ __kayo_cov_lr_err_{gname}(__next_st); }} }} ")
    } else {
        String::new()
    };
    let _ = writeln!(
        out,
        "        if act > 0 {{\n            {prev_update}states.push((act - 1) as usize);\n            vals.push(tok_val);\n            spans.push((pos, next_pos));\n            let after = match __kayo_skip_trivia_{gname}(src, next_pos) {{ Ok(__p) => __p, Err(__fp) => {{ let _ = __fp; {skip_err_next}return Ok(None); }} }};\n            pos = after;\n            continue;\n        }}"
    );
    let _ = writeln!(
        out,
        "        if !__kayo_lr_reduce_{gname}((-act - 1) as usize, &mut states, &mut vals, Some((&mut spans, pos))) {{ return Ok(None); }}\n    }}\n}}\n"
    );
}

#[inline(never)]
#[expect(
    clippy::too_many_lines,
    reason = "emits shared LALR(1) reduction dispatcher for pre-tokenized and Van Wyk parsers"
)]
fn emit_native_lr_reduce(
    out: &mut String,
    g: &CoreGrammar,
    table: &crate::lang::grammar_lr::LrTable,
    ctx: &TypeCtx,
    val_enum: &str,
) {
    let gname = &g.name;
    let _ = writeln!(
        out,
        "fn __kayo_lr_reduce_{gname}(prod_idx: usize, states: &mut Vec<usize>, vals: &mut Vec<{val_enum}>, spans: Option<(&mut Vec<(usize, usize)>, usize)>) -> bool {{"
    );
    out.push_str("    let (lhs_nt, pop_n, reduced) = match prod_idx {\n");

    for (pidx, prod) in table.cfg.prods.iter().enumerate().skip(1) {
        let lhs = prod.lhs;
        let lhs_ast_ty = table.cfg.nonterms[lhs].ast_ty.as_str();
        let pop_n = prod.rhs.len();
        let _ = writeln!(out, "        {pidx} => {{");
        if pop_n > 0 {
            let _ = writeln!(
                out,
                "            if states.len() <= {pop_n} || vals.len() < {pop_n} {{ return false; }}"
            );
            let _ = writeln!(out, "            let __start = vals.len() - {pop_n};");
            let _ = writeln!(
                out,
                "            let mut __ch: Vec<{val_enum}> = vals.drain(__start..).collect();"
            );
            let _ = writeln!(
                out,
                "            states.truncate(states.len() - {pop_n});"
            );
        } else {
            let _ = writeln!(
                out,
                "            let mut __ch: Vec<{val_enum}> = Vec::new();"
            );
        }
        if let Some(slots) = &ctx.coverage
            && let CfgAction::UserRule { rhs, arg_slots } = &prod.action
        {
            let label = slots.id(&format!("grammar::{gname}::{}", prod.label));
            match rhs {
                GrammarRhs::BracketVar(_) => {
                    let _ = writeln!(out, "__cov::reduce({label}, None);");
                }
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                }
                | GrammarRhs::UnitCtor { enum_name, variant } => {
                    let parent_key = format!("{gname}::{enum_name}::{variant}");
                    let parent = slots.id(&format!("grammar_parse::{parent_key}"));
                    let _ = writeln!(out, "if __cov::reduce({label}, Some({parent})) {{");
                    for &slot in arg_slots {
                        let nt_slot = matches!(prod.rhs.get(slot), Some(CfgSym::NonTerm(_))).then(|| {
                            prod.rhs[..slot]
                                .iter()
                                .filter(|sym| matches!(sym, CfgSym::NonTerm(_)))
                                .count()
                        });
                        if let Some(ns) = nt_slot {
                            let _ = writeln!(
                                out,
                                "match &__ch[{slot}] {{ {val_enum}::List(xs) => for x in xs {{ x.child({parent}); x.child_slot({parent_key:?}, {ns}); }}, {val_enum}::Opt(Some(x)) => {{ x.child({parent}); x.child_slot({parent_key:?}, {ns}); }}, x => {{ x.child({parent}); x.child_slot({parent_key:?}, {ns}); }} }}"
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "match &__ch[{slot}] {{ {val_enum}::List(xs) => for x in xs {{ x.child({parent}); }}, {val_enum}::Opt(Some(x)) => x.child({parent}), x => x.child({parent}) }}"
                            );
                        }
                    }
                    out.push_str("}\n");
                }
            }
        }
        match &prod.action {
            CfgAction::Accept => {
                let _ = writeln!(out, "            ({lhs}, {pop_n}, {val_enum}::Unit)");
            }
            CfgAction::OptNone => {
                let _ = writeln!(
                    out,
                    "            ({lhs}, {pop_n}, {val_enum}::Opt(None))"
                );
            }
            CfgAction::OptSome => {
                let _ = writeln!(
                    out,
                    "            let __v = __ch.pop().unwrap_or({val_enum}::Unit); ({lhs}, {pop_n}, {val_enum}::Opt(Some(Box::new(__v))))"
                );
            }
            CfgAction::ListEmpty => {
                let _ = writeln!(
                    out,
                    "            ({lhs}, {pop_n}, {val_enum}::List(Vec::new()))"
                );
            }
            CfgAction::ListSingle => {
                let _ = writeln!(
                    out,
                    "            let __v = __ch.pop().unwrap_or({val_enum}::Unit); ({lhs}, {pop_n}, {val_enum}::List(vec![__v]))"
                );
            }
            CfgAction::ListPush => {
                let _ = writeln!(
                    out,
                    "            let __elem = __ch.pop().unwrap_or({val_enum}::Unit); let mut __xs = match __ch.pop() {{ Some({val_enum}::List(v)) => v, _ => return false }}; __xs.push(__elem); ({lhs}, {pop_n}, {val_enum}::List(__xs))"
                );
            }
            CfgAction::ListSepPush => {
                let _ = writeln!(
                    out,
                    "            let __elem = __ch.pop().unwrap_or({val_enum}::Unit); let _ = __ch.pop(); let mut __xs = match __ch.pop() {{ Some({val_enum}::List(v)) => v, _ => return false }}; __xs.push(__elem); ({lhs}, {pop_n}, {val_enum}::List(__xs))"
                );
            }
            CfgAction::PassThrough if pop_n > 1 => {
                // Trailing-separator production `L -> L sep`: pass slot 0, drop the separator.
                let _ = writeln!(
                    out,
                    "                let __v = __ch.drain(..).next().unwrap_or({val_enum}::Unit); ({lhs}, {pop_n}, __v)"
                );
            }
            CfgAction::PassThrough => {
                let _ = writeln!(
                    out,
                    "            let __v = __ch.pop().unwrap_or({val_enum}::Unit); ({lhs}, {pop_n}, __v)"
                );
            }
            CfgAction::UserRule { rhs, arg_slots } => match rhs {
                GrammarRhs::BracketVar(_) => {
                    if let Some(slot) = arg_slots.first() {
                        let _ = writeln!(
                            out,
                            "            ({lhs}, {pop_n}, __ch[{slot}].clone())"
                        );
                    } else {
                        out.push_str("            return false;\n");
                    }
                }
                GrammarRhs::UnitCtor { enum_name, variant } => {
                    let en_rust = ctx.rust_named_type(enum_name);
                    let _ = writeln!(
                        out,
                        "            ({lhs}, {pop_n}, {val_enum}::{}({en_rust}::{variant}))",
                        lr_ast_variant(lhs_ast_ty)
                    );
                }
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                } => {
                    let expected_tys = ctx.enum_tuples.get(&(enum_name.clone(), variant.clone()));
                    let mut arg_exprs = Vec::new();
                    for (arg_i, &slot) in arg_slots.iter().enumerate() {
                        let raw_expr = format!("__ch[{slot}].clone()");
                        let sym = prod.rhs.get(slot).copied();
                        let unpacked = if let Some(ts) = expected_tys
                            && let Some(ty) = ts.get(arg_i)
                        {
                            let inner =
                                emit_lr_unpack(val_enum, &raw_expr, ty, sym, &table.cfg.nonterms);
                            if ctx.is_boxed_field(enum_name, ty) {
                                format!("Box::new({inner})")
                            } else {
                                inner
                            }
                        } else {
                            emit_lr_unpack_fallback(val_enum, &raw_expr, sym, &table.cfg.nonterms)
                        };
                        arg_exprs.push(unpacked);
                    }
                    let en_rust = ctx.rust_named_type(enum_name);
                    let _ = writeln!(
                        out,
                        "            ({lhs}, {pop_n}, {val_enum}::{}({en_rust}::{variant}({})))",
                        lr_ast_variant(lhs_ast_ty),
                        arg_exprs.join(", ")
                    );
                }
            },
        }
        out.push_str("        }\n");
    }
    out.push_str("        _ => return false,\n    };\n");
    out.push_str("    let Some(&top_st) = states.last() else { return false; };\n");
    let _ = writeln!(
        out,
        "    let Some(next_st) = __kayo_lr_goto_{gname}(top_st, lhs_nt) else {{ return false; }};"
    );
    out.push_str("    states.push(next_st);\n");
    out.push_str("    vals.push(reduced);\n");
    out.push_str("    if let Some((spans, cur_pos)) = spans {\n");
    out.push_str("        let __sp = if pop_n == 0 {\n");
    out.push_str("            (cur_pos, cur_pos)\n");
    out.push_str("        } else {\n");
    out.push_str("            let __s = spans[spans.len() - pop_n].0;\n");
    out.push_str("            let __e = spans[spans.len() - 1].1;\n");
    out.push_str("            spans.truncate(spans.len() - pop_n);\n");
    out.push_str("            (__s, __e)\n");
    out.push_str("        };\n");
    out.push_str("        spans.push(__sp);\n");
    out.push_str("    }\n");
    out.push_str("    true\n}\n\n");
}

#[inline(never)]
fn emit_native_van_wyk_scanner(
    out: &mut String,
    g: &CoreGrammar,
    table: &crate::lang::grammar_lr::LrTable,
    ctx: &TypeCtx,
    val_enum: &str,
) {
    let gname = &g.name;
    let has_block_slash_star = crate::lang::grammar_lr::grammar_has_slash_star_block_comment(g);
    let _ = writeln!(
        out,
        "fn __kayo_skip_trivia_{gname}(src: &str, mut pos: usize) -> Result<usize, usize> {{"
    );
    let skip_idxs: Vec<usize> = g
        .tokens
        .iter()
        .enumerate()
        .filter(|(_, t)| t.is_skip)
        .map(|(idx, _)| idx)
        .collect();
    if skip_idxs.is_empty() {
        out.push_str("    let b = src.as_bytes();\n    while pos < b.len() && b[pos].is_ascii_whitespace() { pos += 1; }\n    Ok(pos)\n}\n\n");
    } else {
        let comment_specs = crate::lang::cst_runtime::grammar_skip_comment_specs(g);
        let overlap_slots: std::collections::BTreeMap<usize, usize> = ctx
            .coverage
            .as_ref()
            .map(|slots| {
                comment_specs
                    .iter()
                    .filter(|&&(_, _, ov)| ov)
                    .filter_map(|&(tok_idx, cidx, _)| {
                        let sid = slots.try_id(&format!(
                            "tok_boundary::{gname}::comment_{cidx}::ws_comment_overlap"
                        ))?;
                        Some((tok_idx, sid))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let comment_tok_set: BTreeSet<usize> = comment_specs.iter().map(|&(ti, _, _)| ti).collect();

        out.push_str("    let b = src.as_bytes();\n    while pos < b.len() {\n        let mut skip = 0usize;\n");
        if !overlap_slots.is_empty() {
            out.push_str("        let mut best_ws = 0usize;\n        let mut best_overlaps: Vec<usize> = Vec::new();\n        let mut best_is_comment = false;\n");
        }
        for idx in &skip_idxs {
            let is_comment = comment_tok_set.contains(idx);
            if overlap_slots.is_empty() {
                let _ = writeln!(
                    out,
                    "        let __m = __kayo_prefix_{gname}_{idx}(&src[pos..]);\n        if __m > 0 && src.is_char_boundary(pos + __m) {{ skip = skip.max(__m); }}"
                );
            } else {
                let push_stmt = overlap_slots.get(idx).map_or_else(
                    String::new,
                    |sid| format!(" best_overlaps.push({sid});"),
                );
                if is_comment {
                    let _ = writeln!(
                        out,
                        "        let __m = __kayo_prefix_{gname}_{idx}(&src[pos..]);\n        if __m > 0 && src.is_char_boundary(pos + __m) {{ if (!best_is_comment && __m >= skip) || (best_is_comment && __m > skip) {{ skip = __m; best_overlaps.clear();{push_stmt} best_is_comment = true; }} else if best_is_comment && __m == skip {{{push_stmt} }} }}"
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "        let __m = __kayo_prefix_{gname}_{idx}(&src[pos..]);\n        if __m > 0 && src.is_char_boundary(pos + __m) {{ if __m > best_ws {{ best_ws = __m; }} if __m > skip {{ skip = __m; best_overlaps.clear(); best_is_comment = false; }} }}"
                    );
                }
            }
        }
        if overlap_slots.is_empty() {
            out.push_str("        if skip > 0 { pos += skip; continue; }\n");
        } else {
            out.push_str("        let _ = best_is_comment;\n        if skip > 0 { if best_ws > 0 && !b[pos..pos + skip].iter().all(u8::is_ascii_whitespace) { for __sid in &best_overlaps { __cov::mark_parse(*__sid); } } pos += skip; continue; }\n");
        }
        if has_block_slash_star {
            out.push_str("        if b[pos..].starts_with(b\"/*\") { return Err(pos); }\n");
        }
        out.push_str("        break;\n    }\n    Ok(pos)\n}\n\n");
    }

    let mut lits_sorted: Vec<(&String, &usize)> = table
        .cfg
        .lit_to_term
        .iter()
        .filter(|(lit, _)| !lit.is_empty())
        .collect();
    lits_sorted.sort_by(|(a, _), (b, _)| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    let _ = writeln!(
        out,
        "fn __kayo_scan_at_{gname}(state: usize, src: &str, pos: usize) -> Option<(usize, usize, {val_enum})> {{"
    );
    let _ = writeln!(
        out,
        "    if pos >= src.len() {{ return Some((0usize, pos, {val_enum}::Unit)); }}"
    );
    out.push_str("    let rest = &src[pos..];\n    let rb = rest.as_bytes();\n");
    out.push_str("    let mut best_lit: Option<(usize, usize, &str)> = None;\n");
    if !lits_sorted.is_empty() {
        out.push_str("    const LITS: &[(&str, bool, usize)] = &[\n");
        for (lit, tid) in &lits_sorted {
            let ends_word = lit
                .as_bytes()
                .last()
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
            let _ = writeln!(out, "        ({lit:?}, {ends_word}, {tid}),");
        }
        out.push_str("    ];\n    for &(lit, ends_word, tid) in LITS {\n");
        let _ = writeln!(
            out,
            "        if __kayo_lr_act_{gname}(state, tid) == 0 || !rest.starts_with(lit) {{ continue; }}"
        );
        out.push_str("        if ends_word && rb.get(lit.len()).is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_') { continue; }\n");
        out.push_str("        best_lit = Some((tid, lit.len(), lit));\n        break;\n    }\n");
    }
    let _ = writeln!(
        out,
        "    let mut best_tok: Option<(usize, usize, {val_enum})> = None;"
    );
    for (idx, spec) in g.tokens.iter().enumerate() {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        let _ = writeln!(
            out,
            "    if __kayo_lr_act_{gname}(state, {tid}) != 0 {{\n        let __len = __kayo_prefix_{gname}_{idx}(rest);\n        if __len > 0 && rest.is_char_boundary(__len) && best_tok.as_ref().is_none_or(|(_, bl, _)| __len > *bl) {{\n            let __tok = &rest[..__len];"
        );
        emit_native_tok_parse(out, val_enum, tid, &spec.ty, "__tok", Some("__len"));
        out.push_str("        }\n    }\n");
    }
    let _ = writeln!(
        out,
        "    match (best_lit, best_tok) {{\n        (Some((ltid, llen, lstr)), Some((_, tlen, _))) if llen >= tlen => Some((ltid, pos + llen, {val_enum}::Str(String::from(lstr)))),\n        (Some((ltid, llen, lstr)), None) => Some((ltid, pos + llen, {val_enum}::Str(String::from(lstr)))),\n        (_, Some((ttid, tlen, tval))) => Some((ttid, pos + tlen, tval)),\n        (None, None) => None,\n    }}\n}}\n"
    );
}

/// Unified native token decoder emitter driven by closed [`TokenDecoder`] (shared between
/// `G_parse` classifier `assign_len == None` and Van Wyk scanner `assign_len == Some("__len")`).
fn emit_native_tok_parse(
    out: &mut String,
    val_enum: &str,
    tid: usize,
    ty: &TypeExpr,
    tok: &str,
    assign_len: Option<&str>,
) {
    use crate::lang::grammar_lr::{TokenDecoder, token_decoder_for_type};
    let indent = if assign_len.is_some() {
        "            "
    } else {
        "        "
    };
    let emit_hit = |val_expr: String| match assign_len {
        Some(len) => format!("best_tok = Some(({tid}, {len}, {val_expr}));"),
        None => format!("return Some(({tid}, {val_expr}));"),
    };
    match token_decoder_for_type(ty) {
        TokenDecoder::Str => {
            let hit = emit_hit(format!("{val_enum}::Str(String::from({tok}))"));
            let _ = writeln!(out, "{indent}{hit}");
        }
        TokenDecoder::Bool => {
            let hit_t = emit_hit(format!("{val_enum}::Bool(true)"));
            let hit_f = emit_hit(format!("{val_enum}::Bool(false)"));
            let _ = writeln!(
                out,
                "{indent}match {tok} {{ \"true\" => {{ {hit_t} }} \"false\" => {{ {hit_f} }} _ => {{}} }}"
            );
        }
        TokenDecoder::Int(w) => {
            let hit_int = emit_hit(format!("{val_enum}::Int(n)"));
            let hit_wide = emit_hit(format!("{val_enum}::Wide(KayoU256(w))"));
            match w {
                crate::lang::core_ir::IntWidth::U256 => {
                    let _ = writeln!(
                        out,
                        "{indent}if let Some(n) = __kayo_parse_int_tok({tok}) {{ if !n.negative() {{ if let Some(w) = n.checked_words() {{ {hit_wide} }} }} }}"
                    );
                }
                crate::lang::core_ir::IntWidth::U8 => {
                    let _ = writeln!(
                        out,
                        "{indent}if let Some(n) = __kayo_parse_int_tok({tok}) {{ if u8::try_from(n.clone()).is_ok() {{ {hit_int} }} }}"
                    );
                }
                crate::lang::core_ir::IntWidth::U16 => {
                    let _ = writeln!(
                        out,
                        "{indent}if let Some(n) = __kayo_parse_int_tok({tok}) {{ if u16::try_from(n.clone()).is_ok() {{ {hit_int} }} }}"
                    );
                }
                crate::lang::core_ir::IntWidth::U32 => {
                    let _ = writeln!(
                        out,
                        "{indent}if let Some(n) = __kayo_parse_int_tok({tok}) {{ if u32::try_from(n.clone()).is_ok() {{ {hit_int} }} }}"
                    );
                }
                crate::lang::core_ir::IntWidth::U64 => {
                    let _ = writeln!(
                        out,
                        "{indent}if let Some(n) = __kayo_parse_int_tok({tok}) {{ if u64::try_from(n.clone()).is_ok() {{ {hit_int} }} }}"
                    );
                }
                crate::lang::core_ir::IntWidth::I64 => {
                    let _ = writeln!(
                        out,
                        "{indent}if let Some(n) = __kayo_parse_int_tok({tok}) {{ if i64::try_from(n.clone()).is_ok() {{ {hit_int} }} }}"
                    );
                }
                crate::lang::core_ir::IntWidth::Int => {
                    let _ = writeln!(
                        out,
                        "{indent}if let Some(n) = __kayo_parse_int_tok({tok}) {{ {hit_int} }}"
                    );
                }
            }
        }
    }
}

fn emit_accept_unpack(val_enum: &str, ast: &str) -> String {
    match ast {
        "Str" => format!("match __v {{ {val_enum}::Str(v) => Some(v), _ => None }}"),
        "Bool" => format!("match __v {{ {val_enum}::Bool(v) => Some(v), _ => None }}"),
        "Int" => format!("match __v {{ {val_enum}::Int(v) => Some(v), _ => None }}"),
        "U256" => format!("match __v {{ {val_enum}::Wide(v) => Some(v), _ => None }}"),
        "U8" => format!("match __v {{ {val_enum}::Int(v) => u8::try_from(v).ok(), _ => None }}"),
        "U16" => format!("match __v {{ {val_enum}::Int(v) => u16::try_from(v).ok(), _ => None }}"),
        "U32" => format!("match __v {{ {val_enum}::Int(v) => u32::try_from(v).ok(), _ => None }}"),
        "U64" => format!("match __v {{ {val_enum}::Int(v) => u64::try_from(v).ok(), _ => None }}"),
        "I64" => format!("match __v {{ {val_enum}::Int(v) => i64::try_from(v).ok(), _ => None }}"),
        "Unit" => format!("match __v {{ {val_enum}::Unit => Some(()), _ => None }}"),
        other => format!("match __v {{ {val_enum}::Ast_{other}(v) => Some(v), _ => None }}"),
    }
}

fn emit_lr_unpack(
    val_enum: &str,
    expr: &str,
    ty: &TypeExpr,
    sym: Option<CfgSym>,
    nonterms: &[crate::lang::grammar_lr::CfgNonTerm],
) -> String {
    match ty {
        TypeExpr::Str => {
            format!("match {expr} {{ {val_enum}::Str(s) => s, _ => return false }}")
        }
        TypeExpr::Bool => {
            format!("match {expr} {{ {val_enum}::Bool(b) => b, _ => return false }}")
        }
        TypeExpr::U256 => {
            format!("match {expr} {{ {val_enum}::Wide(n) => n, _ => return false }}")
        }
        TypeExpr::Int => {
            format!("match {expr} {{ {val_enum}::Int(n) => n, _ => return false }}")
        }
        TypeExpr::U8 => {
            format!("match {expr} {{ {val_enum}::Int(n) => match u8::try_from(n) {{ Ok(v) => v, Err(_) => return false }}, _ => return false }}")
        }
        TypeExpr::U16 => {
            format!("match {expr} {{ {val_enum}::Int(n) => match u16::try_from(n) {{ Ok(v) => v, Err(_) => return false }}, _ => return false }}")
        }
        TypeExpr::U32 => {
            format!("match {expr} {{ {val_enum}::Int(n) => match u32::try_from(n) {{ Ok(v) => v, Err(_) => return false }}, _ => return false }}")
        }
        TypeExpr::U64 => {
            format!("match {expr} {{ {val_enum}::Int(n) => match u64::try_from(n) {{ Ok(v) => v, Err(_) => return false }}, _ => return false }}")
        }
        TypeExpr::I64 => {
            format!("match {expr} {{ {val_enum}::Int(n) => match i64::try_from(n) {{ Ok(v) => v, Err(_) => return false }}, _ => return false }}")
        }
        TypeExpr::Option(inner) => {
            let sub = emit_lr_unpack(val_enum, "*__o", inner, None, nonterms);
            format!(
                "match {expr} {{ {val_enum}::Opt(None) => None, {val_enum}::Opt(Some(__o)) => Some({sub}), _ => return false }}"
            )
        }
        TypeExpr::List(inner) => {
            let sub = emit_lr_unpack(val_enum, "__el", inner, None, nonterms);
            format!(
                "{{ let __items = match {expr} {{ {val_enum}::List(v) => v, _ => return false }}; let mut __out = Vec::with_capacity(__items.len()); for __el in __items {{ __out.push({sub}); }} __out }}"
            )
        }
        TypeExpr::Named(name, _) => {
            format!(
                "match {expr} {{ {val_enum}::{}(v) => v, _ => return false }}",
                lr_ast_variant(name)
            )
        }
        _ => emit_lr_unpack_fallback(val_enum, expr, sym, nonterms),
    }
}

fn emit_lr_unpack_fallback(
    val_enum: &str,
    expr: &str,
    sym: Option<CfgSym>,
    nonterms: &[crate::lang::grammar_lr::CfgNonTerm],
) -> String {
    match sym {
        Some(CfgSym::NonTerm(id)) if !nonterms[id].ast_ty.is_empty() => {
            let name = &nonterms[id].ast_ty;
            format!(
                "match {expr} {{ {val_enum}::{}(v) => v, _ => return false }}",
                lr_ast_variant(name)
            )
        }
        _ => format!("match {expr} {{ {val_enum}::Str(s) => s, _ => return false }}"),
    }
}

fn lr_ast_variant(ty: &str) -> String {
    match ty {
        "Str" => "Str".to_owned(),
        "Int" => "Int".to_owned(),
        other => format!("Ast_{other}"),
    }
}

pub(super) fn grammar_ast_rust_type(ty: &str, ctx: &TypeCtx) -> String {
    match ty {
        "Str" => "String".to_owned(),
        "Int" => "KayoInt".to_owned(),
        "Bool" => "bool".to_owned(),
        "U8" => "u8".to_owned(),
        "U16" => "u16".to_owned(),
        "U32" => "u32".to_owned(),
        "U64" => "u64".to_owned(),
        "I64" => "i64".to_owned(),
        "U256" => "KayoU256".to_owned(),
        "F32" => "KayoF32".to_owned(),
        "F64" => "KayoF64".to_owned(),
        "Bytes" => "KayoBytes".to_owned(),
        "Unit" => "()".to_owned(),
        other => ctx.rust_named_type(other),
    }
}

/// Must equal `MAX_UNPARSE_DEPTH` in `kayo-lang-core`'s `cst.rs`.
const MAX_UNPARSE_DEPTH: usize = 256;

/// Emit `__kayo_fn_<G>_parse_cst`, `__kayo_fn_<G>_unparse_cst`, and precedence-aware
/// `__kayo_fn_<G>_unparse` for `NativeLayer` parity with `CoreEval`.
#[expect(
    clippy::too_many_lines,
    reason = "generates per-nonterminal precedence-aware unparser and CST wrappers"
)]
fn emit_cst_and_unparse_fns(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    let ast_rust = grammar_ast_rust_type(&g.ast_ty, ctx);
    let parse = format!("__kayo_parse_str_with_span_{gname}(&src)");
    let parse = if ctx.coverage.is_some() {
        format!("__cov::cst(|| {parse})")
    } else {
        parse
    };
    let _ = writeln!(
        out,
        "#[allow(dead_code)]\nfn __kayo_fn_{gname}_parse_cst(src: String) -> Result<Option<Cst<{ast_rust}>>, &'static str> {{\n    let Some((ast, start, end)) = {parse}? else {{ return Ok(None); }};\n    let (line, col) = __kayo_line_col_at(&src, start);\n    Ok(Some(Cst {{ ast, span: Span {{ start: start as u64, end: end as u64, line, col }}, text: src }}))\n}}\n"
    );
    let _ = writeln!(
        out,
        "#[allow(dead_code)]\nfn __kayo_fn_{gname}_unparse_cst(cst: Cst<{ast_rust}>) -> Result<String, &'static str> {{ Ok(cst.text) }}\n"
    );
    let _ = writeln!(
        out,
        "#[allow(dead_code)]\nfn __kayo_fn_{gname}_parse_arena(src: String) -> Result<Result<SyntaxArena, String>, &'static str> {{\n    let line_index = LineIndex::new(&src);\n    let mut arena = SyntaxArena::new(src.clone());\n    let Ok(start) = __kayo_skip_trivia_{gname}(&src, 0) else {{\n        return Ok(Err(String::from(\"parse-error\")));\n    }};\n    let mut states: Vec<usize> = vec![0];\n    let mut node_stack: Vec<(u64, Option<(usize, usize)>)> = Vec::new();\n    let mut pos = start;\n    loop {{\n        let Some(&st) = states.last() else {{\n            return Ok(Err(String::from(\"parse-error\")));\n        }};\n        let Some((tid, next_pos, _)) = __kayo_scan_at_{gname}(st, &src, pos) else {{\n            return Ok(Err(String::from(\"parse-error\")));\n        }};\n        let act = __kayo_lr_act_{gname}(st, tid);\n        if act == 0 || act == i32::MIN {{\n            return Ok(Err(String::from(\"parse-error\")));\n        }}\n        if act == i32::MAX {{\n            let Some((root_id, _)) = node_stack.pop() else {{\n                return Ok(Err(String::from(\"parse-error\")));\n            }};\n            arena.set_root(root_id);\n            return Ok(Ok(arena));\n        }}\n        if act > 0 {{\n            let kind = __kayo_tables_{gname}::TERM_KINDS.get(tid).copied().unwrap_or(\"\");\n            let (line, col) = line_index.line_col(&src, pos);\n            let nid = arena.push_leaf(kind, pos, next_pos, line, col);\n            states.push((act - 1) as usize);\n            node_stack.push((nid, Some((pos, next_pos))));\n            let Ok(after) = __kayo_skip_trivia_{gname}(&src, next_pos) else {{\n                return Ok(Err(String::from(\"parse-error\")));\n            }};\n            pos = after;\n            continue;\n        }}\n        let prod_idx = (-act - 1) as usize;\n        let Some(&(lhs_nt, pop_n_u32, lhs_kind)) = __kayo_tables_{gname}::PROD_META.get(prod_idx) else {{\n            return Ok(Err(String::from(\"parse-error\")));\n        }};\n        let pop_n = pop_n_u32 as usize;\n        if states.len() <= pop_n || node_stack.len() < pop_n {{\n            return Ok(Err(String::from(\"parse-error\")));\n        }}\n        let ch_start = node_stack.len() - pop_n;\n        let mut child_ids: Vec<u64> = Vec::with_capacity(pop_n);\n        let mut first_span: Option<usize> = None;\n        let mut last_span: Option<usize> = None;\n        for (cid, sp) in node_stack.drain(ch_start..) {{\n            child_ids.push(cid);\n            if let Some((s, e)) = sp {{\n                if first_span.is_none() {{\n                    first_span = Some(s);\n                }}\n                last_span = Some(e);\n            }}\n        }}\n        states.truncate(states.len() - pop_n);\n        let (span_opt, s, e) = match (first_span, last_span) {{\n            (Some(s), Some(e)) => (Some((s, e)), s, e),\n            _ => (None, pos, pos),\n        }};\n        let (line, col) = line_index.line_col(&src, s);\n        let nid = arena.push_node(lhs_kind, &child_ids, s, e, line, col);\n        let Some(&top_st) = states.last() else {{\n            return Ok(Err(String::from(\"parse-error\")));\n        }};\n        let Some(next_st) = __kayo_lr_goto_{gname}(top_st, lhs_nt as usize) else {{\n            return Ok(Err(String::from(\"parse-error\")));\n        }};\n        states.push(next_st);\n        node_stack.push((nid, span_opt));\n    }}\n}}\n"
    );

    // Emit one precedence-aware unparser helper per nonterminal in `g.nonterms`.
    let nt_set: BTreeSet<&str> = g.nonterms.iter().map(|nt| nt.name.as_str()).collect();
    for (nt_idx, nt) in g.nonterms.iter().enumerate() {
        let fn_name = format!("__kayo_unparse_{gname}_{}", nt.name);
        let nt_rust_ty = grammar_ast_rust_type(&nt.ast_ty, ctx);
        let delims = crate::lang::cst::find_bracket_delims(g, nt);
        let _ = writeln!(
            out,
            "#[allow(dead_code, unused_variables, unreachable_patterns, unused_braces)]\nfn {fn_name}(val: &{nt_rust_ty}, parent_lvl: usize, parent_assoc: u8, is_right: bool, active_pt: &mut Vec<u32>, depth: usize, out: &mut Vec<String>) -> bool {{\n    if depth >= {MAX_UNPARSE_DEPTH} {{ return false; }}"
        );
        let mut emitted_any = false;
        // Direct constructor rules (backtrackable via `let __mark = out.len()` so multi-rule
        // variants and pass-through fallbacks match `cst.rs::unparse_nt` 1:1).
        for r in &nt.rules {
            let (en, vn, args) = match &r.rhs {
                GrammarRhs::UnitCtor { enum_name, variant } => {
                    (enum_name.as_str(), variant.as_str(), &[][..])
                }
                GrammarRhs::Ctor {
                    enum_name,
                    variant,
                    args,
                } => (enum_name.as_str(), variant.as_str(), args.as_slice()),
                GrammarRhs::BracketVar(_) => continue,
            };
            if en != nt.ast_ty {
                continue;
            }
            let en_rust = ctx.rust_named_type(en);
            let pat = if args.is_empty() {
                format!("{en_rust}::{vn}")
            } else {
                let binds: Vec<String> = args.iter().map(|a| format!("__a_{a}")).collect();
                format!("{en_rust}::{vn}({})", binds.join(", "))
            };
            let _ = writeln!(out, "    if let {pat} = val {{");
            let _ = writeln!(out, "        let __mark = out.len();");
            if ctx.coverage.is_some() {
                let _ = writeln!(out, "        let __cov_mark = __cov::unparse_mark();");
            }
            let _ = writeln!(out, "        let __ok = (|| -> bool {{");
            let mut trial_code = String::new();
            let wrap_cond = if r.level > 0 && delims.is_some() {
                format!(
                    "parent_lvl > 0 && ({} > parent_lvl || ({} == parent_lvl && ((parent_assoc == 0 && is_right) || (parent_assoc == 1 && !is_right) || parent_assoc == 2)))",
                    r.level, r.level
                )
            } else {
                "false".to_owned()
            };
            let _ = writeln!(trial_code, "        let __wrap = {wrap_cond};");
            if let Some((open, _)) = delims {
                let _ = writeln!(
                    trial_code,
                    "        if __wrap {{ out.push(String::from({open:?})); }}"
                );
            }
            let first_nt_pos = r.items.iter().position(|it| {
                matches!(it, GrammarItem::NonTerm(_))
                    || matches!(
                        it,
                        GrammarItem::TypedNonTerm {
                            nonterm,
                            repeat: GrammarRepeat::One,
                            ..
                        } if nonterm == &nt.name
                    )
            });
            let assoc_code: u8 = match r.assoc {
                Assoc::Left => 0,
                Assoc::Right => 1,
                Assoc::NonAssoc => 2,
            };
            let field_tys = ctx.enum_tuples.get(&(en.to_owned(), vn.to_owned()));
            for (idx, item) in r.items.iter().enumerate() {
                match item {
                    GrammarItem::Lit(lit) => {
                        let _ = writeln!(trial_code, "        out.push(String::from({lit:?}));");
                    }
                    GrammarItem::TokCap { tok_name, var } => {
                        let Some(arg_idx) = args.iter().position(|a| a == var) else {
                            trial_code.push_str("        return false;\n");
                            continue;
                        };
                        let tok_pos = g.tokens.iter().position(|t| t.name == *tok_name);
                        let field_ty = field_tys.and_then(|ft| ft.get(arg_idx));
                        let expr = emit_native_unparse_tok(
                            g,
                            gname,
                            tok_pos,
                            NativeTokTy::from_type_expr(field_ty),
                            &format!("__a_{var}"),
                        );
                        let _ = writeln!(trial_code, "        if !{expr} {{ return false; }}");
                    }
                    GrammarItem::NonTerm(var) => {
                        let Some(arg_idx) = args.iter().position(|a| a == var) else {
                            trial_code.push_str("        return false;\n");
                            continue;
                        };
                        let is_r = first_nt_pos.is_some_and(|fp| idx > fp);
                        let boxed = field_tys
                            .and_then(|ft| ft.get(arg_idx))
                            .is_some_and(|ty| ctx.is_boxed_field(en, ty));
                        let ref_expr = if boxed {
                            format!("&**__a_{var}")
                        } else {
                            format!("__a_{var}")
                        };
                        let _ = writeln!(
                            trial_code,
                            "        if !{fn_name}({ref_expr}, {}, {assoc_code}, {is_r}, &mut Vec::new(), depth + 1, out) {{ return false; }}",
                            r.level
                        );
                    }
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat,
                        ..
                    } => {
                        let Some(arg_idx) = args.iter().position(|a| a == var) else {
                            trial_code.push_str("        return false;\n");
                            continue;
                        };
                        let field_ty = field_tys.and_then(|ft| ft.get(arg_idx));
                        let boxed = field_ty.is_some_and(|ty| ctx.is_boxed_field(en, ty));
                        let tok_pos = g.tokens.iter().position(|t| t.name == *nonterm);
                        let elem_ty = match field_ty {
                            Some(TypeExpr::Option(inner) | TypeExpr::List(inner)) => {
                                Some(inner.as_ref())
                            }
                            other => other,
                        };
                        let same_nt_single =
                            *repeat == GrammarRepeat::One && nonterm == &nt.name;
                        let is_r = first_nt_pos.is_some_and(|fp| idx > fp);
                        let call_single = |elem_expr: &str| -> String {
                            if nt_set.contains(nonterm.as_str()) {
                                // Constructor child recursion MUST use a fresh `active_pt` (matching
                                // `cst.rs::unparse_nt`) so pass-through -> constructor -> outer NT
                                // (e.g. `Expr -> Atom -> "[" Expr "]"`) is never falsely rejected!
                                if same_nt_single {
                                    format!(
                                        "__kayo_unparse_{gname}_{nonterm}({elem_expr}, {}, {assoc_code}, {is_r}, &mut Vec::new(), depth + 1, out)",
                                        r.level
                                    )
                                } else {
                                    format!(
                                        "__kayo_unparse_{gname}_{nonterm}({elem_expr}, 0, 0, false, &mut Vec::new(), depth + 1, out)"
                                    )
                                }
                            } else {
                                emit_native_unparse_tok(
                                    g,
                                    gname,
                                    tok_pos,
                                    NativeTokTy::from_type_expr(elem_ty),
                                    elem_expr,
                                )
                            }
                        };
                        match repeat {
                            GrammarRepeat::One => {
                                let re = if boxed {
                                    format!("&**__a_{var}")
                                } else {
                                    format!("__a_{var}")
                                };
                                let _ = writeln!(
                                    trial_code,
                                    "        if !{} {{ return false; }}",
                                    call_single(&re)
                                );
                            }
                            GrammarRepeat::Opt => {
                                let opt_expr = if boxed {
                                    format!("(&**__a_{var}).as_ref()")
                                } else {
                                    format!("__a_{var}.as_ref()")
                                };
                                let _ = writeln!(
                                    trial_code,
                                    "        if let Some(__opt_v) = {opt_expr} {{ if !{} {{ return false; }} }}",
                                    call_single("__opt_v")
                                );
                            }
                            GrammarRepeat::Many0 => {
                                let _ = writeln!(
                                    trial_code,
                                    "        for __el in __a_{var}.iter() {{ if !{} {{ return false; }} }}",
                                    call_single("__el")
                                );
                            }
                            GrammarRepeat::Many1 => {
                                let _ = writeln!(
                                    trial_code,
                                    "        if __a_{var}.is_empty() {{ return false; }} for __el in __a_{var}.iter() {{ if !{} {{ return false; }} }}",
                                    call_single("__el")
                                );
                            }
                            GrammarRepeat::Sep0(sep) | GrammarRepeat::Sep0Trailing(sep) => {
                                let _ = writeln!(
                                    trial_code,
                                    "        for (__i, __el) in __a_{var}.iter().enumerate() {{ if __i > 0 {{ out.push(String::from({sep:?})); }} if !{} {{ return false; }} }}",
                                    call_single("__el")
                                );
                            }
                            GrammarRepeat::Sep1(sep) | GrammarRepeat::Sep1Trailing(sep) => {
                                let _ = writeln!(
                                    trial_code,
                                    "        if __a_{var}.is_empty() {{ return false; }} for (__i, __el) in __a_{var}.iter().enumerate() {{ if __i > 0 {{ out.push(String::from({sep:?})); }} if !{} {{ return false; }} }}",
                                    call_single("__el")
                                );
                            }
                        }
                    }
                    GrammarItem::TokVariant { .. } | GrammarItem::ByteRead { .. } => {
                        trial_code.push_str("        return false;\n");
                    }
                }
            }
            if let Some((_, close)) = delims {
                let _ = writeln!(
                    trial_code,
                    "        if __wrap {{ out.push(String::from({close:?})); }}"
                );
            }
            out.push_str(&trial_code);
            out.push_str("        true\n        })();\n        if __ok {\n");
            if let Some(slots) = &ctx.coverage {
                let id = slots.id(&format!("grammar_unparse::{gname}::{en}::{vn}"));
                let _ = writeln!(out, "            __cov::unparsed({id});");
            }
            out.push_str("            return true;\n        }\n        out.truncate(__mark);\n");
            if ctx.coverage.is_some() {
                out.push_str("        __cov::unparse_truncate(__cov_mark);\n");
            }
            out.push_str("    }\n");
            emitted_any = true;
        }
        // Pass-through wrapper rules (both nonterminal wrappers `x:SubNt <-> x;` /
        // `"::" "{" ids:IdentList "}" <-> ids;` AND token pass-throughs `Num(n) <-> n;` /
        // `":" Ident(s) <-> s;`, skipping self-recursive grouping brackets like `"(" e ")" <-> e;`).
        for r in &nt.rules {
            enum PtTarget<'a> {
                Nt(&'a str),
                Tok(usize),
            }
            let GrammarRhs::BracketVar(bvar) = &r.rhs else {
                continue;
            };
            let mut single_target: Option<(usize, PtTarget<'_>)> = None;
            let mut valid_pt = true;
            for (pos, it) in r.items.iter().enumerate() {
                match it {
                    GrammarItem::Lit(_) => {}
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat: GrammarRepeat::One,
                        ..
                    } if var == bvar
                        && nonterm != &nt.name
                        && nt_set.contains(nonterm.as_str())
                        && g.nonterms
                            .iter()
                            .find(|n| n.name == *nonterm)
                            .is_some_and(|sub| sub.ast_ty == nt.ast_ty)
                        && single_target.is_none() =>
                    {
                        single_target = Some((pos, PtTarget::Nt(nonterm.as_str())));
                    }
                    GrammarItem::TokCap { tok_name, var } if var == bvar && single_target.is_none() => {
                        if let Some(ti) = g.tokens.iter().position(|t| t.name == *tok_name) {
                            single_target = Some((pos, PtTarget::Tok(ti)));
                        } else {
                            valid_pt = false;
                            break;
                        }
                    }
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat: GrammarRepeat::One,
                        ..
                    } if var == bvar
                        && !nt_set.contains(nonterm.as_str())
                        && single_target.is_none() =>
                    {
                        if let Some(ti) = g.tokens.iter().position(|t| t.name == *nonterm) {
                            single_target = Some((pos, PtTarget::Tok(ti)));
                        } else {
                            valid_pt = false;
                            break;
                        }
                    }
                    _ => {
                        valid_pt = false;
                        break;
                    }
                }
            }
            if valid_pt {
                let nt_id_u32 = u32::try_from(nt_idx).unwrap_or(0);
                if let Some((target_pos, target)) = single_target {
                    let _ = write!(
                        out,
                        "    if !active_pt.contains(&{nt_id_u32}) {{ active_pt.push({nt_id_u32}); let __mark = out.len(); "
                    );
                    if ctx.coverage.is_some() {
                        out.push_str("let __cov_mark = __cov::unparse_mark(); ");
                    }
                    for it in &r.items[..target_pos] {
                        if let GrammarItem::Lit(lit) = it {
                            let _ = write!(out, "out.push(String::from({lit:?})); ");
                        }
                    }
                    let ok_expr = match target {
                        PtTarget::Nt(nonterm) => format!(
                            "__kayo_unparse_{gname}_{nonterm}(val, 0, 0, false, active_pt, depth + 1, out)"
                        ),
                        PtTarget::Tok(ti) => emit_native_unparse_tok(
                            g,
                            gname,
                            Some(ti),
                            NativeTokTy::from_ast_ty(&nt.ast_ty),
                            "val",
                        ),
                    };
                    let _ = write!(out, "let __pt_ok = {ok_expr}; if __pt_ok {{ ");
                    for it in &r.items[target_pos + 1..] {
                        if let GrammarItem::Lit(lit) = it {
                            let _ = write!(out, "out.push(String::from({lit:?})); ");
                        }
                    }
                    out.push_str("active_pt.pop(); return true; } out.truncate(__mark); ");
                    if ctx.coverage.is_some() {
                        out.push_str("__cov::unparse_truncate(__cov_mark); ");
                    }
                    out.push_str("active_pt.pop(); }\n");
                } else {
                    let _ = write!(out, "    if !active_pt.contains(&{nt_id_u32}) {{ ");
                    for it in &r.items {
                        if let GrammarItem::Lit(lit) = it {
                            let _ = write!(out, "out.push(String::from({lit:?})); ");
                        }
                    }
                    out.push_str("return true; }\n");
                }
                emitted_any = true;
            }
        }
        if !emitted_any {
            out.push_str("    let _ = (val, parent_lvl, parent_assoc, is_right, active_pt, depth, out);\n");
        }
        out.push_str("    false\n}\n\n");
    }

    let start_nt = g
        .nonterms
        .first()
        .map_or(gname.as_str(), |n| n.name.as_str());
    let unparse = format!(
        "{{ let mut __active_pt: Vec<u32> = Vec::new(); __kayo_unparse_{gname}_{start_nt}(&ast, 0, 0, false, &mut __active_pt, 0, &mut toks) }}"
    );
    let unparse = if ctx.coverage.is_some() {
        format!("__cov::unparse(|| {unparse})")
    } else {
        unparse
    };
    let join_sep = crate::lang::cst::grammar_unparse_sep(g);
    let _ = writeln!(
        out,
        "#[allow(dead_code)]\nfn __kayo_fn_{gname}_unparse(ast: {ast_rust}) -> Result<String, &'static str> {{\n    let mut toks: Vec<String> = Vec::new();\n    if !{unparse} {{ return Err(\"unparse-failed\"); }}\n    let mut __joined = String::new();\n    let mut __emitted = false;\n    for __t in &toks {{\n        if __t.is_empty() {{ continue; }}\n        if __emitted && !{join_sep:?}.is_empty() {{ __joined.push_str({join_sep:?}); }}\n        __joined.push_str(__t);\n        __emitted = true;\n    }}\n    Ok(__joined)\n}}\n"
    );
}

#[derive(Clone, Copy)]
enum NativeTokTy {
    U256,
    Bool,
    Str,
    Int,
    I64,
    Other,
}

impl NativeTokTy {
    const fn from_type_expr(ty: Option<&TypeExpr>) -> Self {
        match ty {
            Some(TypeExpr::U256) => Self::U256,
            Some(TypeExpr::Bool) => Self::Bool,
            Some(TypeExpr::Str) => Self::Str,
            Some(TypeExpr::Int) => Self::Int,
            Some(TypeExpr::I64) => Self::I64,
            _ => Self::Other,
        }
    }

    fn from_ast_ty(ast_ty: &str) -> Self {
        match ast_ty {
            "U256" => Self::U256,
            "Bool" => Self::Bool,
            "Str" => Self::Str,
            "Int" => Self::Int,
            "I64" => Self::I64,
            _ => Self::Other,
        }
    }
}

/// Emits a `bool`-valued block expression formatting `val_expr` into a token string, validating
/// the formatted text against `__kayo_tok_dfa_{gname}_{ti}` (for ALL token types including
/// integers/hex/U256), and pushing it to `out`.
fn emit_native_hex_unparse(
    gname: &str,
    ti: usize,
    raw_expr: &str,
    neg_expr: &str,
    dec_expr: &str,
    fmt: &crate::lang::cst::HexTokenFormat,
) -> String {
    let max_pad = fmt.max_pad;
    let pos_cands: Vec<String> = fmt
        .pos_candidates
        .iter()
        .map(|c| format!("({:?}, {})", c.prefix, c.uppercase))
        .collect();
    let neg_cands: Vec<String> = fmt
        .neg_candidates
        .iter()
        .map(|c| format!("({:?}, {})", c.prefix, c.uppercase))
        .collect();
    let dec_fallback_code = if fmt.decimal_fallback {
        format!(
            "if !__ok {{ let __dec: String = {dec_expr}; if __kayo_tok_dfa_{gname}_{ti}(&__dec) {{ out.push(__dec); __ok = true; }} }}"
        )
    } else {
        String::new()
    };
    format!(
        "{{ let __neg: bool = {neg_expr}; \
         let __cands: &[(&str, bool)] = if __neg {{ &[{}] }} else {{ &[{}] }}; \
         let __raw: String = {raw_expr}; \
         let __sign = if __neg {{ \"-\" }} else {{ \"\" }}; \
         let mut __ok = false; \
         'cand: for &(__prefix, __upper) in __cands {{ \
             let __body = if __upper {{ __raw.to_ascii_uppercase() }} else {{ __raw.clone() }}; \
             for __pad in 0..={max_pad}usize {{ \
                 let mut __cand = String::with_capacity(__sign.len() + __prefix.len() + __pad + __body.len()); \
                 __cand.push_str(__sign); \
                 __cand.push_str(__prefix); \
                 for _ in 0..__pad {{ __cand.push('0'); }} \
                 __cand.push_str(&__body); \
                 if __kayo_tok_dfa_{gname}_{ti}(&__cand) {{ out.push(__cand); __ok = true; break 'cand; }} \
             }} \
         }} \
         {dec_fallback_code} \
         __ok }}",
        neg_cands.join(", "),
        pos_cands.join(", "),
    )
}

fn emit_native_unparse_tok(
    g: &CoreGrammar,
    gname: &str,
    tok_pos: Option<usize>,
    ty: NativeTokTy,
    val_expr: &str,
) -> String {
    let hex_fmt = tok_pos
        .and_then(|ti| g.tokens.get(ti))
        .and_then(|t| crate::lang::cst::detect_hex_token_format(g, t));
    let validate_and_push = |s_expr: &str, already_owned: bool| -> String {
        let push_expr = if already_owned {
            "out.push(__s);"
        } else {
            "out.push(String::from(__s));"
        };
        if let Some(ti) = tok_pos {
            format!(
                "{{ let __s = {s_expr}; if !__kayo_tok_dfa_{gname}_{ti}(&__s) {{ false }} else {{ {push_expr} true }} }}"
            )
        } else {
            format!("{{ let __s = {s_expr}; {push_expr} true }}")
        }
    };
    let emit_hex_from_raw = |raw_expr: &str,
                             neg_expr: &str,
                             dec_expr: &str,
                             fmt: &crate::lang::cst::HexTokenFormat|
     -> String {
        let ti = tok_pos.expect("hex_fmt is derived from tok_pos");
        emit_native_hex_unparse(gname, ti, raw_expr, neg_expr, dec_expr, fmt)
    };
    match (ty, hex_fmt.as_ref()) {
        (NativeTokTy::Bool, _) => validate_and_push(
            &format!("if *({val_expr}) {{ \"true\" }} else {{ \"false\" }}"),
            false,
        ),
        (NativeTokTy::Str, _) => {
            if let Some(ti) = tok_pos {
                format!(
                    "{{ if !__kayo_tok_dfa_{gname}_{ti}({val_expr}) {{ false }} else {{ out.push(({val_expr}).clone()); true }} }}"
                )
            } else {
                format!("{{ out.push(({val_expr}).clone()); true }}")
            }
        }
        (NativeTokTy::U256, Some(fmt)) => emit_hex_from_raw(
            &format!(
                "{{ let __h = ({val_expr}).to_hex_string(); let __t = __h.trim_start_matches('0'); String::from(if __t.is_empty() {{ \"0\" }} else {{ __t }}) }}"
            ),
            "false",
            &format!("({val_expr}).to_dec_string()"),
            fmt,
        ),
        (NativeTokTy::U256, None) => {
            validate_and_push(&format!("({val_expr}).to_dec_string()"), true)
        }
        (NativeTokTy::Int, Some(fmt)) => emit_hex_from_raw(
            &format!(
                "{{ if ({val_expr}).negative() {{ alloc::format!(\"{{:x}}\", -({val_expr}).clone()) }} else {{ alloc::format!(\"{{:x}}\", {val_expr}) }} }}"
            ),
            &format!("({val_expr}).negative()"),
            &format!("alloc::format!(\"{{}}\", {val_expr})"),
            fmt,
        ),
        (NativeTokTy::I64, Some(fmt)) => emit_hex_from_raw(
            &format!("alloc::format!(\"{{:x}}\", (*({val_expr})).unsigned_abs())"),
            &format!("*({val_expr}) < 0"),
            &format!("alloc::format!(\"{{}}\", {val_expr})"),
            fmt,
        ),
        (NativeTokTy::Other, Some(fmt)) => emit_hex_from_raw(
            &format!("alloc::format!(\"{{:x}}\", {val_expr})"),
            "false",
            &format!("alloc::format!(\"{{}}\", {val_expr})"),
            fmt,
        ),
        (NativeTokTy::Int | NativeTokTy::I64 | NativeTokTy::Other, None) => {
            validate_and_push(&format!("alloc::format!(\"{{}}\", {val_expr})"), true)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Csr, DEAD_DFA_STATE, PackedDfas, lr_action_code, packed_rt, table_index};
    use crate::lang::compare::{CanonicalOutcome, CompareLeg, evaluate_core_leg_batch_with_hooks};
    use crate::lang::grammar_lr::{
        LrAction, TokenDfa, TokenDfaState, cached_lalr1_table, compile_token_dfa,
    };
    use std::collections::BTreeMap;

    const EXPR_SPEC: &str = r#"
enum Expr { Num(Int), Add(Expr, Expr), Mul(Expr, Expr) }
tokens Lex {
    #[skip] LineComment = "//[^\n]*",
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "*" b:Expr <-> Expr::Mul(a, b);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        "(" e:Expr ")" <-> e;
        precedence {
            left Expr::Mul;
            left Expr::Add;
        }
    }
}
fn parse(s: Str) -> Option<Expr> { ExprG_parse_str(s) }
fn lex(s: Str) -> List<Str> { ExprG_lex(s) }
fn hl(s: Str) -> List<(Str, Str)> { ExprG_highlight(ExprG_lex(s)) }
fn rt(s: Str) -> Str {
    match ExprG_parse_str(s) {
        Option::Some(e) => ExprG_unparse(e),
        Option::None => "",
    }
}
test a { parse("1 + 2 * (3 + 4)") }
test b { parse("1 +") }
test c { lex("12+ 3 // c") }
test d { hl(" (1 * 2) ") }
test e { rt("(1+2)*3 // trailing") }
test f { parse("") }
"#;

    fn widest_key<T>(table: &[BTreeMap<usize, T>]) -> usize {
        table
            .iter()
            .filter_map(|cells| cells.keys().next_back())
            .max()
            .copied()
            .unwrap_or(0)
    }

    /// First-matching-arm semantics of the former per-token `match (st, b)` scanner.
    fn reference_prefix(dfa: &TokenDfa, s: &str) -> usize {
        let state_at = |state: u32| usize::try_from(state).ok().and_then(|ix| dfa.states.get(ix));
        let mut state = dfa.start;
        let mut end = 0;
        for (i, byte) in s.bytes().enumerate() {
            let Some(&(_, _, next)) = state_at(state).and_then(|st| {
                st.transitions
                    .iter()
                    .find(|&&(lo, hi, _)| (lo..=hi).contains(&byte))
            }) else {
                break;
            };
            state = next;
            if state_at(state).is_some_and(|st| st.accept) {
                end = i + 1;
            }
        }
        end
    }

    #[test]
    fn packed_dfas_match_first_arm_byte_dispatch() {
        let state = |accept: bool, transitions: Vec<(u8, u8, u32)>| TokenDfaState {
            accept,
            transitions,
        };
        let mut automata: Vec<TokenDfa> = [
            "[0-9]+",
            "[a-zA-Z_][a-zA-Z0-9_]*",
            "0[xX][0-9a-fA-F_]+",
            "//[^\n]*",
            "\"([^\"\\\\]|\\\\.)*\"",
            "λ+",
            "[ \t\r\n]+",
        ]
        .iter()
        .map(|pattern| compile_token_dfa(pattern).expect("token regex"))
        .collect();
        automata.push(TokenDfa {
            start: 0,
            states: vec![
                state(false, vec![(b'a', b'z', 1), (b'm', b'p', 2), (b'0', b'9', 7)]),
                state(true, vec![(b'z', b'a', 2), (b'a', b'z', 1), (b'q', b'q', 2)]),
                state(true, Vec::new()),
            ],
        });
        automata.push(TokenDfa {
            start: 5,
            states: vec![state(true, vec![(0, u8::MAX, 0)])],
        });
        automata.push(TokenDfa {
            start: 0,
            states: Vec::new(),
        });
        let mut packed = PackedDfas {
            rows: vec![0],
            trans: Vec::new(),
            accept: Vec::new(),
            starts: Vec::new(),
        };
        let entry_states: Vec<u32> = automata.iter().map(|dfa| packed.push(dfa)).collect();
        assert_eq!(entry_states[automata.len() - 2], DEAD_DFA_STATE);
        assert_eq!(entry_states[automata.len() - 1], DEAD_DFA_STATE);
        for bounds in packed.rows.windows(2) {
            let from = usize::try_from(bounds[0]).expect("row start");
            let to = usize::try_from(bounds[1]).expect("row end");
            for pair in packed.trans[from..to].windows(2) {
                assert!(pair[0].0 <= pair[0].1 && pair[0].1 < pair[1].0, "{pair:?}");
            }
        }
        let samples = [
            "",
            "0",
            "123abc",
            "abc_1 x",
            "0x1F_z",
            "// c\nx",
            "\"a\\\"b\" rest",
            "λλx",
            "  \t\nx",
            "mnoz9",
            "a9",
            "zq",
            "\u{0}\u{7f}é",
        ];
        for (dfa, &start) in automata.iter().zip(&entry_states) {
            for sample in samples {
                for cut in (0..=sample.len()).filter(|&cut| sample.is_char_boundary(cut)) {
                    let s = &sample[..cut];
                    assert_eq!(
                        packed_rt::dfa_prefix(&packed.rows, &packed.trans, &packed.accept, start, s),
                        reference_prefix(dfa, s),
                        "{s:?} from {dfa:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn packed_lr_tables_match_lalr_action_and_goto_maps() {
        let core = crate::lang::elaborate_spec(EXPR_SPEC).expect("ExprG spec");
        let table = cached_lalr1_table(&core.grammars[0]);
        let actions = Csr::pack(&table.actions, |&act| lr_action_code(act));
        let gotos = Csr::pack(&table.gotos, |&target| table_index(target));
        let max_tid = widest_key(&table.actions);
        let max_nt = widest_key(&table.gotos);
        assert!(max_tid > 0 && max_nt > 0);
        for state in 0..table.actions.len().max(table.gotos.len()) + 2 {
            for tid in 0..max_tid + 3 {
                let expected = table
                    .actions
                    .get(state)
                    .and_then(|row| row.get(&tid))
                    .map_or(0, |&act| lr_action_code(act));
                let packed = packed_rt::csr_find(&actions.rows, &actions.keys, state, tid)
                    .and_then(|i| actions.vals.get(i).copied())
                    .unwrap_or(0);
                assert_eq!(packed, expected, "action({state}, {tid})");
            }
            for nt in 0..max_nt + 3 {
                let expected = table
                    .gotos
                    .get(state)
                    .and_then(|row| row.get(&nt))
                    .map(|&next| table_index(next));
                let packed = packed_rt::csr_find(&gotos.rows, &gotos.keys, state, nt)
                    .and_then(|i| gotos.vals.get(i).copied());
                assert_eq!(packed, expected, "goto({state}, {nt})");
            }
        }
        assert_eq!(packed_rt::csr_find(&actions.rows, &actions.keys, 0, usize::MAX), None);
        assert_eq!(packed_rt::csr_find(&actions.rows, &actions.keys, usize::MAX, 0), None);
        assert_eq!(lr_action_code(LrAction::Shift(3)), 4);
        assert_eq!(lr_action_code(LrAction::Reduce(2)), -3);
        assert_eq!(lr_action_code(LrAction::Accept), i32::MAX);
        assert_eq!(lr_action_code(LrAction::NonAssocError), i32::MIN);
    }

    #[test]
    fn packed_tables_drive_native_lex_parse_highlight_and_unparse_like_core_eval() {
        let core = crate::lang::elaborate_spec(EXPR_SPEC).expect("ExprG spec");
        let lib = crate::lang::backend::native::emit_runner_lib(&core);
        assert!(lib.contains("mod __kayo_tables_ExprG"));
        assert!(!lib.contains("match (state, tid)"));
        assert!(!lib.contains("match (st, b)"));
        let tests: Vec<_> = core.tests.iter().collect();
        let hooks = BTreeMap::new();
        let expected =
            evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks);
        assert!(
            expected
                .iter()
                .all(|outcome| matches!(outcome, CanonicalOutcome::Finished { .. })),
            "{expected:?}"
        );
        assert_eq!(
            evaluate_core_leg_batch_with_hooks(CompareLeg::Native, &core, &tests, &hooks),
            expected
        );
    }

    fn assert_legs_agree(src: &str) -> Vec<CanonicalOutcome> {
        let core = crate::lang::elaborate_spec(src).expect("grammar spec");
        let tests: Vec<_> = core.tests.iter().collect();
        let hooks = BTreeMap::new();
        let expected =
            evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks);
        assert_eq!(
            evaluate_core_leg_batch_with_hooks(CompareLeg::Native, &core, &tests, &hooks),
            expected
        );
        expected
    }

    #[test]
    fn unparse_refuses_values_at_the_core_eval_depth_bound() {
        let outcomes = assert_legs_agree(
            r#"
enum T { Leaf, Wrap(T) }
enum L { Nil, Node(List<L>) }
tokens Lex { Ws: Str = "[ ]+", }
grammar TG: Lex <-> T { T { "x" <-> T::Leaf; "!" t:T <-> T::Wrap(t); } }
grammar LG: Lex <-> L { L { "n" <-> L::Nil; "[" xs:L* "]" <-> L::Node(xs); } }
#[decreases(n)] fn wrap(n: Int, t: T) -> T requires n >= 0 { if n == 0 { t } else { wrap(n - 1, T::Wrap(t)) } }
#[decreases(n)] fn node(n: Int, t: L) -> L requires n >= 0 { if n == 0 { t } else { node(n - 1, L::Node([t])) } }
test t_ok { Str::len(TG_unparse(wrap(255, T::Leaf))) }
test t_deep { Str::len(TG_unparse(wrap(256, T::Leaf))) }
test l_ok { Str::len(LG_unparse(node(255, L::Nil))) }
test l_deep { Str::len(LG_unparse(node(256, L::Nil))) }
"#,
        );
        for (outcome, finishes) in outcomes.iter().zip([true, false, true, false]) {
            assert_eq!(
                matches!(outcome, CanonicalOutcome::Finished { .. }),
                finishes,
                "{outcomes:?}"
            );
        }
    }

    #[test]
    fn empty_literals_are_never_scanned() {
        let core = crate::lang::elaborate_spec(
            r#"
enum E { A, B }
tokens Lex { Ws: Str = "[ ]+", }
grammar G: Lex <-> E { E { "" "a" <-> E::A; "b" <-> E::B; } }
fn parse(s: Str) -> Option<E> { G_parse_str(s) }
"#,
        )
        .expect("empty literal");
        let lib = crate::lang::backend::native::emit_runner_lib(&core);
        assert!(lib.contains("(\"a\", true, "), "{lib}");
        assert!(!lib.contains("(\"\", false, "), "{lib}");
    }

    #[test]
    fn bracket_rule_without_a_bound_slot_rejects_the_reduction() {
        let core = crate::lang::elaborate_spec(
            &EXPR_SPEC.replace(r#""(" e:Expr ")" <-> e;"#, r#""(" e:Expr ")" <-> missing;"#),
        )
        .expect("unbound grouping rule");
        let lib = crate::lang::backend::native::emit_runner_lib(&core);
        assert!(!lib.contains(", 3, __ch[0].clone())"), "{lib}");
        let tests: Vec<_> = core
            .tests
            .iter()
            .filter(|test| test.name == "a" || test.name == "b")
            .collect();
        let hooks = BTreeMap::new();
        let native = evaluate_core_leg_batch_with_hooks(CompareLeg::Native, &core, &tests, &hooks);
        assert_eq!(
            native,
            evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks)
        );
        assert!(
            native.iter().all(
                |outcome| matches!(outcome, CanonicalOutcome::Finished { value } if value == "none")
            ),
            "{native:?}"
        );
    }

    #[test]
    fn token_list_split_uses_the_full_classifier_on_every_leg() {
        let core = crate::lang::elaborate_spec(
            r#"
tokens SplitLex { Num: Int = "[0-9]+", }
enum SplitExpr { Lit(Int), Imp(SplitExpr, SplitExpr), Eq(SplitExpr, SplitExpr) }
grammar SplitLang: SplitLex <-> SplitExpr {
    a "==>" b <-> SplitExpr::Imp(a, b);
    a "==" b <-> SplitExpr::Eq(a, b);
    Num(n) <-> SplitExpr::Lit(n);
    precedence { left SplitExpr::Eq; left SplitExpr::Imp; }
}
tokens PairLex { N: U8 = "[0-9]+", }
enum Pair { Two(U8, U8) }
grammar PairLang: PairLex <-> Pair { N(a) N(b) <-> Pair::Two(a, b); }
tokens GreekLex { L: Str = "λ+", }
enum Greek { G(Str) }
grammar GreekLang: GreekLex <-> Greek { L(s) "!" <-> Greek::G(s); }
fn imp12() -> Option<SplitExpr> { Option::Some(SplitExpr::Imp(SplitExpr::Lit(1), SplitExpr::Lit(2))) }
test literal_prefix { SplitLang_parse(["1", "==>2"]) == imp12() }
test class_prefix { SplitLang_parse(["1==>2"]) == imp12() }
test repeated {
    SplitLang_parse(["1==2==>3"]) == Option::Some(SplitExpr::Imp(
        SplitExpr::Eq(SplitExpr::Lit(1), SplitExpr::Lit(2)), SplitExpr::Lit(3)))
}
test whole_first { SplitLang_parse(["12"]) == Option::Some(SplitExpr::Lit(12)) }
test bad_rest { SplitLang_parse(["12x"]) == Option::None }
test bad_prefix { SplitLang_parse(["x1"]) == Option::None }
test empty { SplitLang_parse([""]) == Option::None }
test decode_failure { PairLang_parse(["300"]) == Option::Some(Pair::Two(30, 0)) }
test multibyte { GreekLang_parse(["λλ!"]) == Option::Some(Greek::G("λλ")) }
test multibyte_bad_rest { GreekLang_parse(["λé"]) == Option::None }
"#,
        )
        .expect("split spec");
        let tests: Vec<_> = core.tests.iter().collect();
        let hooks = BTreeMap::new();
        for leg in [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic] {
            let outcomes = evaluate_core_leg_batch_with_hooks(leg, &core, &tests, &hooks);
            assert_eq!(outcomes.len(), tests.len());
            let wrong: Vec<_> = tests
                .iter()
                .zip(&outcomes)
                .filter(|(_, outcome)| {
                    !matches!(outcome, CanonicalOutcome::Finished { value } if value == "bool(true)")
                })
                .map(|(test, outcome)| (&test.name, outcome))
                .collect();
            assert!(wrong.is_empty(), "{leg:?}: {wrong:#?}");
        }
    }

    #[test]
    fn cst_span_includes_trailing_optional_epsilon() {
        let outcomes = assert_legs_agree(
            r#"
enum E { A(Option<Int>) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar G: Lex <-> E {
    E { "a" n:Num? <-> E::A(n); }
}
test trail_ws { G_parse_cst("a ") }
test both_ws { G_parse_cst(" a ") }
test bare { G_parse_cst("a") }
test with_num { G_parse_cst("a 5 ") }
"#,
        );
        assert!(
            matches!(&outcomes[0], CanonicalOutcome::Finished { value } if value.contains("end: int(2)")),
            "{outcomes:?}"
        );
    }

    #[test]
    fn unparser_skips_rules_with_dropped_captures() {
        let outcomes = assert_legs_agree(
            r#"
enum T { Leaf, One(Int) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar G1: Lex <-> T {
    T {
        Num(n) <-> T::Leaf;
        a:Num b:Num <-> T::One(a);
    }
}
grammar G2: Lex <-> T {
    T {
        Num(n) <-> T::Leaf;
        "leaf" <-> T::Leaf;
    }
}
test parse_drop { G1_parse_str("123") }
test unparse_drop_leaf { G1_unparse(T::Leaf) }
test unparse_drop_one { G1_unparse(T::One(7)) }
test unparse_fallback { G2_unparse(T::Leaf) }
"#,
        );
        assert!(
            matches!(&outcomes[0], CanonicalOutcome::Finished { value } if value == "some(ctor(T::Leaf))"),
            "{outcomes:?}"
        );
        assert!(
            matches!(&outcomes[3], CanonicalOutcome::Finished { value } if value == "str(\"leaf\")"),
            "{outcomes:?}"
        );
    }

    #[test]
    fn unparser_handles_literal_only_bracket_rules() {
        let outcomes = assert_legs_agree(
            r#"
enum E { A, B }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
}
grammar G: Lex <-> E {
    E {
        "a" <-> E::A;
        "z" <-> missing;
    }
}
test parse_a { G_parse_str("a") }
test parse_z { G_parse_str("z") }
test unparse_a { G_unparse(E::A) }
test unparse_b { G_unparse(E::B) }
"#,
        );
        assert!(
            matches!(&outcomes[2], CanonicalOutcome::Finished { value } if value == "str(\"a\")"),
            "{outcomes:?}"
        );
        assert!(
            matches!(&outcomes[3], CanonicalOutcome::Finished { value } if value == "str(\"z\")"),
            "{outcomes:?}"
        );
    }
}
