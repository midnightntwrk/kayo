#![forbid(unsafe_code)]
//! Total LALR(1) parser, table-driven token DFA matcher, and syntax highlighter emission for
//! `LeanLayer` (`A4`).

use super::lean_type;
use crate::lang::backend::lean::expr::lean_str_lit;
use crate::lang::core_ir::{CoreGrammar, CoreProgram};
use crate::lang::core_ir::{GrammarRhs, IntWidth, TypeExpr};
use crate::lang::grammar_lr::{
    CfgAction, CfgGrammar, CfgProd, CfgSym, CfgTerm, EbnfNtKind, LrAction, LrTable, TokenDecoder,
    cached_lalr1_table,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub(super) fn try_emit_lean_grammar(
    out: &mut String,
    core: &CoreProgram,
    g: &CoreGrammar,
) -> Result<(), String> {
    let mut grammar = String::new();
    emit_lr(&mut grammar, core, g)?;
    emit_lean_highlight_fn(&mut grammar, g);
    out.push_str(&grammar);
    Ok(())
}

fn emit_lean_tok_matcher_in_lr(out: &mut String, g: &CoreGrammar) -> Result<(), String> {
    for (idx, spec) in g.tokens.iter().enumerate() {
        let dfa = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| crate::lang::grammar_lr::compile_token_dfa(&spec.pattern).ok());
        if let Some(dfa) = dfa {
            let mut state_off = String::with_capacity((dfa.states.len() + 1) * 4);
            let mut trans = String::new();
            let mut accept = String::with_capacity(dfa.states.len());
            let mut count = 0usize;
            push_b64_u24(&mut state_off, 0)?;
            for st in &dfa.states {
                accept.push(if st.accept { '1' } else { '0' });
                for &(lo, hi, next) in &st.transitions {
                    let range = usize::from(lo) + 256 * usize::from(hi);
                    let next = usize::try_from(next).map_err(|_| {
                        format!(
                            "grammar `{}` token `{}` DFA state index {next} does not fit usize",
                            g.name, spec.name
                        )
                    })?;
                    push_b64_u16(&mut trans, range)?;
                    push_b64_u16(&mut trans, next)?;
                    count += 1;
                }
                push_b64_u24(&mut state_off, count)?;
            }
            let _ = writeln!(
                out,
                "def tokMatcher_{idx} : TokenMatcher :=\n  dfaMatcher {} \"{state_off}\".toUTF8 \"{trans}\".toUTF8 \"{accept}\".toUTF8",
                dfa.start
            );
        } else {
            let pat_lit = lean_str_lit(&spec.pattern);
            let _ = writeln!(
                out,
                "def tokMatcher_{idx} : TokenMatcher := literalMatcher {pat_lit}.toUTF8"
            );
        }
        let _ = writeln!(
            out,
            "def tokDfa_{idx} (tok : String) : Bool := tokMatcher_{idx}.matchesSpec tok\ndef tokPrefix_{idx} (bs : ByteArray) (pos : Nat) : Option Nat := tokMatcher_{idx}.prefix bs pos"
        );
    }
    Ok(())
}

fn emit_lean_highlight_fn(out: &mut String, g: &CoreGrammar) {
    let gn = &g.name;
    let classes = crate::lang::cst::GrammarLiteralClasses::from_grammar(g);
    let kw_lits = &classes.keywords;
    let op_lits = &classes.operators;
    let punct_lits = &classes.punctuation;
    let _ = writeln!(
        out,
        "def __kayo_fn_{gn}_highlight (toks : List String) : List (String × String) :="
    );
    out.push_str("  toks.map (fun t =>\n");
    out.push_str("    let cls : String :=\n");
    if kw_lits.is_empty() {
        out.push_str("      if false then \"keyword\"\n");
    } else {
        let ks: Vec<String> = kw_lits.iter().map(|s| lean_str_lit(s)).collect();
        let _ = writeln!(
            out,
            "      if ([{}] : List String).contains t then \"keyword\"",
            ks.join(", ")
        );
    }
    if !op_lits.is_empty() {
        let os: Vec<String> = op_lits.iter().map(|s| lean_str_lit(s)).collect();
        let _ = writeln!(
            out,
            "      else if ([{}] : List String).contains t then \"operator\"",
            os.join(", ")
        );
    }
    if !punct_lits.is_empty() {
        let ps: Vec<String> = punct_lits.iter().map(|s| lean_str_lit(s)).collect();
        let _ = writeln!(
            out,
            "      else if ([{}] : List String).contains t then \"punctuation\"",
            ps.join(", ")
        );
    }
    for (idx, spec) in g.tokens.iter().enumerate() {
        if spec.is_skip {
            continue;
        }
        let scope = if spec.scope.is_empty() {
            "token"
        } else {
            spec.scope.as_str()
        };
        let _ = writeln!(
            out,
            "      else if {gn}LR.tokDfa_{idx} t then {}",
            lean_str_lit(scope)
        );
    }
    out.push_str("      else \"unknown\"\n");
    out.push_str("    (t, cls))\n\n");
}

fn ast_type_expr(ty: &str) -> TypeExpr {
    match ty {
        "Unit" => TypeExpr::Unit,
        "Bool" => TypeExpr::Bool,
        "Str" => TypeExpr::Str,
        "Bytes" => TypeExpr::Bytes,
        "Int" => TypeExpr::Int,
        "U8" => TypeExpr::U8,
        "U16" => TypeExpr::U16,
        "U32" => TypeExpr::U32,
        "U64" => TypeExpr::U64,
        "I64" => TypeExpr::I64,
        "U256" => TypeExpr::U256,
        "F32" => TypeExpr::F32,
        "F64" => TypeExpr::F64,
        other => TypeExpr::Named(other.to_owned(), Vec::new()),
    }
}

fn lean_ast_type(core: &CoreProgram, ty: &str) -> String {
    lean_type(core, &ast_type_expr(ty))
}

fn value_type(core: &CoreProgram, cfg: &CfgGrammar, g: &CoreGrammar, s: CfgSym) -> String {
    match s {
        CfgSym::Term(i) => match &cfg.terms[i] {
            CfgTerm::Tok(n) => g
                .tokens
                .iter()
                .find(|t| &t.name == n)
                .map_or_else(|| "String".into(), |t| lean_type(core, &t.ty)),
            _ => "String".into(),
        },
        CfgSym::NonTerm(i) => {
            let nt = &cfg.nonterms[i];
            match nt.ebnf_kind {
                EbnfNtKind::User => lean_ast_type(core, &nt.ast_ty),
                EbnfNtKind::Opt => {
                    let e = cfg
                        .prods
                        .iter()
                        .find(|p| p.lhs == i && !p.rhs.is_empty())
                        .expect("option payload")
                        .rhs[0];
                    format!("(Option {})", value_type(core, cfg, g, e))
                }
                EbnfNtKind::Many0(e) | EbnfNtKind::Many1(e) | EbnfNtKind::Sep1(e, _) => {
                    format!("(List {})", value_type(core, cfg, g, e))
                }
                EbnfNtKind::Sep0(j) => value_type(core, cfg, g, CfgSym::NonTerm(j)),
            }
        }
    }
}

fn is_reversed_list_nt(cfg: &CfgGrammar, nt: usize) -> bool {
    matches!(
        cfg.nonterms[nt].ebnf_kind,
        EbnfNtKind::Many0(_) | EbnfNtKind::Many1(_) | EbnfNtKind::Sep1(_, _)
    )
}

fn sym_is_reversed_list(cfg: &CfgGrammar, sym: CfgSym) -> bool {
    matches!(sym, CfgSym::NonTerm(nt) if is_reversed_list_nt(cfg, nt))
}

fn b64_char(v: usize) -> char {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    char::from(TABLE[v & 63])
}

fn push_b64_u16(out: &mut String, v: usize) -> Result<(), String> {
    if v >= (1 << 18) {
        return Err(format!(
            "lean grammar table value {v} exceeds the 18-bit packed cell range"
        ));
    }
    out.push(b64_char(v & 63));
    out.push(b64_char((v >> 6) & 63));
    out.push(b64_char((v >> 12) & 63));
    Ok(())
}

fn push_b64_u24(out: &mut String, v: usize) -> Result<(), String> {
    if v >= (1 << 24) {
        return Err(format!(
            "lean grammar table offset {v} exceeds the 24-bit packed offset range"
        ));
    }
    out.push(b64_char(v & 63));
    out.push(b64_char((v >> 6) & 63));
    out.push(b64_char((v >> 12) & 63));
    out.push(b64_char((v >> 18) & 63));
    Ok(())
}

struct ValueTypePool {
    types: Vec<String>,
    by_type: BTreeMap<String, usize>,
    sym_ctor: BTreeMap<CfgSym, usize>,
}

impl ValueTypePool {
    fn build(core: &CoreProgram, cfg: &CfgGrammar, g: &CoreGrammar) -> Self {
        let mut pool = Self {
            types: Vec::new(),
            by_type: BTreeMap::new(),
            sym_ctor: BTreeMap::new(),
        };
        for sym in (1..cfg.nonterms.len())
            .map(CfgSym::NonTerm)
            .chain(cfg.tok_to_term.values().copied().map(CfgSym::Term))
        {
            let ty = value_type(core, cfg, g, sym);
            let id = if let Some(&existing) = pool.by_type.get(&ty) {
                existing
            } else {
                let id = pool.types.len();
                pool.types.push(ty.clone());
                pool.by_type.insert(ty, id);
                id
            };
            pool.sym_ctor.insert(sym, id);
        }
        pool
    }

    fn ctor(&self, sym: CfgSym) -> usize {
        self.sym_ctor[&sym]
    }
}

fn emit_reduction_lambda(cfg: &CfgGrammar, pool: &ValueTypePool, p: &CfgProd) -> String {
    let slot_val = |slot: usize| -> String {
        if sym_is_reversed_list(cfg, p.rhs[slot]) {
            format!("v{slot}.reverse")
        } else {
            format!("v{slot}")
        }
    };
    let (mut slots, term) = match &p.action {
        CfgAction::Accept => return "fun xs => xs.head?".to_owned(),
        CfgAction::OptNone => (vec![], "Option.none".into()),
        CfgAction::OptSome => (vec![0], format!("Option.some {}", slot_val(0))),
        CfgAction::ListEmpty => (vec![], "[]".into()),
        CfgAction::ListSingle => (vec![0], format!("[{}]", slot_val(0))),
        CfgAction::ListPush => (vec![0, 1], format!("{} :: v0", slot_val(1))),
        CfgAction::ListSepPush => (vec![0, 2], format!("{} :: v0", slot_val(2))),
        CfgAction::PassThrough => {
            let rhs = if sym_is_reversed_list(cfg, p.rhs[0]) && !is_reversed_list_nt(cfg, p.lhs) {
                "v0.reverse".to_owned()
            } else {
                "v0".to_owned()
            };
            (vec![0], rhs)
        }
        CfgAction::UserRule { rhs, arg_slots } => {
            let args = arg_slots
                .iter()
                .map(|n| slot_val(*n))
                .collect::<Vec<_>>()
                .join(" ");
            let term = match rhs {
                GrammarRhs::BracketVar(_) => args,
                GrammarRhs::UnitCtor { enum_name, variant }
                | GrammarRhs::Ctor {
                    enum_name, variant, ..
                } => format!("{enum_name}.{variant} {args}"),
            };
            (arg_slots.clone(), term)
        }
    };
    slots.sort_unstable();
    slots.dedup();
    let lhs_ctor = pool.ctor(CfgSym::NonTerm(p.lhs));
    if slots.is_empty() {
        return format!("fun _ => Option.some (.v{lhs_ctor} ({term}))");
    }
    let mut body = String::from("fun xs => do ");
    for slot in slots {
        let c = pool.ctor(p.rhs[slot]);
        let _ = write!(body, "let v{slot} ← xs[{slot}]?.bind as_v{c}; ");
    }
    let _ = write!(body, "return .v{lhs_ctor} ({term})");
    body
}

// Encode the action and goto tables as a sparse CSR byte stream (base-64 packed UInt16 pairs
// sorted by column per row, with UInt24 row offsets). Action columns `[0, termCount)` and goto
// columns `[termCount, cols)` stay strictly disjoint so Accept/NonAssocError/Shift/Reduce never
// collide with goto states.
fn emit_table(out: &mut String, t: &LrTable) -> Result<(), String> {
    let terms = t.cfg.terms.len();
    let mut row_offsets = String::with_capacity((t.actions.len() + 1) * 4);
    let mut entries = String::new();
    let mut nnz = 0usize;
    push_b64_u24(&mut row_offsets, 0)?;
    for (actions, gotos) in t.actions.iter().zip(&t.gotos) {
        let mut row: Vec<(usize, usize)> = Vec::with_capacity(actions.len() + gotos.len());
        for (&i, a) in actions {
            let val = match a {
                LrAction::Accept => 1,
                LrAction::NonAssocError => 2,
                LrAction::Shift(s) => 2 * s + 4,
                LrAction::Reduce(p) => 2 * p + 3,
            };
            row.push((i, val));
        }
        for (&i, &s) in gotos {
            row.push((terms + i, s + 1));
        }
        row.sort_unstable_by_key(|&(col, _)| col);
        for (col, val) in row {
            push_b64_u16(&mut entries, col)?;
            push_b64_u16(&mut entries, val)?;
            nnz += 1;
        }
        push_b64_u24(&mut row_offsets, nnz)?;
    }
    let mut prod_meta = String::with_capacity(t.cfg.prods.len() * 6);
    for p in &t.cfg.prods {
        push_b64_u16(&mut prod_meta, p.lhs)?;
        push_b64_u16(&mut prod_meta, p.rhs.len())?;
    }
    let _ = writeln!(
        out,
        "def termCount : Nat := {terms}\ndef rowOffsets : ByteArray := \"{row_offsets}\".toUTF8\ndef entries : ByteArray := \"{entries}\".toUTF8\ndef prodMeta : ByteArray := \"{prod_meta}\".toUTF8"
    );
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "emits Lean token classifiers, skip DFAs, sorted literals, and Van Wyk scanTokens table"
)]
fn emit_tokens(
    out: &mut String,
    core: &CoreProgram,
    g: &CoreGrammar,
    cfg: &CfgGrammar,
    pool: &ValueTypePool,
) {
    let literals = cfg
        .lit_to_term
        .iter()
        .map(|(s, i)| format!("({}, {i})", lean_str_lit(s)))
        .collect::<Vec<_>>()
        .join(", ");
    let mut symbols = cfg
        .lit_to_term
        .keys()
        .filter(|s| !s.is_empty() && !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
        .collect::<Vec<_>>();
    symbols.sort_by_key(|s| std::cmp::Reverse(s.len()));
    let syms = symbols
        .iter()
        .map(|s| lean_str_lit(s))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        out,
        "def symbols := ([{syms}] : List String).map String.toList\ndef literals : List (String × Nat) := [{literals}]"
    );
    let mut lits_sorted: Vec<(&String, &usize)> = cfg
        .lit_to_term
        .iter()
        .filter(|(lit, _)| !lit.is_empty())
        .collect();
    lits_sorted.sort_by(|(a, _), (b, _)| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    let lits_sorted_str = lits_sorted
        .iter()
        .map(|(lit, tid)| {
            let ends_word = lit
                .as_bytes()
                .last()
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
            let l = lean_str_lit(lit);
            format!("({l}, {l}.toUTF8, {ends_word}, {tid})")
        })
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        out,
        "def litsSorted : List (String × ByteArray × Bool × Nat) := [{lits_sorted_str}]"
    );
    let skip_dfas: Vec<String> = g
        .tokens
        .iter()
        .enumerate()
        .filter(|(_, t)| t.is_skip)
        .map(|(idx, _)| format!("tokPrefix_{idx}"))
        .collect();
    let has_block_slash_star = crate::lang::grammar_lr::grammar_has_slash_star_block_comment(g);
    let _ = writeln!(
        out,
        "def skipDfas : List (ByteArray → Nat → Option Nat) := [{}]\ndef hasBlockSlashStar : Bool := {has_block_slash_star}",
        skip_dfas.join(", ")
    );
    let mut tokens = vec![];
    let mut scan_tokens = vec![];
    let mut lookahead_tokens = vec![];
    for (idx, spec) in g.tokens.iter().enumerate() {
        let Some(&i) = cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        if spec.is_skip {
            continue;
        }
        let c = pool.ctor(CfgSym::Term(i));
        let (read, decoder) = match crate::lang::grammar_lr::token_decoder_for_type(&spec.ty) {
            TokenDecoder::Str => {
                if spec.ty == TypeExpr::Unit {
                    (format!("some (.v{c} ())"), ".text".to_owned())
                } else {
                    (format!("some (.v{c} t)"), ".text".to_owned())
                }
            }
            TokenDecoder::Bool => (
                format!(
                    r#"if t == "true" then some (.v{c} true) else if t == "false" then some (.v{c} false) else none"#
                ),
                ".bool".to_owned(),
            ),
            TokenDecoder::Int(IntWidth::Int) => (
                format!("(kayoParseIntTok t).map (fun n => .v{c} n)"),
                ".int none none".to_owned(),
            ),
            TokenDecoder::Int(IntWidth::I64) => (
                format!(
                    "(kayoParseIntTok t).bind (fun n => if -9223372036854775808 ≤ n && n < 9223372036854775808 then some (.v{c} (Int64.ofInt n)) else none)"
                ),
                ".int (some 9223372036854775807) (some 9223372036854775808)".to_owned(),
            ),
            TokenDecoder::Int(width) => {
                let n = match width {
                    IntWidth::U256 => "kayoIntToU256 n".to_owned(),
                    _ => format!("{}.ofNat n.toNat", lean_type(core, &spec.ty)),
                };
                let bound = match width {
                    IntWidth::U256 => "2^256",
                    IntWidth::U8 => "2^8",
                    IntWidth::U16 => "2^16",
                    IntWidth::U32 => "2^32",
                    _ => "2^64",
                };
                (
                    format!(
                        "(kayoParseIntTok t).bind (fun n => if 0 ≤ n && n < {bound} then some (.v{c} ({n})) else none)"
                    ),
                    format!(".int (some ({bound} - 1)) (some 0)"),
                )
            }
        };
        tokens.push(format!(
            "({i}, fun t => if tokDfa_{idx} t then readTok_{idx} t else none)"
        ));
        let arg = if spec.ty == TypeExpr::Unit { "_" } else { "t" };
        let _ = writeln!(
            out,
            "def readTok_{idx} ({arg} : String) : Option Value := {read}"
        );
        scan_tokens.push(format!("({i}, tokPrefix_{idx}, readTok_{idx})"));
        lookahead_tokens.push(format!("({i}, tokMatcher_{idx}, {decoder}, readTok_{idx})"));
    }
    let _ = writeln!(
        out,
        "def tokens : List (Nat × (String → Option Value)) := [{}]\ndef scanTokens : List (Nat × (ByteArray → Nat → Option Nat) × (String → Option Value)) := [{}]\ndef lookaheadTokens : List (Nat × TokenMatcher × TokenPrefixDecoder × (String → Option Value)) := [{}]",
        tokens.join(", "),
        scan_tokens.join(", "),
        lookahead_tokens.join(", ")
    );
}

fn emit_lr(out: &mut String, core: &CoreProgram, g: &CoreGrammar) -> Result<(), String> {
    let t = cached_lalr1_table(g);
    let cfg = &t.cfg;
    let pool = ValueTypePool::build(core, cfg, g);
    let n = &g.name;
    let ast = &g.ast_ty;
    let _ = writeln!(out, "namespace {n}LR");
    out.push_str(include_str!("Lexer.lean"));
    out.push_str("inductive Value where\n  | literal : String → Value\n");
    for (id, ty) in pool.types.iter().enumerate() {
        let _ = writeln!(out, "  | v{id} : {ty} → Value");
    }
    for (id, ty) in pool.types.iter().enumerate() {
        let _ = writeln!(
            out,
            "def as_v{id} : Value → Option {ty} | .v{id} x => some x | _ => none"
        );
    }
    emit_table(out, &t).map_err(|e| format!("grammar `{n}`: {e}"))?;
    let rules: Vec<String> = cfg
        .prods
        .iter()
        .map(|p| emit_reduction_lambda(cfg, &pool, p))
        .collect();
    let _ = writeln!(
        out,
        "def reductions : Array (List Value → Option Value) := #[\n  {}\n]",
        rules.join(",\n  ")
    );
    // Emit the tables between the matcher definitions and the parser that uses them.
    let parser_src = include_str!("Parser.lean");
    let (parser_head, parser_tail) = parser_src
        .split_once("\ndef choose ")
        .expect("Parser.lean must contain `def choose`");
    out.push_str(parser_head);
    out.push('\n');
    emit_lean_tok_matcher_in_lr(out, g).map_err(|e| format!("grammar `{n}`: {e}"))?;
    emit_tokens(out, core, g, cfg, &pool);
    out.push_str("\ndef choose ");
    out.push_str(parser_tail);
    let start_ctor = pool.ctor(CfgSym::NonTerm(1));
    let ast_lean = lean_ast_type(core, ast);
    let fuel_mult = 2 * t.state_count + cfg.prods.len();
    let _ = writeln!(
        out,
        "def parseChecked (ts : List String) : KayoParseStatus {ast_lean} :=\n  (parseLoop ((tokenFuelUnits ts + 2) * {fuel_mult}) [0] [] ts).andThen as_v{start_ctor}\ndef parse (ts : List String) : Option {ast_lean} := (parseChecked ts).toOption\ndef parseStrChecked (src : String) : KayoParseStatus {ast_lean} :=\n  let bs := src.toUTF8\n  match skipTrivia bs 0 with\n  | none => .rejected\n  | some p0 => (parseStrLoop ((bs.size + 2) * {fuel_mult}) [0] [] bs p0).andThen as_v{start_ctor}\ndef parseStr (src : String) : Option {ast_lean} := (parseStrChecked src).toOption\nend {n}LR"
    );
    let sym_lits = crate::lang::grammar_lr::symbolic_literals(g);
    let skip_line_comment = !sym_lits.iter().any(|s| s == "//");
    let skip_block_comment = !sym_lits.iter().any(|s| s == "/*");
    let _ = writeln!(
        out,
        "def __kayo_fn_{n}_lex (src : String) : List String := {n}LR.lex {skip_line_comment} {skip_block_comment} {n}LR.symbols src\ndef __kayo_fn_{n}_parse (ts : List String) : Option {ast_lean} := {n}LR.parse ts\ndef __kayo_fn_{n}_parse_str (src : String) : Option {ast_lean} :=\n  {n}LR.parseStr src\ndef __kayo_fn_{n}_parse_checked (ts : List String) : Outcome (Option {ast_lean}) :=\n  ({n}LR.parseChecked ts).toOutcome\ndef __kayo_fn_{n}_parse_str_checked (src : String) : Outcome (Option {ast_lean}) :=\n  ({n}LR.parseStrChecked src).toOutcome"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn token_list_lookahead_preserves_values_and_splits() {
        let core = crate::lang::elaborate_spec(
            r#"
tokens Lex {
    Number: U8 = "[-+0-9a-fA-FxX_]+",
    Flag: Bool = "[a-z]+",
}
enum Expr { Num(U8), Bit(Bool) }
grammar G: Lex <-> Expr {
    Expr {
        e:Atom "»" "»" <-> e;
        e:Atom "6" <-> e;
        e:Atom "x" <-> e;
    }
    Atom -> Expr {
        Number(n) <-> Expr::Num(n);
        Flag(b) <-> Expr::Bit(b);
    }
}
test smoke { 0 }
"#,
        )
        .expect("grammar fixture");
        let mut source = super::super::emit_lean_spec(&core).expect("Lean grammar");
        source.push_str(
            r#"
open KayoSpec

#eval show IO Unit from do
  let shape (look : Option (Nat × GLR.Value × List String)) := look.map fun (a, _, rest) => (a, rest)
  for s in [0:20] do
    for ts in [[], [""], ["»»"], ["»»λ"], ["falsex"], ["256"], ["0x"], ["-0x0", "»»"]] do
      unless shape (GLR.lookahead s ts) == shape (GLR.lookaheadSpec s ts) do
        throw (IO.userError s!"lookahead differs in state {s}: {ts}")
  let numbers : List (List String × UInt8) := [(["256"], 25), (["0xff", "»»"], 255), (["-0x0", "»»"], 0)]
  for (ts, expected) in numbers do
    match __kayo_fn_G_parse ts with
    | some (.Num n) => unless n == expected do throw (IO.userError s!"wrong value for {ts}")
    | _ => throw (IO.userError s!"expected a number for {ts}")
  unless __kayo_fn_G_parse ["falsex"] matches some (.Bit false) do
    throw (IO.userError "expected a boolean prefix")
"#,
        );
        let output = kayo_process::ProcessSpec::new("lean")
            .env("ELAN_TOOLCHAIN", super::super::TOOLCHAIN)
            .arg("--stdin")
            .stdin_bytes(source)
            .run()
            .expect("Lean process");
        assert!(
            output.success()
                && !output.stdout_lossy().contains("warning:")
                && !output.stderr_lossy().contains("warning:"),
            "{}{}",
            output.stdout_lossy(),
            output.stderr_lossy()
        );
    }
}
