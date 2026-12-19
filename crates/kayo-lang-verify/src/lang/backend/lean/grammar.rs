#![forbid(unsafe_code)]
//! Total LALR(1) parser, token matcher, and syntax highlighter emission for `LeanLayer` (`A4`).

use super::lean_type;
use crate::lang::backend::lean::expr::lean_str_lit;
use crate::lang::core_ir::CoreGrammar;
use crate::lang::core_ir::{GrammarItem, GrammarRhs, TypeExpr};
use crate::lang::grammar_lr::{
    CfgAction, CfgGrammar, CfgProd, CfgSym, CfgTerm, EbnfNtKind, LrAction, LrTable,
    cached_lalr1_table,
};
use std::collections::BTreeSet;
use std::fmt::Write as _;

pub(super) fn emit_lean_grammar(out: &mut String, g: &CoreGrammar) {
    emit_lean_tok_matcher(out, g);
    emit_lean_highlight_fn(out, g);
    emit_lr(out, g);
}

fn emit_lean_tok_matcher(out: &mut String, g: &CoreGrammar) {
    let gn = &g.name;
    for (idx, spec) in g.tokens.iter().enumerate() {
        let dfa = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| crate::lang::grammar_lr::compile_token_dfa(&spec.pattern).ok());
        if let Some(dfa) = dfa {
            let _ = writeln!(
                out,
                "def __kayo_tok_dfa_{gn}_{idx}_step (st : Nat) (b : UInt8) : Option Nat :="
            );
            out.push_str("  match st with\n");
            for (sid, st) in dfa.states.iter().enumerate() {
                if st.transitions.is_empty() {
                    continue;
                }
                let mut rhs = "none".to_owned();
                for &(lo, hi, next) in st.transitions.iter().rev() {
                    let cond = if lo == hi {
                        format!("b == {lo}")
                    } else {
                        format!("{lo} ≤ b && b ≤ {hi}")
                    };
                    rhs = format!("(if {cond} then some {next} else {rhs})");
                }
                let _ = writeln!(out, "  | {sid} => {rhs}");
            }
            out.push_str("  | _ => none\n\n");
            let accepts: Vec<String> = dfa
                .states
                .iter()
                .enumerate()
                .filter(|(_, s)| s.accept)
                .map(|(i, _)| format!("st == {i}"))
                .collect();
            let accept_expr = if accepts.is_empty() {
                "false".to_owned()
            } else {
                accepts.join(" || ")
            };
            let _ = writeln!(
                out,
                "def __kayo_tok_dfa_{gn}_{idx} (tok : String) : Bool :=\n  match tok.toUTF8.toList.foldlM __kayo_tok_dfa_{gn}_{idx}_step {} with\n  | some st => {accept_expr}\n  | none => false\n",
                dfa.start
            );
        } else {
            let _ = writeln!(
                out,
                "def __kayo_tok_dfa_{gn}_{idx} (tok : String) : Bool := tok == {}\n",
                lean_str_lit(&spec.pattern)
            );
        }
    }
}

fn emit_lean_highlight_fn(out: &mut String, g: &CoreGrammar) {
    let gn = &g.name;
    let mut kw_lits = BTreeSet::new();
    let mut op_lits = BTreeSet::new();
    let mut punct_lits = BTreeSet::new();
    for r in &g.rules {
        for item in &r.items {
            if let GrammarItem::Lit(lit) = item {
                if lit.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                    kw_lits.insert(lit.clone());
                } else if matches!(lit.as_str(), "(" | ")" | "[" | "]" | "{" | "}" | "," | ";") {
                    punct_lits.insert(lit.clone());
                } else {
                    op_lits.insert(lit.clone());
                }
            }
        }
    }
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
        let _ = writeln!(
            out,
            "      else if __kayo_tok_dfa_{gn}_{idx} t then {}",
            lean_str_lit(&spec.scope)
        );
    }
    out.push_str("      else \"unknown\"\n");
    out.push_str("    (t, cls))\n\n");
}

fn tag(sym: CfgSym) -> String {
    match sym {
        CfgSym::Term(i) => format!("t{i}"),
        CfgSym::NonTerm(i) => format!("n{i}"),
    }
}

fn value_type(cfg: &CfgGrammar, g: &CoreGrammar, s: CfgSym) -> String {
    match s {
        CfgSym::Term(i) => match &cfg.terms[i] {
            CfgTerm::Tok(n) => g
                .tokens
                .iter()
                .find(|t| &t.name == n)
                .map_or_else(|| "String".into(), |t| lean_type(&t.ty)),
            _ => "String".into(),
        },
        CfgSym::NonTerm(i) => {
            let nt = &cfg.nonterms[i];
            match nt.ebnf_kind {
                EbnfNtKind::User if nt.ast_ty == "Str" => "String".into(),
                EbnfNtKind::User => nt.ast_ty.clone(),
                EbnfNtKind::Opt => {
                    let e = cfg
                        .prods
                        .iter()
                        .find(|p| p.lhs == i && !p.rhs.is_empty())
                        .expect("option payload")
                        .rhs[0];
                    format!("(Option {})", value_type(cfg, g, e))
                }
                EbnfNtKind::Many0(e) | EbnfNtKind::Many1(e) | EbnfNtKind::Sep1(e, _) => {
                    format!("(List {})", value_type(cfg, g, e))
                }
                EbnfNtKind::Sep0(j) => value_type(cfg, g, CfgSym::NonTerm(j)),
            }
        }
    }
}

fn emit_reduction(out: &mut String, i: usize, p: &CfgProd) {
    let _ = writeln!(out, "def reduce{i} (xs : List Value) : Option Value := do");
    let (mut slots, term) = match &p.action {
        CfgAction::Accept => {
            out.push_str("  xs.head?\n");
            return;
        }
        CfgAction::OptNone => (vec![], "none".into()),
        CfgAction::OptSome => (vec![0], "some v0".into()),
        CfgAction::ListEmpty => (vec![], "[]".into()),
        CfgAction::ListSingle => (vec![0], "[v0]".into()),
        CfgAction::ListPush => (vec![0, 1], "v0 ++ [v1]".into()),
        CfgAction::ListSepPush => (vec![0, 2], "v0 ++ [v2]".into()),
        CfgAction::PassThrough => (vec![0], "v0".into()),
        CfgAction::UserRule { rhs, arg_slots } => {
            let args = arg_slots
                .iter()
                .map(|n| format!("v{n}"))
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
    for slot in slots {
        let _ = writeln!(
            out,
            "  let .{} v{slot} ← xs[{slot}]? | none",
            tag(p.rhs[slot])
        );
    }
    let _ = writeln!(out, "  return .n{} ({term})", p.lhs);
}

// Encode the row-major action and goto tables as one literal to avoid
// elaborating a Lean term for every cell. Parser.lean decodes fixed-width
// decimal cells, with 0 for missing entries, odd reductions and even shifts.
fn emit_table(out: &mut String, t: &LrTable) {
    let terms = t.cfg.terms.len();
    let cols = terms + t.cfg.nonterms.len();
    let digits = (2 * t.state_count.max(t.cfg.prods.len()) + 4)
        .to_string()
        .len();
    let mut data = String::new();
    for (actions, gotos) in t.actions.iter().zip(&t.gotos) {
        let mut row = vec![0; cols];
        for (&i, a) in actions {
            row[i] = match a {
                LrAction::Accept => 1,
                LrAction::NonAssocError => 2,
                LrAction::Shift(s) => 2 * s + 4,
                LrAction::Reduce(p) => 2 * p + 3,
            };
        }
        for (&i, &s) in gotos {
            row[terms + i] = s + 1;
        }
        for value in row {
            let _ = write!(data, "{value:0digits$}");
        }
    }
    let _ = writeln!(
        out,
        "def cols : Nat := {cols}\ndef digits : Nat := {digits}\ndef termCount : Nat := {terms}\ndef table : ByteArray := \"{data}\".toUTF8"
    );
}

fn emit_tokens(out: &mut String, g: &CoreGrammar, cfg: &CfgGrammar) {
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
    let mut tokens = vec![];
    for (idx, spec) in g.tokens.iter().enumerate() {
        let Some(i) = cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        if spec.is_skip {
            continue;
        }
        let read = match spec.ty {
            TypeExpr::Str => format!("some (.t{i} t)"),
            TypeExpr::Unit => format!("some (.t{i} ())"),
            TypeExpr::Int => {
                format!(r#"(kayoParseIntTok (t.replace "_" "")).map (fun n => .t{i} n)"#)
            }
            TypeExpr::I64 => format!(
                "(kayoParseIntTok (t.replace \"_\" \"\")).bind (fun n => if -9223372036854775808 ≤ n && n < 9223372036854775808 then some (.t{i} (Int64.ofInt n)) else none)"
            ),
            _ => {
                let n = match spec.ty {
                    TypeExpr::U256 => "kayoIntToU256 n".to_owned(),
                    TypeExpr::Int | TypeExpr::I64 => "n".to_owned(),
                    _ => format!("{}.ofNat n.toNat", lean_type(&spec.ty)),
                };
                let bound = match spec.ty {
                    TypeExpr::U256 => "2^256",
                    TypeExpr::U8 => "2^8",
                    TypeExpr::U16 => "2^16",
                    TypeExpr::U32 => "2^32",
                    _ => "2^64",
                };
                format!(
                    "(kayoParseIntTok (t.replace \"_\" \"\")).bind (fun n => if 0 ≤ n && n < {bound} then some (.t{i} ({n})) else none)"
                )
            }
        };
        tokens.push(format!(
            "({i}, fun t => if __kayo_tok_dfa_{}_{idx} t then {read} else none)",
            g.name
        ));
    }
    let _ = writeln!(
        out,
        "def tokens : List (Nat × (String → Option Value)) := [{}]",
        tokens.join(", ")
    );
}

fn emit_lr(out: &mut String, g: &CoreGrammar) {
    let t = cached_lalr1_table(g);
    let cfg = &t.cfg;
    let n = &g.name;
    let ast = &g.ast_ty;
    let _ = writeln!(out, "namespace {n}LR");
    out.push_str(include_str!("Lexer.lean"));
    out.push_str("inductive Value where\n  | literal : String → Value\n");
    for sym in (1..cfg.nonterms.len())
        .map(CfgSym::NonTerm)
        .chain(cfg.tok_to_term.values().copied().map(CfgSym::Term))
    {
        let _ = writeln!(
            out,
            "  | {} : {} → Value",
            tag(sym),
            value_type(cfg, g, sym)
        );
    }
    emit_table(out, &t);
    emit_tokens(out, g, cfg);
    let mut rules = Vec::new();
    for (i, p) in cfg.prods.iter().enumerate() {
        emit_reduction(out, i, p);
        rules.push(format!("({}, {}, reduce{i})", p.lhs, p.rhs.len()));
    }
    let _ = writeln!(
        out,
        "def reductions : Array (Nat × Nat × (List Value → Option Value)) := #[{}]",
        rules.join(",\n  ")
    );
    out.push_str(include_str!("Parser.lean"));
    let _ = writeln!(
        out,
        "def parse (ts : List String) : Option {ast} := do\n  let .n1 v ← parseLoop ((ts.length + 1) * {}) [0] [] ts | none\n  return v\nend {n}LR",
        2 * t.state_count + cfg.prods.len()
    );
    let skip_line_comment = g.tokens.iter().any(|t| {
        t.is_skip
            && g.token_dfas
                .get(&t.name)
                .is_some_and(|dfa| dfa.matches_exact("//x"))
    });
    let skip_block_comment = g.tokens.iter().any(|t| {
        t.is_skip
            && g.token_dfas
                .get(&t.name)
                .is_some_and(|dfa| dfa.matches_exact("/* x */"))
    });
    let _ = writeln!(
        out,
        "def __kayo_fn_{n}_lex (src : String) : List String := {n}LR.lex {skip_line_comment} {skip_block_comment} {n}LR.symbols src\ndef __kayo_fn_{n}_parse (ts : List String) : Option {ast} := {n}LR.parse ts\ndef __kayo_fn_{n}_parse_str (src : String) : Option {ast} :=\n  __kayo_fn_{n}_parse (__kayo_fn_{n}_lex src)"
    );
}
