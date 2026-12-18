#![forbid(unsafe_code)]
//! Lossless Concrete Syntax Trees (`Cst<T>`), automatic `Span` provenance, and precedence-aware
//! bidirectional `*_unparse` for any [`CoreGrammar`] (`T08`).
//!
//! Powered by the same Van Wyk Context-Aware `LR(1)` engine in [`crate::lang::grammar_lr`],
//! providing two ironclad roundtrip guarantees with ZERO `span: Span` pollution on user ASTs:
//! 1. **Lossless CST roundtrip**: `unparse_cst(parse_cst(src)) == src` byte-for-byte, preserving
//!    all whitespace and comments.
//! 2. **Canonical AST roundtrip**: `parse_str(unparse(ast)) == Some(ast)` with automatic minimal
//!    parenthesization derived directly from the grammar's `precedence { ... }` table.

use std::collections::BTreeMap;

use crate::lang::core_ir::{Assoc, GrammarItem, GrammarRepeat, GrammarRhs, TypeExpr};
use crate::lang::core_eval::Val;
use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule, CoreNonTerm, IntWidth};
use crate::lang::grammar_lr::{
    CfgAction, CfgTerm, LrAction, LrTable, cached_lalr1_table, scan_next_token_context_aware,
    try_skip_grammar_trivia_for_grammar,
};

/// Byte + 1-based `(line, col)` span attached automatically to CST/AST nodes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct NodeSpan {
    /// Start byte offset (inclusive).
    pub start: usize,
    /// End byte offset (exclusive).
    pub end: usize,
    /// 1-based start line.
    pub line: usize,
    /// 1-based start column (UTF-8 char offset within line).
    pub col: usize,
}

impl NodeSpan {
    /// Compute 1-based `(line, col)` from `src` and byte offsets `(start, end)`.
    #[must_use]
    pub fn from_bytes(src: &str, start: usize, end: usize) -> Self {
        let (line, col) = line_col_at(src, start);
        Self {
            start,
            end,
            line,
            col,
        }
    }

    /// Materialize this span as a Kayo `Span { start, end, line, col }` struct value.
    #[must_use]
    pub fn to_val(self) -> Val {
        let mut fields = BTreeMap::new();
        fields.insert(
            "start".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.start).unwrap_or(0)),
        );
        fields.insert(
            "end".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.end).unwrap_or(0)),
        );
        fields.insert(
            "line".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.line).unwrap_or(1)),
        );
        fields.insert(
            "col".to_owned(),
            Val::Int(IntWidth::U64, i128::try_from(self.col).unwrap_or(1)),
        );
        Val::Struct("Span".to_owned(), fields)
    }
}

/// Compute 1-based `(line, col)` for `byte_offset` in `src`.
#[must_use]
pub fn line_col_at(src: &str, byte_offset: usize) -> (usize, usize) {
    let clamped = byte_offset.min(src.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for (idx, ch) in src.char_indices() {
        if idx >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// Single lossless concrete token with its exact leading trivia (whitespace & comments).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CstToken {
    /// Exact byte slice of leading whitespace/comments before this token.
    pub leading_trivia: String,
    /// Exact token text slice.
    pub text: String,
    /// Token start byte offset.
    pub start: usize,
    /// Token end byte offset.
    pub end: usize,
}

/// Lossless Concrete Syntax Tree paired with its clean AST and per-node `Span` provenance table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CstTree {
    /// Grammar name that produced this tree.
    pub grammar: String,
    /// All concrete tokens in source order with exact leading trivia.
    pub tokens: Vec<CstToken>,
    /// Exact trailing trivia (whitespace/comments) after the final token before EOF.
    pub trailing_trivia: String,
    /// Root AST node span.
    pub root_span: NodeSpan,
    /// Clean AST value (zero `span` field pollution).
    pub ast: Val,
    /// Automatic provenance side-table mapping every reduced AST node to its exact [`NodeSpan`].
    pub node_spans: Vec<(Val, NodeSpan)>,
    /// User grammar production keys (`grammar::<G>::<label>`) reduced while building this CST.
    pub fired_productions: Vec<String>,
}

/// Reconstruct the exact original source byte-for-byte from a [`CstTree`].
#[must_use]
pub fn unparse_cst(cst: &CstTree) -> String {
    let mut out = String::new();
    for tok in &cst.tokens {
        out.push_str(&tok.leading_trivia);
        out.push_str(&tok.text);
    }
    out.push_str(&cst.trailing_trivia);
    out
}

fn token_val_for_cst(g: &CoreGrammar, table: &LrTable, tid: usize, text: &str) -> Val {
    match &table.cfg.terms[tid] {
        CfgTerm::Eof => Val::Unit,
        CfgTerm::Lit(_) => Val::Str(text.to_owned()),
        CfgTerm::Tok(tname) => {
            if let Some(spec) = g.tokens.iter().find(|t| t.name == *tname) {
                if spec.pattern.starts_with("0x")
                    && let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"))
                {
                    if matches!(spec.ty, TypeExpr::Str) {
                        return Val::Str(text.to_owned());
                    }
                    let clean: String = hex.chars().filter(|&c| c != '_').collect();
                    if spec.ty == TypeExpr::Int
                        && let Some(n) = kayo_native_rt::KayoInt::from_str_radix(&clean, 16)
                    {
                        return Val::Z(n);
                    }
                    if let Ok(n) = i128::from_str_radix(&clean, 16) {
                        return Val::Int(IntWidth::from_type(&spec.ty), n);
                    }
                }
                if matches!(
                    spec.ty,
                    TypeExpr::Int
                        | TypeExpr::U8
                        | TypeExpr::U16
                        | TypeExpr::U32
                        | TypeExpr::U64
                        | TypeExpr::I64
                        | TypeExpr::U256
                ) {
                    let clean: String = text.chars().filter(|&c| c != '_').collect();
                    if spec.ty == TypeExpr::Int
                        && let Ok(n) = clean.parse()
                    {
                        return Val::Z(n);
                    }
                    if let Ok(n) = clean.parse::<i128>() {
                        return Val::Int(IntWidth::from_type(&spec.ty), n);
                    }
                }
            }
            Val::Str(text.to_owned())
        }
    }
}

/// Parse `src` with `g` using the Van Wyk Context-Aware `LR(1)` automaton, returning a lossless
/// [`CstTree`] preserving all trivia and recording exact [`NodeSpan`]s for every reduced AST node.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "context-aware LR(1) shift-reduce CST & span recorder"
)]
pub fn parse_cst_lr(g: &CoreGrammar, src: &str) -> Option<CstTree> {
    let table = cached_lalr1_table(g);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<(Val, usize, usize)> = Vec::new();
    let mut tokens: Vec<CstToken> = Vec::new();
    let mut node_spans: Vec<(Val, NodeSpan)> = Vec::new();
    let mut fired_productions: Vec<String> = Vec::new();
    let mut byte_pos = 0usize;

    loop {
        let state = *state_stack.last()?;
        let (lookahead_tid, lookahead_text, tok_start, next_byte_pos) =
            scan_next_token_context_aware(g, &table, state, src, byte_pos)?;

        match table.actions[state].get(&lookahead_tid).copied()? {
            LrAction::Shift(next_state) => {
                let leading_trivia = src[byte_pos..tok_start].to_owned();
                tokens.push(CstToken {
                    leading_trivia,
                    text: lookahead_text.clone(),
                    start: tok_start,
                    end: next_byte_pos,
                });
                let tok_val = token_val_for_cst(g, &table, lookahead_tid, &lookahead_text);
                state_stack.push(next_state);
                val_stack.push((tok_val, tok_start, next_byte_pos));
                byte_pos = next_byte_pos;
            }
            LrAction::Reduce(prod_idx) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || val_stack.len() < pop_n {
                    return None;
                }
                let start_idx = val_stack.len() - pop_n;
                let children: Vec<(Val, usize, usize)> = val_stack.drain(start_idx..).collect();
                state_stack.truncate(state_stack.len() - pop_n);

                let (span_start, span_end) =
                    if let (Some((_, s, _)), Some((_, _, e))) = (children.first(), children.last())
                    {
                        (*s, *e)
                    } else {
                        let p = try_skip_grammar_trivia_for_grammar(g, src, byte_pos).ok()?;
                        (p, p)
                    };

                let reduced = match &prod.action {
                    CfgAction::Accept => {
                        let (ast, rs, re) = children.into_iter().next()?;
                        let trailing_trivia = src[byte_pos..].to_owned();
                        let root_span = NodeSpan::from_bytes(src, rs, re);
                        return Some(CstTree {
                            grammar: g.name.clone(),
                            tokens,
                            trailing_trivia,
                            root_span,
                            ast,
                            node_spans,
                            fired_productions,
                        });
                    }
                    CfgAction::OptNone => Val::None,
                    CfgAction::OptSome => Val::Some(Box::new(children.into_iter().next()?.0)),
                    CfgAction::ListEmpty => Val::List(Vec::new()),
                    CfgAction::ListSingle => Val::List(vec![children.into_iter().next()?.0]),
                    CfgAction::ListPush => {
                        let mut it = children.into_iter();
                        let Val::List(mut xs) = it.next()?.0 else {
                            return None;
                        };
                        xs.push(it.next()?.0);
                        Val::List(xs)
                    }
                    CfgAction::ListSepPush => {
                        let mut it = children.into_iter();
                        let Val::List(mut xs) = it.next()?.0 else {
                            return None;
                        };
                        let _sep = it.next()?;
                        xs.push(it.next()?.0);
                        Val::List(xs)
                    }
                    CfgAction::PassThrough => children.into_iter().next()?.0,
                    CfgAction::UserRule { rhs, arg_slots } => {
                        let val = match rhs {
                            GrammarRhs::BracketVar(_) => {
                                let slot = *arg_slots.first()?;
                                children.get(slot)?.0.clone()
                            }
                            GrammarRhs::UnitCtor { enum_name, variant } => {
                                Val::Ctor(enum_name.clone(), variant.clone(), Vec::new())
                            }
                            GrammarRhs::Ctor {
                                enum_name, variant, ..
                            } => {
                                let args: Vec<Val> = arg_slots
                                    .iter()
                                    .filter_map(|&slot| children.get(slot).map(|c| c.0.clone()))
                                    .collect();
                                Val::Ctor(enum_name.clone(), variant.clone(), args)
                            }
                        };
                        fired_productions.push(format!("grammar::{}::{}", g.name, prod.label));
                        node_spans
                            .push((val.clone(), NodeSpan::from_bytes(src, span_start, span_end)));
                        val
                    }
                };

                let top_state = *state_stack.last()?;
                let next_state = *table.gotos[top_state].get(&prod.lhs)?;
                state_stack.push(next_state);
                val_stack.push((reduced, span_start, span_end));
            }
            LrAction::Accept => {
                let (ast, rs, re) = val_stack.pop()?;
                let trailing_trivia = src[byte_pos..].to_owned();
                let root_span = NodeSpan::from_bytes(src, rs, re);
                return Some(CstTree {
                    grammar: g.name.clone(),
                    tokens,
                    trailing_trivia,
                    root_span,
                    ast,
                    node_spans,
                    fired_productions,
                });
            }
            LrAction::NonAssocError => return None,
        }
    }
}

/// First-class precedence-aware canonical unparser `G_unparse(ast) -> Str` for any [`CoreGrammar`].
///
/// Automatically inserts minimal grouping parentheses `"(" e ")"` whenever child precedence is
/// looser than parent precedence or violates associativity, and separates adjacent tokens safely
/// so `parse_str(unparse(ast)) == Some(ast)`.
#[must_use]
pub fn unparse_ast(g: &CoreGrammar, ast: &Val) -> Option<String> {
    let start_nt = g.nonterms.first()?;
    let nt_map: BTreeMap<&str, &CoreNonTerm> =
        g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut toks = Vec::new();
    unparse_nt(g, &nt_map, start_nt, ast, None, &mut toks)?;
    Some(join_tokens_safely(&toks))
}

#[derive(Clone, Copy)]
struct ParentPrec {
    level: usize,
    assoc: Assoc,
    is_right_child: bool,
}

fn find_bracket_delims(nt: &CoreNonTerm) -> Option<(&str, &str)> {
    for r in &nt.rules {
        if let GrammarRhs::BracketVar(_) = &r.rhs
            && let [
                GrammarItem::Lit(open),
                GrammarItem::NonTerm(_)
                | GrammarItem::TypedNonTerm {
                    repeat: GrammarRepeat::One,
                    ..
                },
                GrammarItem::Lit(close),
            ] = r.items.as_slice()
        {
            return Some((open.as_str(), close.as_str()));
        }
    }
    None
}

fn needs_parens(rule: &CoreGrammarRule, parent: Option<ParentPrec>) -> bool {
    let Some(p) = parent else {
        return false;
    };
    if rule.level == 0 || p.level == 0 {
        return false;
    }
    // Lower level number = tighter binding (`1` tightest .. `N` loosest).
    if rule.level > p.level {
        return true;
    }
    if rule.level == p.level {
        match p.assoc {
            Assoc::Left => p.is_right_child,
            Assoc::Right => !p.is_right_child,
            Assoc::NonAssoc => true,
        }
    } else {
        false
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "recursive precedence-aware AST-to-token unparser across all EBNF forms"
)]
fn unparse_nt(
    g: &CoreGrammar,
    nt_map: &BTreeMap<&str, &CoreNonTerm>,
    nt: &CoreNonTerm,
    val: &Val,
    parent: Option<ParentPrec>,
    out: &mut Vec<String>,
) -> Option<()> {
    // 1. Try direct constructor rules (`Ctor` / `UnitCtor`) in this nonterminal first.
    for rule in &nt.rules {
        let bindings = match (&rule.rhs, val) {
            (GrammarRhs::UnitCtor { enum_name, variant }, Val::Ctor(ve, vv, vargs))
                if ve == enum_name && vv == variant && vargs.is_empty() =>
            {
                BTreeMap::new()
            }
            (
                GrammarRhs::Ctor {
                    enum_name,
                    variant,
                    args,
                },
                Val::Ctor(ve, vv, vargs),
            ) if ve == enum_name && vv == variant && args.len() == vargs.len() => {
                let mut map = BTreeMap::new();
                for (aname, aval) in args.iter().zip(vargs.iter()) {
                    map.insert(aname.as_str(), aval);
                }
                map
            }
            _ => continue,
        };

        let mut trial = Vec::new();
        let wrap = needs_parens(rule, parent);
        let delims = if wrap { find_bracket_delims(nt) } else { None };
        if let Some((open, _)) = delims {
            trial.push(open.to_owned());
        }

        let mut ok = true;
        let nt_positions: Vec<usize> = rule
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, it)| matches!(it, GrammarItem::NonTerm(_)).then_some(i))
            .collect();
        let first_nt_pos = nt_positions.first().copied();

        for (idx, item) in rule.items.iter().enumerate() {
            match item {
                GrammarItem::Lit(lit) => trial.push(lit.clone()),
                GrammarItem::TokCap { tok_name, var } => {
                    let Some(&arg_val) = bindings.get(var.as_str()) else {
                        ok = false;
                        break;
                    };
                    let Some(txt) = unparse_token_val(g, tok_name, arg_val) else {
                        ok = false;
                        break;
                    };
                    trial.push(txt);
                }
                GrammarItem::NonTerm(var) => {
                    let Some(&arg_val) = bindings.get(var.as_str()) else {
                        ok = false;
                        break;
                    };
                    let is_right = first_nt_pos.is_some_and(|fp| idx > fp);
                    let child_parent = if rule.level > 0 {
                        Some(ParentPrec {
                            level: rule.level,
                            assoc: rule.assoc,
                            is_right_child: is_right,
                        })
                    } else {
                        None
                    };
                    if unparse_nt(g, nt_map, nt, arg_val, child_parent, &mut trial).is_none() {
                        ok = false;
                        break;
                    }
                }
                GrammarItem::TypedNonTerm {
                    var,
                    nonterm,
                    repeat,
                    ..
                } => {
                    let Some(&arg_val) = bindings.get(var.as_str()) else {
                        ok = false;
                        break;
                    };
                    if unparse_typed_item(g, nt_map, nonterm, repeat, arg_val, &mut trial).is_none()
                    {
                        ok = false;
                        break;
                    }
                }
                GrammarItem::TokVariant { .. } | GrammarItem::ByteRead { .. } => {
                    ok = false;
                    break;
                }
            }
        }

        if ok {
            if let Some((_, close)) = delims {
                trial.push(close.to_owned());
            }
            out.extend(trial);
            return Some(());
        }
    }

    // 2. Try pass-through wrapper rules (`x:SubNt <-> x;` or `"(" e ")" <-> e;` / `"else" e:If <-> e;`).
    for rule in &nt.rules {
        let GrammarRhs::BracketVar(bvar) = &rule.rhs else {
            continue;
        };
        // Skip self-recursive grouping brackets like `"(" e ")" <-> e;` to prevent infinite loops!
        if rule
            .items
            .iter()
            .any(|it| matches!(it, GrammarItem::NonTerm(v) if v == bvar))
        {
            continue;
        }
        let mut trial = Vec::new();
        let mut ok = true;
        for item in &rule.items {
            match item {
                GrammarItem::Lit(lit) => trial.push(lit.clone()),
                GrammarItem::TokCap { tok_name, var } if var == bvar => {
                    let Some(txt) = unparse_token_val(g, tok_name, val) else {
                        ok = false;
                        break;
                    };
                    trial.push(txt);
                }
                GrammarItem::TypedNonTerm {
                    var,
                    nonterm,
                    repeat,
                    ..
                } if var == bvar => {
                    if unparse_typed_item(g, nt_map, nonterm, repeat, val, &mut trial).is_none() {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            out.extend(trial);
            return Some(());
        }
    }

    None
}

fn unparse_typed_item(
    g: &CoreGrammar,
    nt_map: &BTreeMap<&str, &CoreNonTerm>,
    target: &str,
    repeat: &GrammarRepeat,
    val: &Val,
    out: &mut Vec<String>,
) -> Option<()> {
    let emit_single = |v: &Val, dst: &mut Vec<String>| -> Option<()> {
        if let Some(&sub_nt) = nt_map.get(target) {
            unparse_nt(g, nt_map, sub_nt, v, None, dst)
        } else {
            let txt = unparse_token_val(g, target, v)?;
            dst.push(txt);
            Some(())
        }
    };

    match repeat {
        GrammarRepeat::One => emit_single(val, out),
        GrammarRepeat::Opt => match val {
            Val::None => Some(()),
            Val::Some(inner) => emit_single(inner, out),
            _ => None,
        },
        GrammarRepeat::Many0 => {
            let Val::List(xs) = val else {
                return None;
            };
            for x in xs {
                emit_single(x, out)?;
            }
            Some(())
        }
        GrammarRepeat::Many1 => {
            let Val::List(xs) = val else {
                return None;
            };
            if xs.is_empty() {
                return None;
            }
            for x in xs {
                emit_single(x, out)?;
            }
            Some(())
        }
        GrammarRepeat::Sep0(sep) => {
            let Val::List(xs) = val else {
                return None;
            };
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(sep.clone());
                }
                emit_single(x, out)?;
            }
            Some(())
        }
        GrammarRepeat::Sep1(sep) => {
            let Val::List(xs) = val else {
                return None;
            };
            if xs.is_empty() {
                return None;
            }
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(sep.clone());
                }
                emit_single(x, out)?;
            }
            Some(())
        }
    }
}

fn unparse_token_val(g: &CoreGrammar, tok_name: &str, val: &Val) -> Option<String> {
    let spec = g.tokens.iter().find(|t| t.name == tok_name);
    match val {
        Val::Z(n) if spec.is_some_and(|s| s.pattern.starts_with("0x")) => Some(format!("0x{n:x}")),
        Val::Z(n) => Some(n.to_string()),
        Val::Int(_, n) => {
            if let Some(sp) = spec
                && sp.pattern.starts_with("0x")
            {
                return Some(format!("0x{n:x}"));
            }
            Some(n.to_string())
        }
        Val::Str(s) => {
            if let Some(sp) = spec
                && !crate::lang::grammar_lr::token_matches_spec(sp, s)
            {
                return None;
            }
            Some(s.clone())
        }
        _ => None,
    }
}

/// Join emitted tokens with minimal spaces so adjacent tokens never accidentally glue together
/// during re-scanning (e.g. `ident`+`ident`, `>`+`>` in nested generics if separated, `-`+`-`).
fn join_tokens_safely(toks: &[String]) -> String {
    let mut out = String::new();
    for (i, tok) in toks.iter().enumerate() {
        if i > 0 && !tok.is_empty() {
            out.push(' ');
        }
        out.push_str(tok);
    }
    out
}
