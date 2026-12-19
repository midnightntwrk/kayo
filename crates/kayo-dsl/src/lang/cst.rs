#![forbid(unsafe_code)]
//! Lossless Concrete Syntax Trees (`Cst<T>`), automatic `Span` provenance, and precedence-aware
//! bidirectional `*_unparse` for any [`CoreGrammar`].
//!
//! Powered by the same Van Wyk Context-Aware `LR(1)` engine in [`crate::lang::grammar_lr`],
//! providing two ironclad roundtrip guarantees with ZERO `span: Span` pollution on user ASTs:
//! 1. **Lossless CST roundtrip**: `unparse_cst(parse_cst(src)) == src` byte-for-byte, preserving
//!    all whitespace and comments.
//! 2. **Canonical AST roundtrip**: `parse_str(unparse(ast)) == Some(ast)` with automatic minimal
//!    parenthesization derived directly from the grammar's `precedence { ... }` table.

use std::collections::{BTreeMap, VecDeque};
use std::sync::{Arc, Mutex, OnceLock};

use crate::lang::core_eval::Val;
use crate::lang::core_ir::{
    Assoc, CoreGrammar, CoreGrammarRule, CoreNonTerm, GrammarItem, GrammarRepeat, GrammarRhs,
    IntWidth, TypeExpr,
};
use crate::lang::grammar_lr::{
    CfgAction, CfgTerm, EbnfNtKind, GrammarDigest, LrAction, LrTable, cached_lalr1_table,
    scan_next_token_context_aware, try_skip_grammar_trivia_for_grammar,
};
use crate::lang::syntax_tree::{
    GreenElement, GreenNode, GreenToken, RedNode, SyntaxKind, TriviaItem,
};
use crate::lang::trivia::TriviaKind;

pub use crate::lang::fmt::generic::{
    GenericFmtCoverage, GenericFmtMutantKind, GenericFormatDetailed, expand_grammar_smashed_lines,
    format_grammar_source, format_grammar_source_detailed, format_grammar_source_with_mutant,
    grammar_format_directive_keys, grammar_production_labels, reachable_terminal_pairs,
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

/// Single CST provenance node storing its exact source span and ordered child node IDs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CstSpanNode {
    /// Exact source byte/line/column span of this reduced node.
    pub span: NodeSpan,
    /// Ordered child CST node IDs matching constructor argument / element positions.
    pub children: Vec<u64>,
}

/// Lossless Concrete Syntax Tree paired with its clean AST and node-ID `Span` provenance tree.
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
    /// Root node ID in [`Self::nodes`].
    pub root_id: u64,
    /// Node-ID indexed CST provenance tree (immune to value-equality collisions).
    pub nodes: BTreeMap<u64, CstSpanNode>,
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

fn token_val_for_cst(g: &CoreGrammar, table: &LrTable, tid: usize, text: &str) -> Option<Val> {
    match &table.cfg.terms[tid] {
        CfgTerm::Eof => Some(Val::Unit),
        CfgTerm::Lit(_) => Some(Val::Str(text.to_owned())),
        CfgTerm::Tok(tname) => {
            if let Some(spec) = g.tokens.iter().find(|t| t.name == *tname)
                && matches!(
                    spec.ty,
                    TypeExpr::Int
                        | TypeExpr::U8
                        | TypeExpr::U16
                        | TypeExpr::U32
                        | TypeExpr::U64
                        | TypeExpr::I64
                        | TypeExpr::U256
                )
            {
                return crate::lang::grammar_lr::parse_int_token_for_type(&spec.ty, text);
            }
            Some(Val::Str(text.to_owned()))
        }
    }
}

/// Parse `src` with `g` using the Van Wyk Context-Aware `LR(1)` automaton, returning a lossless
/// [`CstTree`] preserving all trivia and recording exact [`NodeSpan`]s keyed by unique CST node ID.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "context-aware LR(1) shift-reduce CST & node-ID span recorder"
)]
pub fn parse_cst_lr(g: &CoreGrammar, src: &str) -> Option<CstTree> {
    let table = cached_lalr1_table(g);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<(Val, usize, usize, u64)> = Vec::new();
    let mut tokens: Vec<CstToken> = Vec::new();
    let mut nodes: BTreeMap<u64, CstSpanNode> = BTreeMap::new();
    let mut next_id: u64 = 1;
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
                let tok_val = token_val_for_cst(g, &table, lookahead_tid, &lookahead_text)?;
                let id = next_id;
                next_id += 1;
                nodes.insert(
                    id,
                    CstSpanNode {
                        span: NodeSpan::from_bytes(src, tok_start, next_byte_pos),
                        children: Vec::new(),
                    },
                );
                state_stack.push(next_state);
                val_stack.push((tok_val, tok_start, next_byte_pos, id));
                byte_pos = next_byte_pos;
            }
            LrAction::Reduce(prod_idx) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || val_stack.len() < pop_n {
                    return None;
                }
                let start_idx = val_stack.len() - pop_n;
                let children: Vec<(Val, usize, usize, u64)> = val_stack.drain(start_idx..).collect();
                state_stack.truncate(state_stack.len() - pop_n);

                let (span_start, span_end) = if let (Some((_, s, _, _)), Some((_, _, e, _))) =
                    (children.first(), children.last())
                {
                    (*s, *e)
                } else {
                    let p = try_skip_grammar_trivia_for_grammar(g, src, byte_pos).ok()?;
                    (p, p)
                };

                let node_span = NodeSpan::from_bytes(src, span_start, span_end);
                let (reduced, reduced_id) = match &prod.action {
                    CfgAction::Accept => {
                        let (ast, rs, re, root_id) = children.into_iter().next()?;
                        let trailing_trivia = src[byte_pos..].to_owned();
                        let root_span = NodeSpan::from_bytes(src, rs, re);
                        return Some(CstTree {
                            grammar: g.name.clone(),
                            tokens,
                            trailing_trivia,
                            root_span,
                            ast,
                            root_id,
                            nodes,
                            fired_productions,
                        });
                    }
                    CfgAction::OptNone => {
                        let id = next_id;
                        next_id += 1;
                        nodes.insert(
                            id,
                            CstSpanNode {
                                span: node_span,
                                children: Vec::new(),
                            },
                        );
                        (Val::None, id)
                    }
                    CfgAction::OptSome => {
                        let (v, _, _, cid) = children.into_iter().next()?;
                        let id = next_id;
                        next_id += 1;
                        nodes.insert(
                            id,
                            CstSpanNode {
                                span: node_span,
                                children: vec![cid],
                            },
                        );
                        (Val::Some(Box::new(v)), id)
                    }
                    CfgAction::ListEmpty => {
                        let id = next_id;
                        next_id += 1;
                        nodes.insert(
                            id,
                            CstSpanNode {
                                span: node_span,
                                children: Vec::new(),
                            },
                        );
                        (Val::List(Vec::new()), id)
                    }
                    CfgAction::ListSingle => {
                        let (v, _, _, cid) = children.into_iter().next()?;
                        let id = next_id;
                        next_id += 1;
                        nodes.insert(
                            id,
                            CstSpanNode {
                                span: node_span,
                                children: vec![cid],
                            },
                        );
                        (Val::List(vec![v]), id)
                    }
                    CfgAction::ListPush => {
                        let mut it = children.into_iter();
                        let (Val::List(mut xs), _, _, list_id) = it.next()? else {
                            return None;
                        };
                        let (el, _, _, el_id) = it.next()?;
                        xs.push(el);
                        let mut cids = nodes
                            .get(&list_id)
                            .map(|n| n.children.clone())
                            .unwrap_or_default();
                        cids.push(el_id);
                        let id = next_id;
                        next_id += 1;
                        nodes.insert(
                            id,
                            CstSpanNode {
                                span: node_span,
                                children: cids,
                            },
                        );
                        (Val::List(xs), id)
                    }
                    CfgAction::ListSepPush => {
                        let mut it = children.into_iter();
                        let (Val::List(mut xs), _, _, list_id) = it.next()? else {
                            return None;
                        };
                        let _sep = it.next()?;
                        let (el, _, _, el_id) = it.next()?;
                        xs.push(el);
                        let mut cids = nodes
                            .get(&list_id)
                            .map(|n| n.children.clone())
                            .unwrap_or_default();
                        cids.push(el_id);
                        let id = next_id;
                        next_id += 1;
                        nodes.insert(
                            id,
                            CstSpanNode {
                                span: node_span,
                                children: cids,
                            },
                        );
                        (Val::List(xs), id)
                    }
                    CfgAction::PassThrough => {
                        let (v, _, _, cid) = children.into_iter().next()?;
                        (v, cid)
                    }
                    CfgAction::UserRule { rhs, arg_slots } => {
                        let (val, child_ids) = match rhs {
                            GrammarRhs::BracketVar(_) => {
                                let slot = *arg_slots.first()?;
                                let (v, _, _, cid) = children.get(slot)?.clone();
                                let cids = nodes
                                    .get(&cid)
                                    .map(|n| n.children.clone())
                                    .unwrap_or_default();
                                (v, cids)
                            }
                            GrammarRhs::UnitCtor { enum_name, variant } => (
                                Val::Ctor(enum_name.clone(), variant.clone(), Vec::new()),
                                Vec::new(),
                            ),
                            GrammarRhs::Ctor {
                                enum_name, variant, ..
                            } => {
                                let mut args = Vec::with_capacity(arg_slots.len());
                                let mut cids = Vec::with_capacity(arg_slots.len());
                                for &slot in arg_slots {
                                    let c = children.get(slot)?;
                                    args.push(c.0.clone());
                                    cids.push(c.3);
                                }
                                (Val::Ctor(enum_name.clone(), variant.clone(), args), cids)
                            }
                        };
                        fired_productions.push(format!("grammar::{}::{}", g.name, prod.label));
                        let id = next_id;
                        next_id += 1;
                        nodes.insert(
                            id,
                            CstSpanNode {
                                span: node_span,
                                children: child_ids,
                            },
                        );
                        (val, id)
                    }
                };

                let top_state = *state_stack.last()?;
                let next_state = *table.gotos[top_state].get(&prod.lhs)?;
                state_stack.push(next_state);
                val_stack.push((reduced, span_start, span_end, reduced_id));
            }
            LrAction::Accept => {
                let (ast, rs, re, root_id) = val_stack.pop()?;
                let trailing_trivia = src[byte_pos..].to_owned();
                let root_span = NodeSpan::from_bytes(src, rs, re);
                return Some(CstTree {
                    grammar: g.name.clone(),
                    tokens,
                    trailing_trivia,
                    root_span,
                    ast,
                    root_id,
                    nodes,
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

// ============================================================================
// Unified Green/Red CST, Context-Aware CPCT+ Error Recovery &
// Topiary-Style Generic DSL Formatting for Any `CoreGrammar`
// ============================================================================

/// Reserved [`SyntaxKind`] tags for [`CoreGrammar`] lossless Green/Red CSTs.
pub const GRAMMAR_ROOT_KIND: SyntaxKind = SyntaxKind(0);
/// Error-recovery wrapper node kind in [`CoreGrammar`] CSTs.
pub const GRAMMAR_ERROR_KIND: SyntaxKind = SyntaxKind(1);
/// Leaf token kind in [`CoreGrammar`] CSTs.
pub const GRAMMAR_TOKEN_KIND: SyntaxKind = SyntaxKind(2);
/// Synthetic EOF token kind carrying trailing file trivia in [`CoreGrammar`] CSTs.
pub const GRAMMAR_EOF_KIND: SyntaxKind = SyntaxKind(3);
/// Base offset added to CFG nonterminal indices (`4 + nt_idx`).
pub const GRAMMAR_NT_BASE: u16 = 4;

/// A single syntax error and minimal CPCT+ repair recorded during resilient LR parsing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrammarParseDiagnostic {
    /// Source span where the error occurred.
    pub span: NodeSpan,
    /// Human-readable diagnostic message.
    pub message: String,
    /// Human-readable description of the applied CPCT+ repair (`insert ...` / `delete ...`).
    pub repair: String,
}

/// EBNF repetition classification for a CFG production (eliminates impossible boolean combinations).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EbnfListKind {
    /// Regular non-repetition production.
    None,
    /// Unseparated repetition (`X*` / `X+`).
    Many,
    /// Separated repetition (`{E sep}*` / `{E sep}+`) carrying its literal separator.
    Sep(String),
}

/// Precedence operator arity classification for a CFG production.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrecArity {
    /// Not a ranked precedence operator.
    None,
    /// Ranked unary operator (`level > 0`, 1 non-literal operand).
    Unary,
    /// Ranked binary operator (`level > 0`, 2 non-literal operands).
    Binary,
}

/// Production-level metadata attached to each interior `SyntaxKind` (`GRAMMAR_NT_BASE + prod_idx`)
/// produced by [`parse_grammar_cst_resilient`], powering both Option D2 declarative `format { ... }`
/// formatting and generic 5-axis `hillclimb` completeness (`FMT-1`, `FMT-2`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrammarProdMeta {
    /// Nonterminal name owning this production.
    pub nonterm: String,
    /// Stable production label (`Nt::Ctor` or `CfgProd::label`).
    pub label: String,
    /// Optional AST constructor (`Enum::Variant`) produced by this rule.
    pub ctor: Option<String>,
    /// Optional child binding names aligned 1:1 with `GreenNode::children`.
    pub child_bindings: Vec<Option<String>>,
    /// EBNF repetition classification (`None` / `Many` / `Sep(lit)`).
    pub ebnf_list: EbnfListKind,
    /// Ranked operator precedence arity (`None` / `Unary` / `Binary`).
    pub prec_arity: PrecArity,
}

/// Cached production metadata + nonterminal name table shared across parses of the same grammar.
#[derive(Debug, Clone)]
pub(crate) struct CachedProdMeta {
    pub(crate) nonterm_names: Arc<Vec<String>>,
    pub(crate) prod_meta: Arc<Vec<GrammarProdMeta>>,
}

pub(crate) fn cached_prod_meta(g: &CoreGrammar, table: &LrTable) -> Arc<CachedProdMeta> {
    static CACHE: OnceLock<Mutex<BTreeMap<GrammarDigest, Arc<CachedProdMeta>>>> = OnceLock::new();
    let key = GrammarDigest::of(g);
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock()
        && let Some(hit) = guard.get(&key)
    {
        return Arc::clone(hit);
    }
    let prod_meta = build_prod_meta(g, table);
    let nonterm_names = prod_meta.iter().map(|m| m.nonterm.clone()).collect();
    let built = Arc::new(CachedProdMeta {
        nonterm_names: Arc::new(nonterm_names),
        prod_meta: Arc::new(prod_meta),
    });
    if let Ok(mut guard) = cache.lock() {
        if guard.len() > 64 {
            guard.clear();
        }
        guard.insert(key, Arc::clone(&built));
    }
    built
}

/// Output of resilient lossless Green/Red CST parsing for any [`CoreGrammar`]
/// ([`parse_grammar_cst_resilient`]).
#[derive(Debug, Clone)]
pub struct GrammarCstResult {
    /// Unified lossless Green/Red CST root (`root.full_text() == src` unconditionally).
    pub root: Arc<GreenNode>,
    /// Reduced AST value when zero errors occurred (`Some` iff `diagnostics.is_empty()`).
    pub ast: Option<Val>,
    /// Exact diagnostics and CPCT+ repairs encountered during parsing.
    pub diagnostics: Vec<GrammarParseDiagnostic>,
    /// Human-readable nonterminal name lookup indexed by `SyntaxKind.0 - GRAMMAR_NT_BASE`.
    pub nonterm_names: Arc<Vec<String>>,
    /// Rich per-production metadata indexed by `SyntaxKind.0 - GRAMMAR_NT_BASE`.
    pub prod_meta: Arc<Vec<GrammarProdMeta>>,
}

impl GrammarCstResult {
    /// Returns a [`RedNode`] root facade over `self.root`.
    #[must_use]
    pub fn red_root(&self) -> Arc<RedNode> {
        RedNode::new_root(Arc::clone(&self.root))
    }

    /// Returns `true` when parsing succeeded with zero errors.
    #[must_use]
    pub const fn is_ok(&self) -> bool {
        self.diagnostics.is_empty() && self.ast.is_some()
    }

    /// Resolves a [`SyntaxKind`] back to its production metadata (when an interior production node).
    #[must_use]
    pub fn prod_info(&self, kind: SyntaxKind) -> Option<&GrammarProdMeta> {
        if kind.0 < GRAMMAR_NT_BASE {
            return None;
        }
        let idx = usize::from(kind.0 - GRAMMAR_NT_BASE);
        self.prod_meta.get(idx)
    }

    /// Resolves a [`SyntaxKind`] back to a display label.
    #[must_use]
    pub fn kind_name(&self, kind: SyntaxKind) -> String {
        match kind {
            GRAMMAR_ROOT_KIND => "Root".to_owned(),
            GRAMMAR_ERROR_KIND => "Error".to_owned(),
            GRAMMAR_TOKEN_KIND => "Token".to_owned(),
            GRAMMAR_EOF_KIND => "Eof".to_owned(),
            other => {
                let idx = usize::from(other.0.saturating_sub(GRAMMAR_NT_BASE));
                self.nonterm_names
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| format!("NT#{idx}"))
            }
        }
    }
}

/// Splits raw trivia bytes (`whitespace`, `\n`/`\r\n`, `// ...`, `/* ... */`) into Roslyn/Biome
/// [`TriviaItem`]s without losing a single byte.
fn split_raw_trivia_items(raw: &str) -> Vec<TriviaItem> {
    let mut out = Vec::new();
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\n' {
            out.push(TriviaItem {
                kind: TriviaKind::Newline,
                text: "\n".into(),
            });
            i += 1;
        } else if bytes[i] == b'\r' && i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
            out.push(TriviaItem {
                kind: TriviaKind::Newline,
                text: "\r\n".into(),
            });
            i += 2;
        } else if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            let start = i;
            i += 2;
            while i < bytes.len()
                && bytes[i] != b'\n'
                && !(bytes[i] == b'\r' && i + 1 < bytes.len() && bytes[i + 1] == b'\n')
            {
                i += 1;
            }
            out.push(TriviaItem {
                kind: TriviaKind::LineComment,
                text: raw[start..i].into(),
            });
        } else if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start = i;
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2;
            } else {
                i = bytes.len();
            }
            out.push(TriviaItem {
                kind: TriviaKind::BlockComment,
                text: raw[start..i].into(),
            });
        } else {
            let start = i;
            while i < bytes.len()
                && bytes[i] != b'\n'
                && !(bytes[i] == b'\r' && i + 1 < bytes.len() && bytes[i + 1] == b'\n')
                && !(bytes[i] == b'/'
                    && i + 1 < bytes.len()
                    && (bytes[i + 1] == b'/' || bytes[i + 1] == b'*'))
            {
                i += 1;
            }
            out.push(TriviaItem {
                kind: TriviaKind::Whitespace,
                text: raw[start..i].into(),
            });
        }
    }
    out
}

/// Partitions raw inter-token trivia into `(prev_trailing, next_leading)` using the exact Roslyn /
/// Biome ownership rule (trailing up to & including the first `\n`; leading after that `\n`).
fn split_roslyn_gap(gap: &str) -> (Vec<TriviaItem>, Vec<TriviaItem>) {
    let mut trailing = Vec::new();
    let mut leading = Vec::new();
    let mut saw_nl = false;
    for item in split_raw_trivia_items(gap) {
        if saw_nl {
            leading.push(item);
        } else {
            let is_nl = item.is_newline();
            trailing.push(item);
            if is_nl {
                saw_nl = true;
            }
        }
    }
    (trailing, leading)
}

#[derive(Clone, Debug)]
enum CpctOp {
    Insert(usize),
    Delete,
}

type ScanMemo = BTreeMap<(usize, usize), Option<(usize, String, usize, usize)>>;

fn memo_scan(
    g: &CoreGrammar,
    table: &LrTable,
    state: usize,
    src: &str,
    byte_pos: usize,
    memo: &mut ScanMemo,
) -> Option<(usize, String, usize, usize)> {
    if let Some(cached) = memo.get(&(state, byte_pos)) {
        return cached.clone();
    }
    let res = scan_next_token_context_aware(g, table, state, src, byte_pos);
    memo.insert((state, byte_pos), res.clone());
    res
}

/// Bounded Diekmann & Tratt CPCT+ minimal-cost repair search over `(state_stack, byte_pos)` pairs
/// with memoized Tier A context-aware scanning (cost <= 3, expanded nodes <= 500).
#[expect(
    clippy::too_many_lines,
    reason = "bounded Diekmann-Tratt CPCT+ BFS over context-aware (state_stack, byte_pos)"
)]
fn find_cpct_repair(
    g: &CoreGrammar,
    table: &LrTable,
    state_stack: &[usize],
    src: &str,
    byte_pos: usize,
    memo: &mut ScanMemo,
) -> Option<CpctOp> {
    const MAX_COST: usize = 3;
    const MAX_NODES: usize = 500;
    const VALIDATE_SHIFTS: usize = 3;

    #[derive(Clone)]
    struct SearchNode {
        stack: Vec<usize>,
        pos: usize,
        cost: usize,
        first_op: Option<CpctOp>,
    }

    fn can_shift_n(
        g: &CoreGrammar,
        table: &LrTable,
        mut stack: Vec<usize>,
        src: &str,
        mut pos: usize,
        shifts_needed: usize,
        memo: &mut ScanMemo,
    ) -> bool {
        let mut shifts = 0usize;
        let mut steps = 0usize;
        while shifts < shifts_needed && steps < 64 {
            steps += 1;
            let Some(&state) = stack.last() else {
                return false;
            };
            let Some((tid, _, _, next_pos)) = memo_scan(g, table, state, src, pos, memo) else {
                return false;
            };
            match table.actions[state].get(&tid).copied() {
                Some(LrAction::Accept) => return true,
                Some(LrAction::Shift(ns)) => {
                    stack.push(ns);
                    pos = next_pos;
                    shifts += 1;
                }
                Some(LrAction::Reduce(pidx)) => {
                    let prod = &table.cfg.prods[pidx];
                    let pop_n = prod.rhs.len();
                    if stack.len() <= pop_n {
                        return false;
                    }
                    stack.truncate(stack.len() - pop_n);
                    let top = *stack.last().unwrap_or(&0);
                    if matches!(prod.action, CfgAction::Accept) {
                        return true;
                    }
                    let Some(&ns) = table.gotos[top].get(&prod.lhs) else {
                        return false;
                    };
                    stack.push(ns);
                }
                Some(LrAction::NonAssocError) | None => return false,
            }
        }
        shifts >= shifts_needed
    }

    let mut queue = VecDeque::new();
    queue.push_back(SearchNode {
        stack: state_stack.to_vec(),
        pos: byte_pos,
        cost: 0,
        first_op: None,
    });
    let mut expanded = 0usize;

    while let Some(node) = queue.pop_front() {
        if expanded >= MAX_NODES {
            break;
        }
        expanded += 1;
        if node.cost > 0
            && can_shift_n(g, table, node.stack.clone(), src, node.pos, VALIDATE_SHIFTS, memo)
        {
            return node.first_op;
        }
        if node.cost >= MAX_COST {
            continue;
        }
        let Some(&state) = node.stack.last() else {
            continue;
        };

        // 1. Try inserting any valid terminal accepted in `state`.
        for (&tid, &action) in &table.actions[state] {
            if matches!(table.cfg.terms[tid], CfgTerm::Eof) {
                continue;
            }
            let mut next_stack = node.stack.clone();
            let ok = match action {
                LrAction::Shift(ns) => {
                    next_stack.push(ns);
                    true
                }
                LrAction::Reduce(pidx) => {
                    let prod = &table.cfg.prods[pidx];
                    let pop_n = prod.rhs.len();
                    if next_stack.len() > pop_n {
                        next_stack.truncate(next_stack.len() - pop_n);
                        let top = *next_stack.last().unwrap_or(&0);
                        if let Some(&ns) = table.gotos[top].get(&prod.lhs) {
                            next_stack.push(ns);
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                LrAction::Accept | LrAction::NonAssocError => false,
            };
            if ok {
                queue.push_back(SearchNode {
                    stack: next_stack,
                    pos: node.pos,
                    cost: node.cost + 1,
                    first_op: node.first_op.clone().or(Some(CpctOp::Insert(tid))),
                });
            }
        }

        // 2. Try deleting the next token/character at `node.pos`.
        if let Some((_, _, _, next_pos)) = memo_scan(g, table, state, src, node.pos, memo)
            && next_pos > node.pos
        {
            queue.push_back(SearchNode {
                stack: node.stack.clone(),
                pos: next_pos,
                cost: node.cost + 1,
                first_op: node.first_op.clone().or(Some(CpctOp::Delete)),
            });
        }
    }
    None
}

fn reduce_cfg_action_val(action: &CfgAction, children: Vec<Val>) -> Option<Val> {
    match action {
        CfgAction::Accept | CfgAction::PassThrough => children.into_iter().next(),
        CfgAction::OptNone => Some(Val::None),
        CfgAction::OptSome => Some(Val::Some(Box::new(children.into_iter().next()?))),
        CfgAction::ListEmpty => Some(Val::List(Vec::new())),
        CfgAction::ListSingle => Some(Val::List(vec![children.into_iter().next()?])),
        CfgAction::ListPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            xs.push(it.next()?);
            Some(Val::List(xs))
        }
        CfgAction::ListSepPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            let _sep = it.next()?;
            xs.push(it.next()?);
            Some(Val::List(xs))
        }
        CfgAction::UserRule { rhs, arg_slots } => match rhs {
            GrammarRhs::BracketVar(_) => children.get(*arg_slots.first()?).cloned(),
            GrammarRhs::UnitCtor { enum_name, variant } => {
                Some(Val::Ctor(enum_name.clone(), variant.clone(), Vec::new()))
            }
            GrammarRhs::Ctor {
                enum_name, variant, ..
            } => {
                let mut args = Vec::with_capacity(arg_slots.len());
                for &slot in arg_slots {
                    args.push(children.get(slot)?.clone());
                }
                Some(Val::Ctor(enum_name.clone(), variant.clone(), args))
            }
        },
    }
}

/// Parses `src` with `g` into the unified lossless Green/Red CST ([`GreenNode`]) with automatic
/// context-aware CPCT+ error recovery over `(lr_state, byte_offset)` pairs.
///
/// Guarantees `result.root.full_text() == src` unconditionally — even on broken/partial inputs.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "shift-reduce Green CST builder with bounded context-aware CPCT+ error recovery"
)]
pub fn parse_grammar_cst_resilient(g: &CoreGrammar, src: &str) -> GrammarCstResult {
    let table = cached_lalr1_table(g);
    let cached_meta = cached_prod_meta(g, &table);
    let prod_meta = Arc::clone(&cached_meta.prod_meta);
    let nonterm_names = Arc::clone(&cached_meta.nonterm_names);

    // Fast path on valid input: run exact LR(1) shift-reduce building interior `GreenNode`s AND
    // reducing `Val` AST in a SINGLE pass (zero second `parse_cst_lr` pass!).
    let mut state_stack: Vec<usize> = vec![0];
    let mut green_stack: Vec<GreenElement> = Vec::new();
    let mut val_stack: Option<Vec<Val>> = Some(Vec::new());
    let mut diagnostics: Vec<GrammarParseDiagnostic> = Vec::new();
    let mut memo: ScanMemo = BTreeMap::new();
    let mut byte_pos = 0usize;
    let mut pending_leading: Vec<TriviaItem> = Vec::new();
    let mut shifted_any = false;
    let mut steps = 0usize;
    let max_steps = src.len().saturating_mul(16).max(256);

    while steps < max_steps {
        steps += 1;
        let state = *state_stack.last().unwrap_or(&0);
        let scanned = memo_scan(g, &table, state, src, byte_pos, &mut memo);

        let action = scanned
            .as_ref()
            .and_then(|(tid, _, _, _)| table.actions[state].get(tid).copied());

        match (scanned, action) {
            (Some((tid, text, tok_start, next_pos)), Some(LrAction::Shift(next_state))) => {
                let gap = src.get(byte_pos..tok_start).unwrap_or("");
                if shifted_any {
                    let (prev_trail, next_lead) = split_roslyn_gap(gap);
                    attach_trailing_to_last_green(&mut green_stack, prev_trail);
                    pending_leading.extend(next_lead);
                } else {
                    pending_leading.extend(split_raw_trivia_items(gap));
                }
                if let Some(vs) = &mut val_stack {
                    if let Some(v) = token_val_for_cst(g, &table, tid, &text) {
                        vs.push(v);
                    } else {
                        val_stack = None;
                    }
                }
                let leading = std::mem::take(&mut pending_leading);
                let gtok = Arc::new(GreenToken::new(
                    GRAMMAR_TOKEN_KIND,
                    leading,
                    text,
                    Vec::new(),
                ));
                green_stack.push(GreenElement::Token(gtok));
                state_stack.push(next_state);
                byte_pos = next_pos;
                shifted_any = true;
            }
            (_, Some(LrAction::Reduce(prod_idx))) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || green_stack.len() < pop_n {
                    break;
                }
                let start_idx = green_stack.len() - pop_n;
                let children: Vec<GreenElement> = green_stack.drain(start_idx..).collect();
                state_stack.truncate(state_stack.len() - pop_n);
                let reduced_val = if let Some(vs) = &mut val_stack {
                    if vs.len() >= pop_n {
                        let vstart = vs.len() - pop_n;
                        let popped: Vec<Val> = vs.drain(vstart..).collect();
                        reduce_cfg_action_val(&prod.action, popped)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if reduced_val.is_none() {
                    val_stack = None;
                }
                if matches!(prod.action, CfgAction::Accept) {
                    let tail_gap = src.get(byte_pos..).unwrap_or("");
                    let mut root_children = children;
                    if !tail_gap.is_empty() {
                        if shifted_any {
                            let (prev_trail, eof_lead) = split_roslyn_gap(tail_gap);
                            attach_trailing_to_last_green(&mut root_children, prev_trail);
                            root_children.push(GreenElement::Token(Arc::new(GreenToken::new(
                                GRAMMAR_EOF_KIND,
                                eof_lead,
                                "",
                                Vec::new(),
                            ))));
                        } else {
                            root_children.push(GreenElement::Token(Arc::new(GreenToken::new(
                                GRAMMAR_EOF_KIND,
                                split_raw_trivia_items(tail_gap),
                                "",
                                Vec::new(),
                            ))));
                        }
                    }
                    let root = Arc::new(GreenNode::new(GRAMMAR_ROOT_KIND, root_children));
                    let ast = if diagnostics.is_empty() {
                        reduced_val
                    } else {
                        None
                    };
                    return GrammarCstResult {
                        root,
                        ast,
                        diagnostics,
                        nonterm_names,
                        prod_meta,
                    };
                }
                let prod_kind = SyntaxKind(
                    GRAMMAR_NT_BASE.saturating_add(u16::try_from(prod_idx).unwrap_or(0)),
                );
                let node = Arc::new(GreenNode::new(prod_kind, children));
                let top = *state_stack.last().unwrap_or(&0);
                let Some(&next_state) = table.gotos[top].get(&prod.lhs) else {
                    green_stack.push(GreenElement::Node(node));
                    break;
                };
                state_stack.push(next_state);
                green_stack.push(GreenElement::Node(node));
                if let (Some(vs), Some(v)) = (&mut val_stack, reduced_val) {
                    vs.push(v);
                }
            }
            (_, Some(LrAction::Accept)) => {
                let tail_gap = src.get(byte_pos..).unwrap_or("");
                if !tail_gap.is_empty() {
                    if shifted_any {
                        let (prev_trail, eof_lead) = split_roslyn_gap(tail_gap);
                        attach_trailing_to_last_green(&mut green_stack, prev_trail);
                        green_stack.push(GreenElement::Token(Arc::new(GreenToken::new(
                            GRAMMAR_EOF_KIND,
                            eof_lead,
                            "",
                            Vec::new(),
                        ))));
                    } else {
                        green_stack.push(GreenElement::Token(Arc::new(GreenToken::new(
                            GRAMMAR_EOF_KIND,
                            split_raw_trivia_items(tail_gap),
                            "",
                            Vec::new(),
                        ))));
                    }
                }
                let root = Arc::new(GreenNode::new(GRAMMAR_ROOT_KIND, green_stack));
                let ast = if diagnostics.is_empty() {
                    val_stack.and_then(|mut vs| vs.pop())
                } else {
                    None
                };
                return GrammarCstResult {
                    root,
                    ast,
                    diagnostics,
                    nonterm_names,
                    prod_meta,
                };
            }
            (scanned_opt, _) => {
                val_stack = None;
                // Syntax error! Run bounded context-aware CPCT+ repair.
                let expected: Vec<String> = table.actions[state]
                    .keys()
                    .take(4)
                    .map(|&tid| table.cfg.terms[tid].display())
                    .collect();
                let err_span = match &scanned_opt {
                    Some((_, _, s, e)) => NodeSpan::from_bytes(src, *s, *e),
                    None => NodeSpan::from_bytes(src, byte_pos, (byte_pos + 1).min(src.len())),
                };
                let found_desc = match &scanned_opt {
                    Some((_, txt, _, _)) if !txt.is_empty() => format!("`{txt}`"),
                    _ => "end of input".to_owned(),
                };

                if let Some(op) = find_cpct_repair(g, &table, &state_stack, src, byte_pos, &mut memo)
                {
                    match op {
                        CpctOp::Insert(tid) => {
                            let repair_label = format!("insert {}", table.cfg.terms[tid].display());
                            diagnostics.push(GrammarParseDiagnostic {
                                span: err_span,
                                message: format!(
                                    "unexpected {found_desc}; expected one of {}",
                                    expected.join(", ")
                                ),
                                repair: repair_label,
                            });
                            if let Some(LrAction::Shift(ns)) = table.actions[state].get(&tid).copied()
                            {
                                // Synthetic zero-width ghost error node (preserves exact source bytes!).
                                let ghost = Arc::new(GreenNode::new(GRAMMAR_ERROR_KIND, Vec::new()));
                                green_stack.push(GreenElement::Node(ghost));
                                state_stack.push(ns);
                                continue;
                            }
                        }
                        CpctOp::Delete => {
                            if let Some((_, txt, tok_start, next_pos)) = scanned_opt
                                && next_pos > byte_pos
                            {
                                diagnostics.push(GrammarParseDiagnostic {
                                    span: err_span,
                                    message: format!(
                                        "unexpected {found_desc}; expected one of {}",
                                        expected.join(", ")
                                    ),
                                    repair: format!("delete `{txt}`"),
                                });
                                let bad_slice = src.get(byte_pos..next_pos).unwrap_or("");
                                let err_tok = Arc::new(GreenToken::new(
                                    GRAMMAR_ERROR_KIND,
                                    std::mem::take(&mut pending_leading),
                                    bad_slice,
                                    Vec::new(),
                                ));
                                green_stack.push(GreenElement::Node(Arc::new(GreenNode::new(
                                    GRAMMAR_ERROR_KIND,
                                    vec![GreenElement::Token(err_tok)],
                                ))));
                                byte_pos = next_pos;
                                let _ = tok_start;
                                shifted_any = true;
                                continue;
                            }
                        }
                    }
                }

                // Fallback panic-mode slice so every remaining byte is still losslessly preserved.
                diagnostics.push(GrammarParseDiagnostic {
                    span: err_span,
                    message: format!(
                        "unexpected {found_desc}; expected one of {}",
                        expected.join(", ")
                    ),
                    repair: "skip remaining unparseable tokens".to_owned(),
                });
                break;
            }
        }
    }

    // Preserve any unconsumed tail bytes inside a lossless Error node so `root.full_text() == src`.
    if byte_pos < src.len() {
        let rest = src.get(byte_pos..).unwrap_or("");
        let tail_tok = Arc::new(GreenToken::new(
            GRAMMAR_ERROR_KIND,
            std::mem::take(&mut pending_leading),
            rest,
            Vec::new(),
        ));
        green_stack.push(GreenElement::Node(Arc::new(GreenNode::new(
            GRAMMAR_ERROR_KIND,
            vec![GreenElement::Token(tail_tok)],
        ))));
    } else if !pending_leading.is_empty() {
        green_stack.push(GreenElement::Token(Arc::new(GreenToken::new(
            GRAMMAR_EOF_KIND,
            pending_leading,
            "",
            Vec::new(),
        ))));
    }

    GrammarCstResult {
        root: Arc::new(GreenNode::new(GRAMMAR_ROOT_KIND, green_stack)),
        ast: None,
        diagnostics,
        nonterm_names,
        prod_meta,
    }
}

fn build_prod_meta(g: &CoreGrammar, table: &LrTable) -> Vec<GrammarProdMeta> {
    let mut out = Vec::with_capacity(table.cfg.prods.len());
    for prod in &table.cfg.prods {
        let nt = &table.cfg.nonterms[prod.lhs];
        let ebnf_list = match nt.ebnf_kind {
            EbnfNtKind::Sep0(sep1_nt) => {
                let lit = match table.cfg.nonterms.get(sep1_nt).map(|n| n.ebnf_kind) {
                    Some(EbnfNtKind::Sep1(_, sep_tid)) => match &table.cfg.terms[sep_tid] {
                        CfgTerm::Lit(s) => s.clone(),
                        _ => ",".to_owned(),
                    },
                    _ => ",".to_owned(),
                };
                EbnfListKind::Sep(lit)
            }
            EbnfNtKind::Sep1(_, sep_tid) => {
                let lit = match &table.cfg.terms[sep_tid] {
                    CfgTerm::Lit(s) => s.clone(),
                    _ => ",".to_owned(),
                };
                EbnfListKind::Sep(lit)
            }
            EbnfNtKind::Many0(_) | EbnfNtKind::Many1(_) => EbnfListKind::Many,
            _ => EbnfListKind::None,
        };
        let ctor = match &prod.action {
            CfgAction::UserRule {
                rhs:
                    GrammarRhs::Ctor {
                        enum_name, variant, ..
                    }
                    | GrammarRhs::UnitCtor { enum_name, variant },
                ..
            } => Some(format!("{enum_name}::{variant}")),
            _ => None,
        };
        let child_bindings = match &prod.action {
            CfgAction::UserRule { rhs, .. } => {
                find_rule_child_bindings(g, &nt.name, rhs, prod.rhs.len())
            }
            _ => vec![None; prod.rhs.len()],
        };
        let non_lit_count = prod
            .rhs
            .iter()
            .filter(|sym| match sym {
                crate::lang::grammar_lr::CfgSym::Term(tid) => {
                    !matches!(table.cfg.terms[*tid], CfgTerm::Lit(_))
                }
                crate::lang::grammar_lr::CfgSym::NonTerm(_) => true,
            })
            .count();
        let lit_count = prod.rhs.len().saturating_sub(non_lit_count);
        let prec_arity = if prod.level > 0 && lit_count >= 1 {
            if non_lit_count == 1 {
                PrecArity::Unary
            } else if non_lit_count == 2 {
                PrecArity::Binary
            } else {
                PrecArity::None
            }
        } else {
            PrecArity::None
        };

        out.push(GrammarProdMeta {
            nonterm: nt.name.clone(),
            label: ctor.clone().unwrap_or_else(|| prod.label.clone()),
            ctor,
            child_bindings,
            ebnf_list,
            prec_arity,
        });
    }
    out
}

fn find_rule_child_bindings(
    g: &CoreGrammar,
    nt_name: &str,
    rhs: &GrammarRhs,
    rhs_len: usize,
) -> Vec<Option<String>> {
    let matching_rule = g
        .nonterms
        .iter()
        .find(|nt| nt.name == nt_name)
        .and_then(|nt| {
            nt.rules
                .iter()
                .find(|r| &r.rhs == rhs && r.items.len() == rhs_len)
        })
        .or_else(|| {
            g.rules
                .iter()
                .find(|r| &r.rhs == rhs && r.items.len() == rhs_len)
        });
    let Some(rule) = matching_rule else {
        return vec![None; rhs_len];
    };
    rule.items
        .iter()
        .map(|it| match it {
            GrammarItem::Lit(_) => None,
            GrammarItem::TokCap { var, .. }
            | GrammarItem::NonTerm(var)
            | GrammarItem::TypedNonTerm { var, .. }
            | GrammarItem::ByteRead { var, .. } => Some(var.clone()),
            GrammarItem::TokVariant { vars, .. } => vars.first().cloned(),
        })
        .collect()
}

fn attach_trailing_to_last_green(stack: &mut [GreenElement], trailing: Vec<TriviaItem>) {
    fn attach_last_in_node(node: &mut GreenNode, trailing: Vec<TriviaItem>) -> bool {
        for el in node.children.iter_mut().rev() {
            match el {
                GreenElement::Token(tok_arc) => {
                    if !tok_arc.text.is_empty() {
                        let tok = Arc::make_mut(tok_arc);
                        let add_len: usize = trailing.iter().map(|t| t.text.len()).sum();
                        tok.trailing.extend(trailing);
                        tok.text_len += add_len;
                        node.text_len += add_len;
                        return true;
                    }
                }
                GreenElement::Node(child_arc) => {
                    let before = child_arc.text_len;
                    let child = Arc::make_mut(child_arc);
                    if attach_last_in_node(child, trailing.clone()) {
                        let added = child.text_len - before;
                        node.text_len += added;
                        return true;
                    }
                }
            }
        }
        false
    }
    if trailing.is_empty() {
        return;
    }
    for el in stack.iter_mut().rev() {
        match el {
            GreenElement::Token(tok_arc) => {
                if !tok_arc.text.is_empty() {
                    let tok = Arc::make_mut(tok_arc);
                    let add_len: usize = trailing.iter().map(|t| t.text.len()).sum();
                    tok.trailing.extend(trailing);
                    tok.text_len += add_len;
                    return;
                }
            }
            GreenElement::Node(node_arc) => {
                let node = Arc::make_mut(node_arc);
                if attach_last_in_node(node, trailing.clone()) {
                    return;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;

    fn sample_arith_grammar() -> CoreGrammar {
        let spec = r#"
enum Expr { Lit(Int), Add(Expr, Expr), Mul(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    #[skip] BlockComment = "/\\*([^*]|\\*+[^*/])*\\*+/",
    Num: Int = "[0-9]+",
}
grammar Arith: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
    a "*" b <-> Expr::Mul(a, b);
    "(" e ")" <-> e;
    precedence {
        left Expr::Mul;
        left Expr::Add;
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate arith grammar");
        core.into_data()
            .grammars
            .into_iter()
            .next()
            .expect("Arith grammar")
    }

    #[test]
    fn grammar_resilient_cst_is_lossless_recovers_with_cpct_and_formats_generically() {
        let g = sample_arith_grammar();
        // 1. Valid input with comments & messy spacing: lossless CST + generic formatting!
        let messy = "/* header */ 1   +  (2  *   3) // trailing\n";
        let ok = parse_grammar_cst_resilient(&g, messy);
        assert!(ok.is_ok(), "diagnostics: {:?}", ok.diagnostics);
        assert_eq!(ok.root.full_text(), messy, "valid CST must be 100% lossless");

        let formatted = format_grammar_source(&g, messy).expect("generic format");
        assert!(formatted.contains("1 + (2 * 3)"), "got: {formatted}");
        assert!(formatted.contains("/* header */"), "got: {formatted}");
        assert!(formatted.contains("// trailing"), "got: {formatted}");

        // 2. Broken input (`1 + + 2`): CPCT+ recovers cleanly and preserves every byte losslessly!
        let broken = "1 + + 2\n";
        let rec = parse_grammar_cst_resilient(&g, broken);
        assert!(!rec.is_ok(), "broken input must emit CPCT+ diagnostic");
        assert_eq!(
            rec.root.full_text(),
            broken,
            "error-recovered CST must preserve 100% of original bytes"
        );
        assert!(
            rec.diagnostics.iter().any(|d| d.repair.contains("delete") || d.repair.contains("insert")),
            "expected CPCT+ repair: {:?}",
            rec.diagnostics
        );
    }

    #[test]
    fn format_block_validates_kore_grammar_and_isolates_world1_digest() {
        let base_spec = r#"
enum KoreDef { Def(Str, List<KoreSentence>) }
enum KoreSentence {
    Import(Str),
    Sort(Str),
    Axiom(Str, List<Str>, List<Str>),
}
tokens KoreLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
    StrLit: Str = "\"[^\"]*\"",
}
grammar Kore: KoreLex <-> KoreDef {
    KoreDef {
        "module" Ident(name) sentences:KoreSentence* "endmodule" <-> KoreDef::Def(name, sentences);
    }
    KoreSentence {
        "import" Ident(m) <-> KoreSentence::Import(m);
        "sort" Ident(s) <-> KoreSentence::Sort(s);
        "axiom" "{" Ident(r) "}" "(" args:{Ident ","}* ")" "[" attrs:{StrLit ","}* "]" <-> KoreSentence::Axiom(r, args, attrs);
    }
"#;
        let without_fmt = format!("{base_spec}}}\n");
        let with_fmt = format!(
            "{base_spec}
    format {{
        blank_line KoreDef::Def.sentences;
        group KoreSentence::Import, KoreSentence::Sort;
        tight_before \",\", \"{{\", \"(\";
        tight_inside \"{{\" \"}}\";
        tight_inside \"[\" \"]\";
    }}
}}
"
        );

        let core_no_fmt = elaborate_spec(&without_fmt).expect("elaborate without format");
        let core_with_fmt = elaborate_spec(&with_fmt).expect("elaborate with format");
        let g_no_fmt = &core_no_fmt.grammars[0];
        let g_with_fmt = &core_with_fmt.grammars[0];

        // World-1 isolation: `format { ... }` MUST NOT change `canon_core_grammar` or `world1_digest`!
        assert_eq!(
            crate::lang::core_hash::canon_core_grammar(g_no_fmt),
            crate::lang::core_hash::canon_core_grammar(g_with_fmt),
            "format block must be strictly World-2 isolated from canon_core_grammar"
        );
        assert_eq!(
            crate::lang::core_hash::canon_core_world1(&core_no_fmt),
            crate::lang::core_hash::canon_core_world1(&core_with_fmt),
            "format block must not perturb world1_digest"
        );
        assert_ne!(
            g_no_fmt.fmt_policy_blake3(),
            g_with_fmt.fmt_policy_blake3(),
            "World-2 fmt_policy_blake3 must change when format block changes"
        );

        let messy = "module  M  import  A  import  B  sort  S  axiom { R } ( x , y ) [ \"a\" , \"b\" ]  endmodule\n";
        let det = format_grammar_source_detailed(g_with_fmt, messy).expect("format KORE");
        assert!(det.formatted.contains("import A\nimport B\n\nsort S\n"), "{}", det.formatted);
        assert!(det.formatted.contains("axiom{R}(x, y) [\"a\", \"b\"]"), "{}", det.formatted);
        assert!(
            det.coverage.prods_hit.contains("KoreSentence::Axiom"),
            "{:?}",
            det.coverage.prods_hit
        );

        // Static validation: invalid constructor / field in `format { ... }` must be refused!
        let bad_fmt = format!(
            "{base_spec}
    format {{
        blank_line KoreDef::DoesNotExist.sentences;
    }}
}}
"
        );
        let err = elaborate_spec(&bad_fmt).expect_err("unknown format target must fail");
        assert!(
            err.to_string().contains("invalid-format-target")
                || err.to_string().contains("unknown constructor"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn format_block_validates_brace_free_ml_grammar() {
        let ml_spec = r#"
enum MlMod { Mod(List<MlDecl>) }
enum MlDecl { Val(Str, MlExpr) }
enum MlExpr {
    Var(Str),
    Int(Int),
    Add(MlExpr, MlExpr),
    Let(Str, MlExpr, MlExpr),
    If(MlExpr, MlExpr, MlExpr),
}
tokens MlLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
grammar MiniML: MlLex <-> MlMod {
    MlMod {
        decls:MlDecl* <-> MlMod::Mod(decls);
    }
    MlDecl {
        "val" Ident(n) "=" body:MlExpr ";" <-> MlDecl::Val(n, body);
    }
    MlExpr {
        Num(n) <-> MlExpr::Int(n);
        Ident(x) <-> MlExpr::Var(x);
        a "+" b <-> MlExpr::Add(a, b);
        "let" Ident(x) "=" val:MlExpr "in" body:MlExpr <-> MlExpr::Let(x, val, body);
        "if" c:MlExpr "then" then_br:MlExpr "else" else_br:MlExpr <-> MlExpr::If(c, then_br, else_br);
        precedence {
            left MlExpr::Add;
            right MlExpr::Let, MlExpr::If;
        }
    }
    format {
        blank_line MlMod::Mod.decls;
        indent MlExpr::Let.body, MlExpr::If.then_br, MlExpr::If.else_br;
        tight_before ";";
    }
}
"#;
        let core = elaborate_spec(ml_spec).expect("elaborate MiniML");
        let g = &core.grammars[0];
        let messy = "val  f  =  let  x  =  1  in  if  x  then  x  +  1  else  2 ;  val  g  =  3 ;\n";
        let out = format_grammar_source(g, messy).expect("format MiniML");
        assert!(
            out.contains("let x = 1 in\n    if x then\n        x + 1\n    else\n        2"),
            "expected indented brace-free ML layout, got:\n{out}"
        );
        assert!(out.contains(";\n\nval g = 3;\n"), "expected blank line between decls:\n{out}");
        assert!(
            !reachable_terminal_pairs(g).is_empty(),
            "LR(1) reachable terminal pairs must be populated"
        );
    }

    #[test]
    fn format_block_dogfoods_self_hosted_syntax_kayo_with_differential_parity() {
        let spec_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/spec/kayo.toml");
        let core = crate::lang::elaborate_project_or_path(&spec_path)
            .expect("elaborate self-hosted kayo-lang spec with format block");
        let g = core
            .grammars
            .iter()
            .find(|g| g.name == "KayoLang")
            .expect("KayoLang grammar");
        assert!(
            g.format.is_some(),
            "syntax.kayo must carry co-located format block"
        );

        let samples = [
            "import alpha::{a, b};\nimport beta::{c};\n\nfn add(x: U8, y: U8) -> U8 {\n    x + y\n}\n",
            "fn demo(x: U8) -> U8 {\n    let f = |a| a + 1;\n    f(x)\n}\n",
            "struct Pair {\n    a: U8,\n    b: Option<List<U8>>,\n}\n\nfn make(x: U8) -> Pair {\n    let mask = 0xFF;\n    new Pair { a: x, b: None }\n}\n",
            "enum Color {\n    Red,\n    Rgb(U8, U8, U8),\n}\n\nfn score(c: Color) -> U8 {\n    match c {\n        Color::Red => 1,\n        Color::Rgb(r, g, b) => r + g + b,\n    }\n}\n",
        ];
        for src in samples {
            let rust_fmt = crate::lang::fmt::format_source(src).expect("rust kayo fmt");
            let generic_fmt = format_grammar_source(g, src).expect("generic KayoLang fmt");
            assert_eq!(
                generic_fmt, rust_fmt,
                "generic KayoLang formatter diverged from rust kayo fmt on:\n{src}"
            );
        }
    }
}
