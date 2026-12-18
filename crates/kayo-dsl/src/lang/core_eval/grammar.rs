#![forbid(unsafe_code)]
//! Embedded `grammar` LALR(1) parsing, fallback parser, and syntax highlighting for `core_eval`.

use super::{Val, World};
use crate::lang::core_ir::{Assoc, GrammarItem, GrammarRhs, TypeExpr};
use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule, CoreTokenSpec, IntWidth};
use crate::lang::grammar_lr::{
    CfgAction, CfgTerm, LrAction, LrTable, cached_lalr1_table, format_rule_label,
    lex_grammar_source, scan_next_token_context_aware,
};
use std::sync::Arc;

pub(super) fn grammar_parse_str(g: &CoreGrammar, src: &str, w: &World<'_>) -> Val {
    let parsed = if let Some(mname) = g.scanner_machine() {
        super::grammar_ddg::parse_scanner_grammar_str(g, mname, src, w)
    } else if g.is_data_dependent() {
        super::grammar_ddg::parse_ddg_str(g, src, w)
    } else if g.is_multi_nonterm() {
        parse_str_lr_context_aware(g, src, w)
    } else {
        let lexed: Vec<String> = lex_grammar_source(g, src);
        let refs: Vec<&str> = lexed.iter().map(String::as_str).collect();
        parse_tokens(g, &refs, w)
    };
    parsed.map_or(Val::None, |v| Val::Some(Box::new(v)))
}

pub(super) fn grammar_parse(g: &CoreGrammar, toks: &[Val], w: &World<'_>) -> Val {
    if g.scanner_machine().is_some() {
        let parsed = super::grammar_ddg::parse_val_tokens_lr(g, toks, w);
        return parsed.map_or(Val::None, |v| Val::Some(Box::new(v)));
    }
    let strs: Option<Vec<&str>> = toks
        .iter()
        .map(|v| match v {
            Val::Str(s) => Some(s.as_str()),
            _ => None,
        })
        .collect();
    let Some(strs) = strs else {
        return Val::None;
    };
    let parsed = if g.is_multi_nonterm() {
        parse_tokens_lr(g, &strs, w)
    } else {
        parse_tokens(g, &strs, w)
    };
    parsed.map_or(Val::None, |v| Val::Some(Box::new(v)))
}

pub(super) fn get_or_build_lr_table(g: &CoreGrammar, w: &World<'_>) -> Arc<LrTable> {
    if let Some(existing) = w.lr_tables.borrow().get(&g.name) {
        return Arc::clone(existing);
    }
    let table = cached_lalr1_table(g);
    w.lr_tables
        .borrow_mut()
        .insert(g.name.clone(), Arc::clone(&table));
    table
}

pub(super) fn classify_lr_token(
    g: &CoreGrammar,
    table: &LrTable,
    state: usize,
    tok: &str,
) -> Option<(usize, Val)> {
    let state_acts = &table.actions[state];
    // 1. Prefer exact literal terminal when active in the current LR state.
    if let Some(&tid) = table.cfg.lit_to_term.get(tok)
        && state_acts.contains_key(&tid)
    {
        return Some((tid, Val::Str(tok.to_owned())));
    }
    // 2. Try declared lexical tokens in declaration order (contextual keywords allowed when
    //    their literal terminal is NOT active in the current LR state!).
    let lit_exists = table.cfg.lit_to_term.contains_key(tok);
    for spec in &g.tokens {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        if !state_acts.contains_key(&tid) {
            continue;
        }
        if let Some(val) = match_token_spec_contextual(
            spec,
            tok,
            lit_exists && state_acts.contains_key(&table.cfg.lit_to_term[tok]),
        ) {
            return Some((tid, val));
        }
    }
    None
}

pub(super) fn match_token_spec_contextual(
    spec: &CoreTokenSpec,
    tok: &str,
    block_ident_lit: bool,
) -> Option<Val> {
    if spec.pattern.starts_with("//") {
        return tok.starts_with("//").then(|| Val::Str(tok.to_owned()));
    }
    if spec.pattern.starts_with('"') {
        return (tok.len() >= 2 && tok.starts_with('"') && tok.ends_with('"'))
            .then(|| Val::Str(tok.to_owned()));
    }
    if spec.pattern.starts_with("0x") {
        let hex = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X"))?;
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit() || b == b'_') {
            return None;
        }
        if matches!(spec.ty, TypeExpr::Str) {
            return Some(Val::Str(tok.to_owned()));
        }
        let clean: String = hex.chars().filter(|&c| c != '_').collect();
        if spec.ty == TypeExpr::Int {
            return kayo_native_rt::KayoInt::from_str_radix(&clean, 16).map(Val::Z);
        }
        let n = i128::from_str_radix(&clean, 16).ok()?;
        return Some(Val::Int(IntWidth::from_type(&spec.ty), n));
    }
    match spec.ty {
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => {
            if tok.is_empty()
                || !tok.bytes().next().is_some_and(|b| b.is_ascii_digit())
                || !tok.bytes().all(|b| b.is_ascii_digit() || b == b'_')
            {
                return None;
            }
            let clean: String = tok.chars().filter(|&c| c != '_').collect();
            if spec.ty == TypeExpr::Int {
                return clean.parse().ok().map(Val::Z);
            }
            let raw = super::super::u256::KayoU256::from_str_radix(&clean, 10)?;
            Some(super::stdlib::coerce_type(&spec.ty, Val::U256(raw)))
        }
        _ => {
            if block_ident_lit {
                return None;
            }
            let mut bs = tok.bytes();
            let first = bs.next()?;
            if !(first.is_ascii_alphabetic() || first == b'_')
                || !bs.all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return None;
            }
            Some(Val::Str(tok.to_owned()))
        }
    }
}

fn token_val_for_term(g: &CoreGrammar, table: &LrTable, tid: usize, text: &str) -> Val {
    match &table.cfg.terms[tid] {
        CfgTerm::Eof => Val::Unit,
        CfgTerm::Lit(_) => Val::Str(text.to_owned()),
        CfgTerm::Tok(tname) => {
            if let Some(spec) = g.tokens.iter().find(|t| t.name == *tname)
                && let Some(val) = match_token_spec_contextual(spec, text, false)
            {
                return val;
            }
            Val::Str(text.to_owned())
        }
    }
}

pub(super) fn parse_str_lr_context_aware(g: &CoreGrammar, src: &str, w: &World<'_>) -> Option<Val> {
    let table = get_or_build_lr_table(g, w);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<Val> = Vec::new();
    let mut byte_pos = 0usize;

    loop {
        let state = *state_stack.last()?;
        let (lookahead_tid, lookahead_text, _start, next_byte_pos) =
            scan_next_token_context_aware(g, &table, state, src, byte_pos)?;

        match table.actions[state].get(&lookahead_tid).copied()? {
            LrAction::Shift(next_state) => {
                let tok_val = token_val_for_term(g, &table, lookahead_tid, &lookahead_text);
                state_stack.push(next_state);
                val_stack.push(tok_val);
                byte_pos = next_byte_pos;
            }
            LrAction::Reduce(prod_idx) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || val_stack.len() < pop_n {
                    return None;
                }
                let start = val_stack.len() - pop_n;
                let children: Vec<Val> = val_stack.drain(start..).collect();
                state_stack.truncate(state_stack.len() - pop_n);
                let reduced = reduce_lr_prod(g, prod, children, w)?;
                if matches!(prod.action, CfgAction::Accept) {
                    return Some(reduced);
                }
                let top_state = *state_stack.last()?;
                let next_state = *table.gotos[top_state].get(&prod.lhs)?;
                state_stack.push(next_state);
                val_stack.push(reduced);
            }
            LrAction::Accept => return val_stack.pop(),
            LrAction::NonAssocError => return None,
        }
    }
}

pub(super) fn reduce_lr_prod(
    g: &CoreGrammar,
    prod: &crate::lang::grammar_lr::CfgProd,
    children: Vec<Val>,
    w: &World<'_>,
) -> Option<Val> {
    Some(match &prod.action {
        CfgAction::Accept => return children.into_iter().next(),
        CfgAction::OptNone => Val::None,
        CfgAction::OptSome => Val::Some(Box::new(children.into_iter().next()?)),
        CfgAction::ListEmpty => Val::List(Vec::new()),
        CfgAction::ListSingle => Val::List(vec![children.into_iter().next()?]),
        CfgAction::ListPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            xs.push(it.next()?);
            Val::List(xs)
        }
        CfgAction::ListSepPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            let _sep = it.next()?;
            xs.push(it.next()?);
            Val::List(xs)
        }
        CfgAction::PassThrough => children.into_iter().next()?,
        CfgAction::UserRule { rhs, arg_slots } => {
            let prod_key = format!("grammar::{}::{}", g.name, prod.label);
            *w.grammar_hits.borrow_mut().entry(prod_key).or_default() += 1;
            match rhs {
                GrammarRhs::BracketVar(_) => {
                    let slot = *arg_slots.first()?;
                    children.get(slot)?.clone()
                }
                GrammarRhs::UnitCtor { enum_name, variant } => {
                    Val::Ctor(enum_name.clone(), variant.clone(), Vec::new())
                }
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                } => {
                    let args: Vec<Val> = arg_slots
                        .iter()
                        .filter_map(|&slot| children.get(slot).cloned())
                        .collect();
                    Val::Ctor(enum_name.clone(), variant.clone(), args)
                }
            }
        }
    })
}

pub(super) fn parse_tokens_lr(g: &CoreGrammar, toks: &[&str], w: &World<'_>) -> Option<Val> {
    let table = get_or_build_lr_table(g, w);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<Val> = Vec::new();
    let mut owned_toks: Vec<String> = toks.iter().map(|s| (*s).to_owned()).collect();
    let mut pos = 0usize;

    loop {
        let state = *state_stack.last()?;
        let (lookahead_tid, lookahead_val) = if pos < owned_toks.len() {
            if let Some(pair) = classify_lr_token(g, &table, state, &owned_toks[pos]) {
                pair
            } else {
                // Context-aware split of compound punctuation token (e.g. `>>` -> `>` + `>`)
                let cur = owned_toks[pos].clone();
                let mut split_hit = None;
                for split_at in (1..cur.len()).rev() {
                    if !cur.is_char_boundary(split_at) {
                        continue;
                    }
                    let prefix = &cur[..split_at];
                    if let Some(pair) = classify_lr_token(g, &table, state, prefix) {
                        let rest = cur[split_at..].to_owned();
                        prefix.clone_into(&mut owned_toks[pos]);
                        owned_toks.insert(pos + 1, rest);
                        split_hit = Some(pair);
                        break;
                    }
                }
                split_hit?
            }
        } else {
            (0usize, Val::Unit)
        };

        match table.actions[state].get(&lookahead_tid).copied()? {
            LrAction::Shift(next_state) => {
                state_stack.push(next_state);
                val_stack.push(lookahead_val);
                pos += 1;
            }
            LrAction::Reduce(prod_idx) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || val_stack.len() < pop_n {
                    return None;
                }
                let start = val_stack.len() - pop_n;
                let children: Vec<Val> = val_stack.drain(start..).collect();
                state_stack.truncate(state_stack.len() - pop_n);
                let reduced = reduce_lr_prod(g, prod, children, w)?;
                if matches!(prod.action, CfgAction::Accept) {
                    return Some(reduced);
                }
                let top_state = *state_stack.last()?;
                let next_state = *table.gotos[top_state].get(&prod.lhs)?;
                state_stack.push(next_state);
                val_stack.push(reduced);
            }
            LrAction::Accept => {
                return val_stack.pop();
            }
            LrAction::NonAssocError => return None,
        }
    }
}

fn record_single_nt_rule_hit(g: &CoreGrammar, rule: &CoreGrammarRule, w: &World<'_>) {
    let label = format_rule_label(&g.ast_ty, rule);
    let key = format!("grammar::{}::{label}", g.name);
    *w.grammar_hits.borrow_mut().entry(key).or_default() += 1;
}

pub(super) fn parse_tokens(g: &CoreGrammar, toks: &[&str], w: &World<'_>) -> Option<Val> {
    if toks.is_empty() {
        return None;
    }
    // Group rules by precedence level (already sorted descending: loosest -> tightest -> 0 atoms)
    let mut idx = 0usize;
    while idx < g.rules.len() {
        let lvl = g.rules[idx].level;
        let start = idx;
        while idx < g.rules.len() && g.rules[idx].level == lvl {
            idx += 1;
        }
        let group = &g.rules[start..idx];

        // Same-level multi-operator infix tie-breaking (e.g., `10 + 3 - 2` where Add & Sub share a level!)
        let infix_ops: Vec<(&CoreGrammarRule, &str)> = group
            .iter()
            .filter_map(|r| match r.items.as_slice() {
                [
                    GrammarItem::NonTerm(_),
                    GrammarItem::Lit(op),
                    GrammarItem::NonTerm(_),
                ] => Some((r, op.as_str())),
                _ => None,
            })
            .collect();
        if !infix_ops.is_empty() && lvl > 0 {
            let all_left = infix_ops.iter().all(|(r, _)| r.assoc == Assoc::Left);
            if let Some(v) = parse_infix_group(g, &infix_ops, all_left, toks, w) {
                return Some(v);
            }
        }

        // Remaining rules in this level (prefix unary, keyword-binary, brackets, atoms)
        for r in group {
            if let Some(v) = match_grammar_rule(g, r, toks, w) {
                record_single_nt_rule_hit(g, r, w);
                return Some(v);
            }
        }
    }
    None
}

pub(super) fn parse_infix_group(
    g: &CoreGrammar,
    ops: &[(&CoreGrammarRule, &str)],
    is_left: bool,
    toks: &[&str],
    w: &World<'_>,
) -> Option<Val> {
    let mut depths = Vec::with_capacity(toks.len());
    let mut depth = 0i32;
    for &t in toks {
        if t == "(" {
            depth += 1;
            depths.push(depth);
        } else if t == ")" {
            depths.push(depth);
            depth -= 1;
        } else {
            depths.push(depth);
        }
    }

    let indices: Vec<usize> = if is_left {
        (1..toks.len().saturating_sub(1)).rev().collect()
    } else {
        (1..toks.len().saturating_sub(1)).collect()
    };

    for i in indices {
        if depths[i] != 0 {
            continue;
        }
        for &(rule, op_str) in ops {
            if toks[i] == op_str
                && let GrammarRhs::Ctor {
                    enum_name, variant, ..
                } = &rule.rhs
                && let (Some(l), Some(r)) = (
                    parse_tokens(g, &toks[..i], w),
                    parse_tokens(g, &toks[i + 1..], w),
                )
            {
                record_single_nt_rule_hit(g, rule, w);
                return Some(Val::Ctor(enum_name.clone(), variant.clone(), vec![l, r]));
            }
        }
    }
    None
}

pub(super) fn match_grammar_rule(
    g: &CoreGrammar,
    r: &CoreGrammarRule,
    toks: &[&str],
    w: &World<'_>,
) -> Option<Val> {
    match (r.items.as_slice(), &r.rhs) {
        // 1. Unit literal: `"lit" => E::V;`
        ([GrammarItem::Lit(lit)], GrammarRhs::UnitCtor { enum_name, variant })
            if toks.len() == 1 && toks[0] == lit =>
        {
            Some(Val::Ctor(enum_name.clone(), variant.clone(), Vec::new()))
        }
        // 2. Named token capture: `Num(n) => E::Lit(n);`
        (
            [GrammarItem::TokCap { tok_name, .. }],
            GrammarRhs::Ctor {
                enum_name, variant, ..
            },
        ) if toks.len() == 1 => {
            let v = match_named_token(g, tok_name, toks[0])?;
            Some(Val::Ctor(enum_name.clone(), variant.clone(), vec![v]))
        }
        // 3. Grouping bracket: `"(" a ")" => a;`
        (
            [
                GrammarItem::Lit(open),
                GrammarItem::NonTerm(_),
                GrammarItem::Lit(close),
            ],
            GrammarRhs::BracketVar(_),
        ) if toks.len() >= 3 && toks[0] == open && toks[toks.len() - 1] == close => {
            let mut depth = 0i32;
            for (idx, &t) in toks.iter().enumerate() {
                if t == open && open != close {
                    depth += 1;
                } else if t == close {
                    depth -= 1;
                    if depth == 0 && idx + 1 < toks.len() {
                        return None;
                    }
                }
            }
            parse_tokens(g, &toks[1..toks.len() - 1], w)
        }
        // 4. Prefix unary: `"-" a => E::Neg(a);`
        (
            [GrammarItem::Lit(lit), GrammarItem::NonTerm(_)],
            GrammarRhs::Ctor {
                enum_name, variant, ..
            },
        ) if toks.len() >= 2 && toks[0] == lit => {
            let inner = parse_tokens(g, &toks[1..], w)?;
            Some(Val::Ctor(enum_name.clone(), variant.clone(), vec![inner]))
        }
        // 5. Keyword-prefix binary: `"rule" lhs "=>" rhs => KAst::Rule(lhs, rhs);`
        (
            [
                GrammarItem::Lit(kw),
                GrammarItem::NonTerm(_),
                GrammarItem::Lit(sep),
                GrammarItem::NonTerm(_),
            ],
            GrammarRhs::Ctor {
                enum_name, variant, ..
            },
        ) if toks.len() >= 4 && toks[0] == kw => {
            let rest = &toks[1..];
            let mut depth = 0i32;
            for i in 1..rest.len().saturating_sub(1) {
                if rest[i] == "(" {
                    depth += 1;
                } else if rest[i] == ")" {
                    depth -= 1;
                } else if depth == 0
                    && rest[i] == sep
                    && let (Some(l), Some(r)) = (
                        parse_tokens(g, &rest[..i], w),
                        parse_tokens(g, &rest[i + 1..], w),
                    )
                {
                    return Some(Val::Ctor(enum_name.clone(), variant.clone(), vec![l, r]));
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn match_named_token(g: &CoreGrammar, tok_name: &str, tok: &str) -> Option<Val> {
    let spec = g.tokens.iter().find(|t| t.name == tok_name && !t.is_skip)?;
    match_token_spec(spec, g, tok)
}

pub(super) fn match_token_spec(spec: &CoreTokenSpec, g: &CoreGrammar, tok: &str) -> Option<Val> {
    if spec.pattern.starts_with("//") {
        return tok.starts_with("//").then(|| Val::Str(tok.to_owned()));
    }
    if spec.pattern.starts_with('"') {
        return (tok.len() >= 2 && tok.starts_with('"') && tok.ends_with('"'))
            .then(|| Val::Str(tok.to_owned()));
    }
    if spec.pattern.starts_with("0x") {
        let hex = tok.strip_prefix("0x")?;
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit() || b == b'_') {
            return None;
        }
        let clean: String = hex.chars().filter(|&c| c != '_').collect();
        if spec.ty == TypeExpr::Int {
            return kayo_native_rt::KayoInt::from_str_radix(&clean, 16).map(Val::Z);
        }
        let n = i128::from_str_radix(&clean, 16).ok()?;
        return Some(Val::Int(IntWidth::from_type(&spec.ty), n));
    }
    match spec.ty {
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => {
            if tok.is_empty()
                || !tok.bytes().next().is_some_and(|b| b.is_ascii_digit())
                || !tok.bytes().all(|b| b.is_ascii_digit() || b == b'_')
            {
                return None;
            }
            let clean: String = tok.chars().filter(|&c| c != '_').collect();
            if spec.ty == TypeExpr::Int {
                return clean.parse().ok().map(Val::Z);
            }
            let n = clean.parse::<i128>().ok()?;
            Some(Val::Int(IntWidth::from_type(&spec.ty), n))
        }
        _ => {
            let mut bs = tok.bytes();
            let first = bs.next()?;
            if is_grammar_lit(g, tok)
                || !(first.is_ascii_alphabetic() || first == b'_')
                || !bs.all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return None;
            }
            Some(Val::Str(tok.to_owned()))
        }
    }
}

pub(super) fn is_grammar_lit(g: &CoreGrammar, tok: &str) -> bool {
    g.rules.iter().any(|r| {
        r.items
            .iter()
            .any(|it| matches!(it, GrammarItem::Lit(l) if l == tok))
    })
}

pub(super) fn grammar_highlight(g: &CoreGrammar, toks: &[Val]) -> Vec<Val> {
    toks.iter()
        .filter_map(|v| match v {
            Val::Str(s) => {
                let scope = classify_token(g, s);
                Some(Val::Tuple(
                    Box::new(Val::Str(s.clone())),
                    Box::new(Val::Str(scope)),
                ))
            }
            _ => None,
        })
        .collect()
}

pub(super) fn classify_token(g: &CoreGrammar, tok: &str) -> String {
    if is_grammar_lit(g, tok) {
        if tok.bytes().all(|b| b.is_ascii_alphabetic() || b == b'_') && !tok.is_empty() {
            return "keyword".to_owned();
        }
        if matches!(tok, "(" | ")" | "{" | "}" | "[" | "]" | "," | ";") {
            return "punctuation".to_owned();
        }
        return "operator".to_owned();
    }
    for spec in &g.tokens {
        if !spec.is_skip && match_token_spec(spec, g, tok).is_some() {
            return spec.scope.clone();
        }
    }
    "unknown".to_owned()
}
