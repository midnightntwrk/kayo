#![forbid(unsafe_code)]
//! Tier B World-1 scanner-backed `LR(1)` driver and Tier C memoized data-dependent
//! parser & bidirectional unparser over `Str` and `Bytes`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::expr;
use super::grammar::{get_or_build_lr_table, match_token_spec_contextual, reduce_lr_prod};
use super::machine::{init_machine_state, try_auto_rules};
use super::{Env, EvalFlow, StepFlow, Val, World};
use crate::lang::core_ir::{
    BinOp, ByteReadKind, Expr, GrammarItem, GrammarRepeat, GrammarRhs, TypeExpr,
};
use crate::lang::core_ir::{
    CoreGrammar, CoreGrammarRule, CoreMachine, CoreNonTerm, FnDecl, IntWidth,
};
use crate::lang::grammar_lr::{
    CfgAction, LrAction, format_rule_label, match_token_prefix, try_skip_grammar_trivia_for_grammar,
};
use crate::lang::val::ListVal;

fn eval_expr(e: &Expr, w: &World<'_>, env: &mut Env) -> EvalFlow {
    w.observe_grammar_fault(expr::eval_expr(e, w, env))
}

fn eval_call_fn(f: &FnDecl, args: Vec<Val>, env: &Env, w: &World<'_>) -> EvalFlow {
    w.observe_grammar_fault(expr::eval_call_fn(f, args, env, w))
}

// =============================================================================
// Tier B: World-1 Scanner Machine + Static LR(1) Driver
// =============================================================================

/// Execute a pure World-1 scanner `machine` (`tapes { src: Str, ..., tokens: List<Tok> }`
/// and `states { ..., terminal Eof }`, no `emits`) on `src`, returning the accumulated
/// `tokens` list iff the scanner reaches `terminal Eof` (fail-closed on any stuck state!).
pub(super) fn run_world1_scanner(mname: &str, src: &str, w: &World<'_>) -> Option<Vec<Val>> {
    let m = *w.machines.get(mname)?;
    let (mut cur_tapes, mut cur_st) = init_scanner_step(m, src, w);
    let max_steps = 100_000usize;

    for _ in 0..max_steps {
        let state_variant = match &cur_st {
            Val::Ctor(_, v, _) | Val::CtorStruct(_, v, _) => Some(v.as_str()),
            _ => None,
        };
        if state_variant == Some("Eof") {
            return match cur_tapes.get("tokens") {
                Some(Val::List(ts)) => Some(ts.to_vec()),
                _ => None,
            };
        }
        // Autonomous scanning step (fail-closed: getting stuck in a non-Eof state returns `None`)
        match try_auto_rules(m, &cur_tapes, &cur_st, w) {
            StepFlow::Stepped(sr) => {
                cur_tapes = sr.tapes;
                cur_st = sr.state;
            }
            StepFlow::Stuck => return None,
            StepFlow::Refused(r) => {
                w.observe_grammar_fault(EvalFlow::Refused(r));
                return None;
            }
            StepFlow::Incomplete(r) => {
                w.observe_grammar_fault(EvalFlow::Incomplete(r));
                return None;
            }
        }
    }
    w.observe_grammar_fault(EvalFlow::Incomplete(format!("fuel-exhausted:{max_steps}")));
    None
}

fn init_scanner_step(m: &CoreMachine, src: &str, w: &World<'_>) -> (BTreeMap<String, Val>, Val) {
    // 1. Prefer explicit `<Scanner>_init(src: Str) -> <Scanner>` helper if declared
    let init_fn_name = format!("{}_init", m.name);
    if let Some(&f) = w.fns.get(&init_fn_name)
        && let EvalFlow::Ok(v) = eval_call_fn(f, vec![Val::Str(src.to_owned())], &Env::new(), w)
    {
        let last = match v {
            Val::List(steps) => steps.into_iter().last(),
            step @ Val::Step { .. } => Some(step),
            _ => None,
        };
        if let Some(Val::Step { tapes, state, .. }) = last {
            return (tapes, *state);
        }
    }

    // 2. Clean default initialization from `m.tapes`
    let mut tapes = BTreeMap::new();
    for t in &m.tapes {
        let val = if t.name == "src" && matches!(t.ty, TypeExpr::Str) {
            Val::Str(src.to_owned())
        } else if t.name == "indents"
            && let TypeExpr::List(item) = &t.ty
        {
            Val::List(vec![default_tape_val(item)].into())
        } else if t.name == "at_bol" && matches!(t.ty, TypeExpr::Bool) {
            Val::Bool(true)
        } else {
            default_tape_val(&t.ty)
        };
        tapes.insert(t.name.clone(), val);
    }
    (tapes, init_machine_state(m))
}

fn default_tape_val(ty: &TypeExpr) -> Val {
    match ty {
        TypeExpr::Bool => Val::Bool(false),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            Val::Int(IntWidth::from_type(ty), 0)
        }
        TypeExpr::Int => Val::Z(0.into()),
        TypeExpr::Str => Val::Str(String::new()),
        TypeExpr::Bytes => Val::Bytes(Arc::new(Vec::new())),
        TypeExpr::List(_) => Val::List(ListVal::default()),
        TypeExpr::Map(_, _) => Val::Map(Arc::new(BTreeMap::new())),
        TypeExpr::Option(_) => Val::None,
        _ => Val::Unit,
    }
}

/// Parse `src` using a Tier B scanner-backed `LR(1)` grammar (`grammar G : MyScanner <-> Ast`).
pub(super) fn parse_scanner_grammar_str(
    g: &CoreGrammar,
    mname: &str,
    src: &str,
    w: &World<'_>,
) -> Option<Val> {
    let toks = run_world1_scanner(mname, src, w)?;
    parse_val_tokens_lr(g, &toks, w)
}

/// Execute the compiled `LALR(1)` parse table over a typed `Vec<Val>` enum token stream.
pub(super) fn parse_val_tokens_lr(g: &CoreGrammar, toks: &[Val], w: &World<'_>) -> Option<Val> {
    let table = get_or_build_lr_table(g, w);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<Val> = Vec::new();
    let mut pos = 0usize;

    loop {
        let state = *state_stack.last()?;
        let (lookahead_tid, lookahead_val) = if pos < toks.len() {
            match &toks[pos] {
                Val::Ctor(en, vn, args) => {
                    let key = format!("{en}::{vn}");
                    let tid = *table.cfg.tok_to_term.get(&key)?;
                    let payload = args.first().cloned().unwrap_or(Val::Unit);
                    (tid, payload)
                }
                Val::Str(s) => {
                    let tid = *table.cfg.lit_to_term.get(s)?;
                    (tid, Val::Str(s.clone()))
                }
                _ => return None,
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
            LrAction::Accept => return val_stack.pop(),
            LrAction::NonAssocError => return None,
        }
    }
}

// =============================================================================
// Tier C: Memoized Data-Dependent Grammars over `Str` and `Bytes`
// =============================================================================

#[derive(Clone, Copy)]
enum DdgInput<'a> {
    Str(&'a str),
    Bytes(&'a [u8]),
}

impl DdgInput<'_> {
    fn len(self) -> usize {
        match self {
            Self::Str(s) => s.len(),
            Self::Bytes(b) => b.len(),
        }
    }
}

type DdgMemoKey = (String, Vec<Val>, usize);
type DdgMemoMap = BTreeMap<DdgMemoKey, Option<(Val, usize)>>;

struct DdgCtx<'a, 'w> {
    g: &'a CoreGrammar,
    w: &'w World<'w>,
    nt_map: BTreeMap<&'a str, &'a CoreNonTerm>,
    skip_trivia: bool,
    input: DdgInput<'a>,
    memo: DdgMemoMap,
    active: BTreeSet<DdgMemoKey>,
    depth: usize,
}

/// Parse `src: &str` with a Tier C data-dependent grammar (`where` guards, parameterized NTs).
pub(super) fn parse_ddg_str(g: &CoreGrammar, src: &str, w: &World<'_>) -> Option<Val> {
    let start_nt = g.nonterms.first()?;
    let nt_map = g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut ctx = DdgCtx {
        g,
        w,
        nt_map,
        skip_trivia: g.tokens.iter().any(|t| t.is_skip),
        input: DdgInput::Str(src),
        memo: BTreeMap::new(),
        active: BTreeSet::new(),
        depth: 0,
    };
    let (val, end_pos) = ctx.parse_nt(start_nt, &[], 0)?;
    let final_pos = if ctx.skip_trivia {
        try_skip_grammar_trivia_for_grammar(g, src, end_pos).ok()?
    } else {
        end_pos
    };
    (final_pos == src.len()).then_some(val)
}

/// Parse `bytes: &[u8]` with a Tier C binary wire grammar (`grammar G : Bytes <-> Ast`).
pub(super) fn parse_ddg_bytes(g: &CoreGrammar, bytes: &[u8], w: &World<'_>) -> Option<Val> {
    let start_nt = g.nonterms.first()?;
    let nt_map = g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut ctx = DdgCtx {
        g,
        w,
        nt_map,
        skip_trivia: false,
        input: DdgInput::Bytes(bytes),
        memo: BTreeMap::new(),
        active: BTreeSet::new(),
        depth: 0,
    };
    let (val, end_pos) = ctx.parse_nt(start_nt, &[], 0)?;
    (end_pos == bytes.len()).then_some(val)
}

impl<'a> DdgCtx<'a, '_> {
    fn advance_trivia(&self, pos: usize) -> Option<usize> {
        match self.input {
            DdgInput::Str(s) if self.skip_trivia => {
                try_skip_grammar_trivia_for_grammar(self.g, s, pos).ok()
            }
            _ => Some(pos),
        }
    }

    fn parse_nt(
        &mut self,
        nt: &'a CoreNonTerm,
        param_vals: &[Val],
        pos: usize,
    ) -> Option<(Val, usize)> {
        if self.depth > 256 {
            return None;
        }
        let key = (nt.name.clone(), param_vals.to_vec(), pos);
        if let Some(cached) = self.memo.get(&key) {
            return cached.clone();
        }
        if !self.active.insert(key.clone()) {
            return None;
        }
        self.depth += 1;

        let mut base_env = Captures::new();
        for (p, v) in nt.params.iter().zip(param_vals.iter()) {
            base_env.insert(p.name.clone(), v.clone());
        }

        let mut result = None;
        for rule in &nt.rules {
            if let Some(hit) = self.match_items(nt, rule, 0, pos, base_env.clone()) {
                let prod_key = format!(
                    "grammar::{}::{}",
                    self.g.name,
                    format_rule_label(&nt.name, rule)
                );
                *self
                    .w
                    .grammar_hits
                    .borrow_mut()
                    .entry(prod_key)
                    .or_default() += 1;
                result = Some(hit);
                break;
            }
        }

        self.depth -= 1;
        self.active.remove(&key);
        self.memo.insert(key, result.clone());
        result
    }

    #[expect(
        clippy::too_many_lines,
        reason = "backtracking item sequence matcher across all Tier C constructs"
    )]
    fn match_items(
        &mut self,
        nt: &'a CoreNonTerm,
        rule: &'a CoreGrammarRule,
        idx: usize,
        pos: usize,
        env: Captures,
    ) -> Option<(Val, usize)> {
        if idx >= rule.items.len() {
            // Check optional trailing `where { requires ...; }` guard!
            if let Some(guard) = &rule.guard {
                match eval_expr(guard, self.w, &mut locals(rule, &env)) {
                    EvalFlow::Ok(Val::Bool(true)) => {}
                    _ => return None,
                }
            }
            let val = build_rhs_val(&rule.rhs, &env)?;
            return Some((val, pos));
        }

        match &rule.items[idx] {
            GrammarItem::Lit(lit) => {
                let p = self.advance_trivia(pos)?;
                match self.input {
                    DdgInput::Str(s) => {
                        if s[p..].starts_with(lit.as_str()) {
                            let ends_word = lit
                                .as_bytes()
                                .last()
                                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
                            let next_is_word = s
                                .as_bytes()
                                .get(p + lit.len())
                                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
                            if ends_word && next_is_word {
                                None
                            } else {
                                self.match_items(nt, rule, idx + 1, p + lit.len(), env)
                            }
                        } else {
                            None
                        }
                    }
                    DdgInput::Bytes(b) => {
                        let lb = lit.as_bytes();
                        if b[p..].starts_with(lb) {
                            self.match_items(nt, rule, idx + 1, p + lb.len(), env)
                        } else {
                            None
                        }
                    }
                }
            }
            GrammarItem::TokCap { tok_name, var } => {
                let (val, next_pos) = self.match_token(tok_name, pos)?;
                let mut e2 = env;
                e2.insert(var.clone(), val);
                self.match_items(nt, rule, idx + 1, next_pos, e2)
            }
            GrammarItem::NonTerm(var) => {
                let (val, next_pos) = self.parse_nt(nt, &[], pos)?;
                let mut e2 = env;
                e2.insert(var.clone(), val);
                self.match_items(nt, rule, idx + 1, next_pos, e2)
            }
            GrammarItem::ByteRead {
                var,
                kind,
                len_expr,
            } => {
                let (val, next_pos) =
                    self.match_byte_read(*kind, len_expr.as_deref(), pos, &mut locals(rule, &env))?;
                let mut e2 = env;
                e2.insert(var.clone(), val);
                self.match_items(nt, rule, idx + 1, next_pos, e2)
            }
            GrammarItem::TypedNonTerm {
                var,
                nonterm,
                args,
                repeat,
            } => {
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    match eval_expr(a, self.w, &mut locals(rule, &env)) {
                        EvalFlow::Ok(v) => eval_args.push(v),
                        _ => return None,
                    }
                }
                match repeat {
                    GrammarRepeat::One => {
                        let (val, next_pos) = self.match_single_target(nonterm, &eval_args, pos)?;
                        let mut e2 = env;
                        e2.insert(var.clone(), val);
                        self.match_items(nt, rule, idx + 1, next_pos, e2)
                    }
                    GrammarRepeat::Opt => {
                        // Try Some first, then backtrack to None
                        if let Some((val, next_pos)) =
                            self.match_single_target(nonterm, &eval_args, pos)
                        {
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), Val::Some(Box::new(val)));
                            if let Some(hit) = self.match_items(nt, rule, idx + 1, next_pos, e2) {
                                return Some(hit);
                            }
                        }
                        let mut e2 = env;
                        e2.insert(var.clone(), Val::None);
                        self.match_items(nt, rule, idx + 1, pos, e2)
                    }
                    GrammarRepeat::Many0 | GrammarRepeat::Many1 => {
                        // Collect maximal sequence of states, then backtrack longest -> shortest!
                        let mut states: Vec<(Vec<Val>, usize)> = vec![(Vec::new(), pos)];
                        let mut cur_vals = Vec::new();
                        let mut cur_pos = pos;
                        while let Some((v, np)) =
                            self.match_single_target(nonterm, &eval_args, cur_pos)
                        {
                            if np == cur_pos {
                                break;
                            }
                            cur_vals.push(v);
                            cur_pos = np;
                            states.push((cur_vals.clone(), cur_pos));
                            if cur_pos >= self.input.len() {
                                break;
                            }
                        }
                        let min_len = usize::from(matches!(repeat, GrammarRepeat::Many1));
                        for (vals, np) in states.into_iter().rev() {
                            if vals.len() < min_len {
                                continue;
                            }
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), Val::List(vals.into()));
                            if let Some(hit) = self.match_items(nt, rule, idx + 1, np, e2) {
                                return Some(hit);
                            }
                        }
                        None
                    }
                    GrammarRepeat::Sep0(sep)
                    | GrammarRepeat::Sep1(sep)
                    | GrammarRepeat::Sep0Trailing(sep)
                    | GrammarRepeat::Sep1Trailing(sep) => {
                        let mut states: Vec<(Vec<Val>, usize)> = vec![(Vec::new(), pos)];
                        let mut cur_vals = Vec::new();
                        let mut cur_pos = pos;
                        if let Some((v0, np0)) =
                            self.match_single_target(nonterm, &eval_args, cur_pos)
                        {
                            cur_vals.push(v0);
                            cur_pos = np0;
                            states.push((cur_vals.clone(), cur_pos));
                            loop {
                                let sp = self.advance_trivia(cur_pos)?;
                                let after_sep = match self.input {
                                    DdgInput::Str(s) if s[sp..].starts_with(sep.as_str()) => {
                                        sp + sep.len()
                                    }
                                    DdgInput::Bytes(b) if b[sp..].starts_with(sep.as_bytes()) => {
                                        sp + sep.len()
                                    }
                                    _ => break,
                                };
                                let Some((vn, npn)) =
                                    self.match_single_target(nonterm, &eval_args, after_sep)
                                else {
                                    break;
                                };
                                cur_vals.push(vn);
                                cur_pos = npn;
                                states.push((cur_vals.clone(), cur_pos));
                            }
                        }
                        if matches!(
                            repeat,
                            GrammarRepeat::Sep0Trailing(_) | GrammarRepeat::Sep1Trailing(_)
                        ) {
                            // `X (sep X)* sep?`: every non-empty prefix may also consume one
                            // trailing `sep`; that state is tried first (longest match).
                            let mut expanded = Vec::with_capacity(states.len() * 2);
                            for (vals, np) in states {
                                let after = match (vals.is_empty(), self.advance_trivia(np)) {
                                    (false, Some(sp)) => match self.input {
                                        DdgInput::Str(s) if s[sp..].starts_with(sep.as_str()) => {
                                            Some(sp + sep.len())
                                        }
                                        DdgInput::Bytes(b)
                                            if b[sp..].starts_with(sep.as_bytes()) =>
                                        {
                                            Some(sp + sep.len())
                                        }
                                        _ => None,
                                    },
                                    _ => None,
                                };
                                expanded.push((vals.clone(), np));
                                if let Some(after) = after {
                                    expanded.push((vals, after));
                                }
                            }
                            states = expanded;
                        }
                        let min_len = usize::from(repeat.is_sep1());
                        for (vals, np) in states.into_iter().rev() {
                            if vals.len() < min_len {
                                continue;
                            }
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), Val::List(vals.into()));
                            if let Some(hit) = self.match_items(nt, rule, idx + 1, np, e2) {
                                return Some(hit);
                            }
                        }
                        None
                    }
                }
            }
            GrammarItem::TokVariant { .. } => None,
        }
    }

    fn match_single_target(
        &mut self,
        target: &str,
        args: &[Val],
        pos: usize,
    ) -> Option<(Val, usize)> {
        if let Some(&sub_nt) = self.nt_map.get(target) {
            return self.parse_nt(sub_nt, args, pos);
        }
        // Check if `target` is a declared `mapping` composed into `grammar : Bytes <-> Ast`!
        if let DdgInput::Bytes(bytes) = self.input
            && let Some(m) = self.w.program.mappings.iter().find(|m| m.name == target)
        {
            let (raw_val, next_pos) = read_mapping_src_bytes(&m.src_ty, bytes, pos)?;
            let dec_fn = self.w.fns.get(&format!("{target}_decode"))?;
            return match eval_call_fn(dec_fn, vec![raw_val], &Env::new(), self.w) {
                EvalFlow::Ok(Val::Some(v)) => Some((*v, next_pos)),
                _ => None,
            };
        }
        self.match_token(target, pos)
    }

    fn match_token(&self, tok_name: &str, pos: usize) -> Option<(Val, usize)> {
        let DdgInput::Str(src) = self.input else {
            return None;
        };
        let p = self.advance_trivia(pos)?;
        let spec = self.g.tokens.iter().find(|t| t.name == tok_name)?;
        let len = match_token_prefix(spec, &src[p..])?;
        let slice = &src[p..p + len];
        let val = match_token_spec_contextual(self.g, spec, slice, false)?;
        Some((val, p + len))
    }

    fn match_byte_read(
        &self,
        kind: ByteReadKind,
        len_expr: Option<&Expr>,
        pos: usize,
        env: &mut Env,
    ) -> Option<(Val, usize)> {
        let DdgInput::Bytes(bytes) = self.input else {
            return None;
        };
        match kind {
            ByteReadKind::U8 => {
                let b = *bytes.get(pos)?;
                Some((Val::Int(IntWidth::U8, i128::from(b)), pos + 1))
            }
            ByteReadKind::U16Be => {
                let s = bytes.get(pos..pos + 2)?;
                let v = u16::from_be_bytes([s[0], s[1]]);
                Some((Val::Int(IntWidth::U16, i128::from(v)), pos + 2))
            }
            ByteReadKind::U16Le => {
                let s = bytes.get(pos..pos + 2)?;
                let v = u16::from_le_bytes([s[0], s[1]]);
                Some((Val::Int(IntWidth::U16, i128::from(v)), pos + 2))
            }
            ByteReadKind::U32Be => {
                let s = bytes.get(pos..pos + 4)?;
                let v = u32::from_be_bytes([s[0], s[1], s[2], s[3]]);
                Some((Val::Int(IntWidth::U32, i128::from(v)), pos + 4))
            }
            ByteReadKind::U32Le => {
                let s = bytes.get(pos..pos + 4)?;
                let v = u32::from_le_bytes([s[0], s[1], s[2], s[3]]);
                Some((Val::Int(IntWidth::U32, i128::from(v)), pos + 4))
            }
            ByteReadKind::Take => {
                let expr = len_expr?;
                let EvalFlow::Ok(value) = eval_expr(expr, self.w, env) else {
                    return None;
                };
                let n = super::stdlib::val_as_usize(&value)?;
                let s = bytes.get(pos..pos.checked_add(n)?)?;
                Some((Val::Bytes(Arc::new(s.to_vec())), pos + n))
            }
        }
    }
}

fn read_mapping_src_bytes(ty: &TypeExpr, bytes: &[u8], pos: usize) -> Option<(Val, usize)> {
    match ty {
        TypeExpr::U8 => {
            let b = *bytes.get(pos)?;
            Some((Val::Int(IntWidth::U8, i128::from(b)), pos + 1))
        }
        TypeExpr::U16 => {
            let s = bytes.get(pos..pos + 2)?;
            Some((
                Val::Int(IntWidth::U16, i128::from(u16::from_be_bytes([s[0], s[1]]))),
                pos + 2,
            ))
        }
        TypeExpr::U32 => {
            let s = bytes.get(pos..pos + 4)?;
            Some((
                Val::Int(
                    IntWidth::U32,
                    i128::from(u32::from_be_bytes([s[0], s[1], s[2], s[3]])),
                ),
                pos + 4,
            ))
        }
        _ => None,
    }
}

fn write_mapping_src_bytes(ty: &TypeExpr, val: &Val, out: &mut Vec<u8>) -> Option<()> {
    let Val::Int(_, n) = val else {
        return None;
    };
    match ty {
        TypeExpr::U8 => {
            out.push(u8::try_from(*n).ok()?);
            Some(())
        }
        TypeExpr::U16 => {
            out.extend_from_slice(&u16::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        TypeExpr::U32 => {
            out.extend_from_slice(&u32::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        _ => None,
    }
}

fn build_rhs_val(rhs: &GrammarRhs, env: &Captures) -> Option<Val> {
    match rhs {
        GrammarRhs::BracketVar(v) => env.get(v).cloned(),
        GrammarRhs::UnitCtor { enum_name, variant } => {
            if enum_name == "Str" && variant == "empty" {
                return Some(Val::Str(String::new()));
            }
            Some(Val::Ctor(enum_name.clone(), variant.clone(), Vec::new()))
        }
        GrammarRhs::Ctor {
            enum_name,
            variant,
            args,
        } => {
            if enum_name == "Str" && variant == "empty" && args.is_empty() {
                return Some(Val::Str(String::new()));
            }
            if enum_name == "Str" && variant == "concat" && args.len() == 2 {
                let (Val::Str(a), Val::Str(b)) = (env.get(&args[0])?, env.get(&args[1])?) else {
                    return None;
                };
                return Some(Val::Str(format!("{a}{b}")));
            }
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(env.get(a)?.clone());
            }
            Some(Val::Ctor(enum_name.clone(), variant.clone(), vals))
        }
    }
}

// =============================================================================
// Bidirectional Tier C Unparsers (Bytes Wire Framing + Guard-Aware Text)
// =============================================================================

/// Unparse an AST value back into exact wire `Bytes` for `grammar G : Bytes <-> Ast`,
/// automatically solving `Bytes::take(len)` length fields and `mapping` encoders!
pub(super) fn unparse_ddg_bytes(g: &CoreGrammar, ast: &Val, w: &World<'_>) -> Option<Vec<u8>> {
    let start_nt = g.nonterms.first()?;
    let nt_map: BTreeMap<&str, &CoreNonTerm> =
        g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut out = Vec::new();
    unparse_ddg_bytes_nt(&nt_map, start_nt, ast, w, &mut out)?;
    Some(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "bidirectional binary wire unparser solving length fields and mappings"
)]
fn unparse_ddg_bytes_nt(
    nt_map: &BTreeMap<&str, &CoreNonTerm>,
    nt: &CoreNonTerm,
    val: &Val,
    w: &World<'_>,
    out: &mut Vec<u8>,
) -> Option<()> {
    for rule in &nt.rules {
        let Some(mut bindings) = match_rule_rhs_bindings(&rule.rhs, val) else {
            continue;
        };
        // 1. Solve implicit length variables from `payload:Bytes::take(len_var)`!
        for it in &rule.items {
            if let GrammarItem::ByteRead {
                var,
                kind: ByteReadKind::Take,
                len_expr: Some(len_box),
            } = it
                && let Expr::Var(len_var, _) = len_box.as_ref()
                && !bindings.contains_key(&len_var.name_hint)
                && let Some(Val::Bytes(bs)) = bindings.get(var)
            {
                let n = i128::try_from(bs.len()).ok()?;
                let width = rule
                    .items
                    .iter()
                    .find_map(|other| match other {
                        GrammarItem::ByteRead { var: v, kind, .. }
                            if v == &len_var.name_hint =>
                        {
                            match kind {
                                ByteReadKind::U8 => Some(IntWidth::U8),
                                ByteReadKind::U16Be | ByteReadKind::U16Le => Some(IntWidth::U16),
                                ByteReadKind::U32Be | ByteReadKind::U32Le => Some(IntWidth::U32),
                                ByteReadKind::Take => None,
                            }
                        }
                        _ => None,
                    })
                    .unwrap_or(IntWidth::U64);
                bindings.insert(len_var.name_hint.clone(), Val::Int(width, n));
            }
        }
        // 2. Solve implicit equality variables from trailing `where { requires lhs == rhs; }`
        //    and verify the guard holds so out-of-image ASTs return `None` (`GGEN-2`).
        if let Some(guard) = &rule.guard {
            solve_guard_equalities(guard, w, &mut bindings, rule);
            if !matches!(
                eval_expr(guard, w, &mut locals(rule, &bindings)),
                EvalFlow::Ok(Val::Bool(true))
            ) {
                continue;
            }
        }

        let mut trial = Vec::new();
        let mut ok = true;
        for it in &rule.items {
            match it {
                GrammarItem::Lit(lit) => trial.extend_from_slice(lit.as_bytes()),
                GrammarItem::ByteRead {
                    var,
                    kind,
                    len_expr,
                } => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    if *kind == ByteReadKind::Take
                        && let Some(len_box) = len_expr
                    {
                        let expected_len = match eval_expr(len_box, w, &mut locals(rule, &bindings)) {
                            EvalFlow::Ok(Val::Int(_, n)) => usize::try_from(n).ok(),
                            EvalFlow::Ok(Val::Z(n)) => {
                                u64::try_from(n).ok().and_then(|v| usize::try_from(v).ok())
                            }
                            _ => None,
                        };
                        match (v, expected_len) {
                            (Val::Bytes(bs), Some(exp)) if bs.len() == exp => {}
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if write_byte_read(*kind, v, &mut trial).is_none() {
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
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    let emit_one = |elem: &Val, dst: &mut Vec<u8>| -> Option<()> {
                        if let Some(&sub_nt) = nt_map.get(nonterm.as_str()) {
                            return unparse_ddg_bytes_nt(nt_map, sub_nt, elem, w, dst);
                        }
                        if let Some(m) = w.program.mappings.iter().find(|m| m.name == *nonterm) {
                            let enc_fn = w.fns.get(&format!("{nonterm}_encode"))?;
                            let EvalFlow::Ok(raw) =
                                eval_call_fn(enc_fn, vec![elem.clone()], &Env::new(), w)
                            else {
                                return None;
                            };
                            return write_mapping_src_bytes(&m.src_ty, &raw, dst);
                        }
                        None
                    };
                    let res = match repeat {
                        GrammarRepeat::One => emit_one(v, &mut trial),
                        GrammarRepeat::Opt => match v {
                            Val::None => Some(()),
                            Val::Some(inner) => emit_one(inner, &mut trial),
                            _ => None,
                        },
                        GrammarRepeat::Many0 | GrammarRepeat::Many1 => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if matches!(repeat, GrammarRepeat::Many1) && xs.is_empty() {
                                None
                            } else {
                                xs.iter().try_for_each(|x| emit_one(x, &mut trial))
                            }
                        }
                        GrammarRepeat::Sep0(sep)
                        | GrammarRepeat::Sep1(sep)
                        | GrammarRepeat::Sep0Trailing(sep)
                        | GrammarRepeat::Sep1Trailing(sep) => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if repeat.is_sep1() && xs.is_empty() {
                                None
                            } else {
                                xs.iter().enumerate().try_for_each(|(i, x)| {
                                    if i > 0 {
                                        trial.extend_from_slice(sep.as_bytes());
                                    }
                                    emit_one(x, &mut trial)
                                })
                            }
                        }
                    };
                    if res.is_none() {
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
            out.extend_from_slice(&trial);
            return Some(());
        }
    }
    None
}

/// Guard-aware text unparser for Tier C `Str`/`TokensGroup` grammars (e.g. XML matching tags
/// where `where { requires close == open; }` automatically fills `close = open`!).
pub(super) fn unparse_ddg_str(g: &CoreGrammar, ast: &Val, w: &World<'_>) -> Option<String> {
    let start_nt = g.nonterms.first()?;
    let nt_map: BTreeMap<&str, &CoreNonTerm> =
        g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut toks = Vec::new();
    unparse_ddg_str_nt(g, &nt_map, start_nt, ast, w, &mut toks)?;
    Some(crate::lang::cst::join_tokens_safely(g, &toks))
}

fn format_ddg_token_val(g: &CoreGrammar, tok_name: &str, v: &Val) -> Option<String> {
    crate::lang::cst::unparse_token_val(g, tok_name, v)
}

#[expect(
    clippy::too_many_lines,
    reason = "guard-aware recursive unparser for Tier C text grammars"
)]
fn unparse_ddg_str_nt(
    g: &CoreGrammar,
    nt_map: &BTreeMap<&str, &CoreNonTerm>,
    nt: &CoreNonTerm,
    val: &Val,
    w: &World<'_>,
    out: &mut Vec<String>,
) -> Option<()> {
    for rule in &nt.rules {
        let Some(mut bindings) = match_rule_rhs_bindings(&rule.rhs, val) else {
            continue;
        };
        if let Some(guard) = &rule.guard {
            solve_guard_equalities(guard, w, &mut bindings, rule);
            if !matches!(
                eval_expr(guard, w, &mut locals(rule, &bindings)),
                EvalFlow::Ok(Val::Bool(true))
            ) {
                continue;
            }
        }
        let mut trial: Vec<String> = Vec::new();
        let mut ok = true;
        for it in &rule.items {
            match it {
                GrammarItem::Lit(lit) => trial.push(lit.clone()),
                GrammarItem::TokCap { tok_name, var } => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    let Some(formatted) = format_ddg_token_val(g, tok_name, v) else {
                        ok = false;
                        break;
                    };
                    trial.push(formatted);
                }
                GrammarItem::NonTerm(var) => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    if unparse_ddg_str_nt(g, nt_map, nt, v, w, &mut trial).is_none() {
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
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    let emit_one = |elem: &Val, dst: &mut Vec<String>| -> Option<()> {
                        if let Some(&sub_nt) = nt_map.get(nonterm.as_str()) {
                            return unparse_ddg_str_nt(g, nt_map, sub_nt, elem, w, dst);
                        }
                        dst.push(format_ddg_token_val(g, nonterm, elem)?);
                        Some(())
                    };
                    let res = match repeat {
                        GrammarRepeat::One => emit_one(v, &mut trial),
                        GrammarRepeat::Opt => match v {
                            Val::None => Some(()),
                            Val::Some(inner) => emit_one(inner, &mut trial),
                            _ => None,
                        },
                        GrammarRepeat::Many0 | GrammarRepeat::Many1 => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if matches!(repeat, GrammarRepeat::Many1) && xs.is_empty() {
                                None
                            } else {
                                xs.iter().try_for_each(|x| emit_one(x, &mut trial))
                            }
                        }
                        GrammarRepeat::Sep0(sep)
                        | GrammarRepeat::Sep1(sep)
                        | GrammarRepeat::Sep0Trailing(sep)
                        | GrammarRepeat::Sep1Trailing(sep) => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if repeat.is_sep1() && xs.is_empty() {
                                None
                            } else {
                                xs.iter().enumerate().try_for_each(|(i, x)| {
                                    if i > 0 {
                                        trial.push(sep.clone());
                                    }
                                    emit_one(x, &mut trial)
                                })
                            }
                        }
                    };
                    if res.is_none() {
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

fn match_rule_rhs_bindings(rhs: &GrammarRhs, val: &Val) -> Option<Captures> {
    match (rhs, val) {
        (GrammarRhs::UnitCtor { enum_name, variant }, Val::Ctor(ve, vv, vargs))
            if ve == enum_name && vv == variant && vargs.is_empty() =>
        {
            Some(Captures::new())
        }
        (
            GrammarRhs::Ctor {
                enum_name,
                variant,
                args,
            },
            Val::Ctor(ve, vv, vargs),
        ) if ve == enum_name && vv == variant && args.len() == vargs.len() => {
            let mut env = Captures::new();
            for (a, v) in args.iter().zip(vargs.iter()) {
                env.insert(a.clone(), v.clone());
            }
            Some(env)
        }
        _ => None,
    }
}

fn solve_guard_equalities(guard: &Expr, w: &World<'_>, env: &mut Captures, rule: &CoreGrammarRule) {
    match guard {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            solve_guard_equalities(lhs, w, env, rule);
            solve_guard_equalities(rhs, w, env, rule);
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
            ..
        } => {
            if let Expr::Var(v, _) = lhs.as_ref()
                && !env.contains_key(&v.name_hint)
                && let EvalFlow::Ok(val) = eval_expr(rhs, w, &mut locals(rule, env))
            {
                env.insert(v.name_hint.clone(), val);
            } else if let Expr::Var(v, _) = rhs.as_ref()
                && !env.contains_key(&v.name_hint)
                && let EvalFlow::Ok(val) = eval_expr(lhs, w, &mut locals(rule, env))
            {
                env.insert(v.name_hint.clone(), val);
            }
        }
        _ => {}
    }
}

fn write_byte_read(kind: ByteReadKind, val: &Val, out: &mut Vec<u8>) -> Option<()> {
    match (kind, val) {
        (ByteReadKind::U8, Val::Int(_, n)) => {
            out.push(u8::try_from(*n).ok()?);
            Some(())
        }
        (ByteReadKind::U16Be, Val::Int(_, n)) => {
            out.extend_from_slice(&u16::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        (ByteReadKind::U16Le, Val::Int(_, n)) => {
            out.extend_from_slice(&u16::try_from(*n).ok()?.to_le_bytes());
            Some(())
        }
        (ByteReadKind::U32Be, Val::Int(_, n)) => {
            out.extend_from_slice(&u32::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        (ByteReadKind::U32Le, Val::Int(_, n)) => {
            out.extend_from_slice(&u32::try_from(*n).ok()?.to_le_bytes());
            Some(())
        }
        (ByteReadKind::Take, Val::Bytes(bs)) => {
            out.extend_from_slice(bs);
            Some(())
        }
        _ => None,
    }
}

type Captures = BTreeMap<String, Val>;
fn locals(rule: &CoreGrammarRule, captures: &Captures) -> Env {
    let mut env = Env::new();
    for (n, v) in captures {
        if let Some(id) = rule.bindings.get(n) {
            env.insert(*id, v.clone());
        }
    }
    env
}
