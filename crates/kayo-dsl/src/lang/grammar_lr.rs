#![forbid(unsafe_code)]
//! Shared multi-nonterminal EBNF -> CFG lowering, `LL(1)` / `LALR(1)` automaton builder,
//! bounded ambiguity witness finder, and maximal-munch lexer for [`CoreGrammar`].
//!
//! One single source of truth powers:
//! 1. Formal grammar unambiguity & class analysis (`LL(1)` / `LR(1)` + ambiguity witness) in
//!    `audit::grammar_analysis`.
//! 2. Linear-time `O(n)` table-driven parsing in `core_eval` (`G_parse`, `G_parse_str`, `G_lex`).
//! 3. Table-driven parser codegen in `NativeLayer`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock};

use crate::lang::ast::{
    Assoc, BinOp, BitField, ByteReadKind, Expr, FieldPat, GrammarItem, GrammarRepeat, GrammarRhs,
    HandleArm, HookBind, Pat, QueryClause, StatePat, TypeExpr, UnOp,
};
use crate::lang::cache::{update_len_prefixed, update_opt_len_prefixed};
use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule, CoreTokenSpec, GrammarSourceKind};

const GRAMMAR_DIGEST_DOMAIN: &[u8] = b"kayo-dsl:v1:core-grammar-digest\0";

/// Span-free, deterministic `BLAKE3` content digest of a [`CoreGrammar`].
///
/// Used as the infallible key for compiled `LALR(1)` parse tables so two grammars sharing a
/// name never collide and `Span`-only shifts inside `guard` expressions never bust the cache.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GrammarDigest([u8; 32]);

impl GrammarDigest {
    /// Computes the canonical, span-free `BLAKE3` digest of `grammar`.
    #[must_use]
    pub fn of(grammar: &CoreGrammar) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(GRAMMAR_DIGEST_DOMAIN);
        update_len_prefixed(&mut h, grammar.name.as_bytes());
        hash_source_kind(&mut h, &grammar.source_kind);
        update_len_prefixed(&mut h, grammar.ast_ty.as_bytes());
        hash_usize(&mut h, grammar.tokens.len());
        for tok in &grammar.tokens {
            hash_token_spec(&mut h, tok);
        }
        hash_usize(&mut h, grammar.rules.len());
        for rule in &grammar.rules {
            hash_grammar_rule(&mut h, rule);
        }
        hash_usize(&mut h, grammar.nonterms.len());
        for nt in &grammar.nonterms {
            update_len_prefixed(&mut h, nt.name.as_bytes());
            hash_usize(&mut h, nt.params.len());
            for p in &nt.params {
                update_len_prefixed(&mut h, p.name.as_bytes());
                hash_type_expr(&mut h, &p.ty);
            }
            update_len_prefixed(&mut h, nt.ast_ty.as_bytes());
            hash_usize(&mut h, nt.rules.len());
            for rule in &nt.rules {
                hash_grammar_rule(&mut h, rule);
            }
        }
        Self(*h.finalize().as_bytes())
    }

    /// Returns the raw 32-byte digest.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Build or fetch a cached `LALR(1)` parse table for `grammar` keyed by its span-free
/// [`GrammarDigest`].
///
/// Keying strictly by the grammar's structural content digest ensures mutated grammars always
/// rebuild their table while repeated parses against an unchanged grammar reuse the compiled
/// automaton in `O(1)` without ever falling back to grammar names.
#[must_use]
pub fn cached_lalr1_table(grammar: &CoreGrammar) -> Arc<LrTable> {
    static CACHE: OnceLock<Mutex<BTreeMap<GrammarDigest, Arc<LrTable>>>> = OnceLock::new();
    let key = GrammarDigest::of(grammar);
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock()
        && let Some(hit) = guard.get(&key)
    {
        return Arc::clone(hit);
    }
    let built = Arc::new(build_lalr1_table(grammar));
    if let Ok(mut guard) = cache.lock() {
        if guard.len() > 64 {
            guard.clear();
        }
        guard.insert(key, Arc::clone(&built));
    }
    built
}

fn hash_tag(h: &mut blake3::Hasher, tag: u8) {
    h.update(&[tag]);
}

fn hash_tag2(h: &mut blake3::Hasher, tag: u8, flag: bool) {
    h.update(&[tag, u8::from(flag)]);
}

fn hash_usize(h: &mut blake3::Hasher, n: usize) {
    let v = u64::try_from(n).unwrap_or(u64::MAX);
    h.update(&v.to_le_bytes());
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_source_kind(h: &mut blake3::Hasher, kind: &GrammarSourceKind) {
    match kind {
        GrammarSourceKind::Str => hash_tag(h, 0),
        GrammarSourceKind::TokensGroup(name) => {
            hash_tag(h, 1);
            update_len_prefixed(h, name.as_bytes());
        }
        GrammarSourceKind::ScannerMachine(name) => {
            hash_tag(h, 2);
            update_len_prefixed(h, name.as_bytes());
        }
        GrammarSourceKind::Bytes => hash_tag(h, 3),
    }
}

fn hash_token_spec(h: &mut blake3::Hasher, tok: &CoreTokenSpec) {
    update_len_prefixed(h, tok.name.as_bytes());
    hash_type_expr(h, &tok.ty);
    update_len_prefixed(h, tok.pattern.as_bytes());
    update_len_prefixed(h, tok.scope.as_bytes());
    h.update(&[u8::from(tok.is_skip)]);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_assoc(h: &mut blake3::Hasher, assoc: Assoc) {
    let tag = match assoc {
        Assoc::Left => 0_u8,
        Assoc::Right => 1,
        Assoc::NonAssoc => 2,
    };
    h.update(&[tag]);
}

fn hash_grammar_rule(h: &mut blake3::Hasher, rule: &CoreGrammarRule) {
    hash_usize(h, rule.level);
    hash_assoc(h, rule.assoc);
    hash_usize(h, rule.items.len());
    for item in &rule.items {
        hash_grammar_item(h, item);
    }
    hash_grammar_rhs(h, &rule.rhs);
    match &rule.guard {
        Some(expr) => {
            hash_tag(h, 1);
            hash_expr_span_free(h, expr);
        }
        None => hash_tag(h, 0),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_grammar_repeat(h: &mut blake3::Hasher, repeat: &GrammarRepeat) {
    match repeat {
        GrammarRepeat::One => hash_tag(h, 0),
        GrammarRepeat::Opt => hash_tag(h, 1),
        GrammarRepeat::Many0 => hash_tag(h, 2),
        GrammarRepeat::Many1 => hash_tag(h, 3),
        GrammarRepeat::Sep0(sep) => {
            hash_tag(h, 4);
            update_len_prefixed(h, sep.as_bytes());
        }
        GrammarRepeat::Sep1(sep) => {
            hash_tag(h, 5);
            update_len_prefixed(h, sep.as_bytes());
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_byte_read_kind(h: &mut blake3::Hasher, kind: ByteReadKind) {
    let tag = match kind {
        ByteReadKind::U8 => 0_u8,
        ByteReadKind::U16Be => 1,
        ByteReadKind::U16Le => 2,
        ByteReadKind::U32Be => 3,
        ByteReadKind::U32Le => 4,
        ByteReadKind::Take => 5,
    };
    h.update(&[tag]);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_grammar_item(h: &mut blake3::Hasher, item: &GrammarItem) {
    match item {
        GrammarItem::Lit(lit) => {
            h.update(&[0]);
            update_len_prefixed(h, lit.as_bytes());
        }
        GrammarItem::TokCap { tok_name, var } => {
            h.update(&[1]);
            update_len_prefixed(h, tok_name.as_bytes());
            update_len_prefixed(h, var.as_bytes());
        }
        GrammarItem::TokVariant {
            enum_name,
            variant,
            vars,
        } => {
            h.update(&[2]);
            update_len_prefixed(h, enum_name.as_bytes());
            update_len_prefixed(h, variant.as_bytes());
            hash_usize(h, vars.len());
            for v in vars {
                update_len_prefixed(h, v.as_bytes());
            }
        }
        GrammarItem::ByteRead {
            var,
            kind,
            len_expr,
        } => {
            h.update(&[3]);
            update_len_prefixed(h, var.as_bytes());
            hash_byte_read_kind(h, *kind);
            match len_expr {
                Some(expr) => {
                    hash_tag(h, 1);
                    hash_expr_span_free(h, expr);
                }
                None => hash_tag(h, 0),
            }
        }
        GrammarItem::NonTerm(var) => {
            h.update(&[4]);
            update_len_prefixed(h, var.as_bytes());
        }
        GrammarItem::TypedNonTerm {
            var,
            nonterm,
            args,
            repeat,
        } => {
            h.update(&[5]);
            update_len_prefixed(h, var.as_bytes());
            update_len_prefixed(h, nonterm.as_bytes());
            hash_usize(h, args.len());
            for arg in args {
                hash_expr_span_free(h, arg);
            }
            hash_grammar_repeat(h, repeat);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_grammar_rhs(h: &mut blake3::Hasher, rhs: &GrammarRhs) {
    match rhs {
        GrammarRhs::Ctor {
            enum_name,
            variant,
            args,
        } => {
            h.update(&[0]);
            update_len_prefixed(h, enum_name.as_bytes());
            update_len_prefixed(h, variant.as_bytes());
            hash_usize(h, args.len());
            for a in args {
                update_len_prefixed(h, a.as_bytes());
            }
        }
        GrammarRhs::UnitCtor { enum_name, variant } => {
            h.update(&[1]);
            update_len_prefixed(h, enum_name.as_bytes());
            update_len_prefixed(h, variant.as_bytes());
        }
        GrammarRhs::BracketVar(var) => {
            h.update(&[2]);
            update_len_prefixed(h, var.as_bytes());
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_type_expr(h: &mut blake3::Hasher, ty: &TypeExpr) {
    match ty {
        TypeExpr::Unit => hash_tag(h, 0),
        TypeExpr::Bool => hash_tag(h, 1),
        TypeExpr::U8 => hash_tag(h, 2),
        TypeExpr::U16 => hash_tag(h, 3),
        TypeExpr::U32 => hash_tag(h, 4),
        TypeExpr::U64 => hash_tag(h, 5),
        TypeExpr::I64 => hash_tag(h, 6),
        TypeExpr::U256 => hash_tag(h, 7),
        TypeExpr::Int => hash_tag(h, 8),
        TypeExpr::Str => hash_tag(h, 9),
        TypeExpr::Bytes => hash_tag(h, 10),
        TypeExpr::Option(inner) => {
            hash_tag(h, 11);
            hash_type_expr(h, inner);
        }
        TypeExpr::Result(ok, err) => {
            hash_tag(h, 12);
            hash_type_expr(h, ok);
            hash_type_expr(h, err);
        }
        TypeExpr::List(inner) => {
            hash_tag(h, 13);
            hash_type_expr(h, inner);
        }
        TypeExpr::Trace(inner) => {
            hash_tag(h, 14);
            hash_type_expr(h, inner);
        }
        TypeExpr::Map(k, v) => {
            hash_tag(h, 15);
            hash_type_expr(h, k);
            hash_type_expr(h, v);
        }
        TypeExpr::Set(inner) => {
            hash_tag(h, 16);
            hash_type_expr(h, inner);
        }
        TypeExpr::Pool(inner) => {
            hash_tag(h, 17);
            hash_type_expr(h, inner);
        }
        TypeExpr::Tuple(a, b, more) => {
            hash_tag2(h, 18, *more);
            hash_type_expr(h, a);
            hash_type_expr(h, b);
        }
        TypeExpr::Named(name, args) => {
            hash_tag(h, 19);
            update_len_prefixed(h, name.as_bytes());
            hash_usize(h, args.len());
            for a in args {
                hash_type_expr(h, a);
            }
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_field_pat_span_free(h: &mut blake3::Hasher, fp: &FieldPat) {
    match fp {
        FieldPat::Named(name, pat) => {
            hash_tag(h, 0);
            update_len_prefixed(h, name.as_bytes());
            hash_pat_span_free(h, pat);
        }
        FieldPat::Shorthand(name) => {
            hash_tag(h, 1);
            update_len_prefixed(h, name.as_bytes());
        }
        FieldPat::Rest => hash_tag(h, 2),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_bit_field_span_free(h: &mut blake3::Hasher, bf: &BitField) {
    match bf {
        BitField::Lit {
            value,
            width,
            span: _,
        } => {
            h.update(&[0]);
            h.update(&value.to_le_bytes());
            h.update(&width.to_le_bytes());
        }
        BitField::Var {
            name,
            width,
            span: _,
        } => {
            h.update(&[1]);
            update_len_prefixed(h, name.as_bytes());
            h.update(&width.to_le_bytes());
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive span-free structural hasher over every Pat variant"
)]
#[deny(clippy::wildcard_enum_match_arm)]
fn hash_pat_span_free(h: &mut blake3::Hasher, pat: &Pat) {
    match pat {
        Pat::Wild(_) => hash_tag(h, 0),
        Pat::Int(n, _) => {
            hash_tag(h, 1);
            h.update(&n.to_le_bytes());
        }
        Pat::BigInt(n, _) => {
            hash_tag(h, 2);
            update_len_prefixed(h, n.as_bytes());
        }
        Pat::Bool(b, _) => hash_tag2(h, 3, *b),
        Pat::Str(s, _) => {
            hash_tag(h, 4);
            update_len_prefixed(h, s.as_bytes());
        }
        Pat::Var(v, _) => {
            hash_tag(h, 5);
            update_len_prefixed(h, v.as_bytes());
        }
        Pat::At(v, inner, _) => {
            hash_tag(h, 6);
            update_len_prefixed(h, v.as_bytes());
            hash_pat_span_free(h, inner);
        }
        Pat::Or(a, b, _) => {
            hash_tag(h, 7);
            hash_pat_span_free(h, a);
            hash_pat_span_free(h, b);
        }
        Pat::Some(p, _) => {
            hash_tag(h, 8);
            hash_pat_span_free(h, p);
        }
        Pat::None(_) => hash_tag(h, 9),
        Pat::Ok(p, _) => {
            hash_tag(h, 10);
            hash_pat_span_free(h, p);
        }
        Pat::Err(p, _) => {
            hash_tag(h, 11);
            hash_pat_span_free(h, p);
        }
        Pat::Tuple(a, b, _) => {
            hash_tag(h, 12);
            hash_pat_span_free(h, a);
            hash_pat_span_free(h, b);
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            span: _,
        } => {
            hash_tag(h, 13);
            update_len_prefixed(h, enum_name.as_bytes());
            update_len_prefixed(h, variant.as_bytes());
            hash_usize(h, args.len());
            for a in args {
                hash_pat_span_free(h, a);
            }
        }
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span: _,
        } => {
            hash_tag(h, 14);
            update_len_prefixed(h, enum_name.as_bytes());
            update_len_prefixed(h, variant.as_bytes());
            hash_usize(h, fields.len());
            for f in fields {
                hash_field_pat_span_free(h, f);
            }
        }
        Pat::Struct {
            name,
            fields,
            span: _,
        } => {
            hash_tag(h, 15);
            update_opt_len_prefixed(h, name.as_deref());
            hash_usize(h, fields.len());
            for f in fields {
                hash_field_pat_span_free(h, f);
            }
        }
        Pat::Bits(bfs, _) => {
            hash_tag(h, 16);
            hash_usize(h, bfs.len());
            for bf in bfs {
                hash_bit_field_span_free(h, bf);
            }
        }
        Pat::ListEmpty(_) => hash_tag(h, 17),
        Pat::ListSingle(p, _) => {
            hash_tag(h, 18);
            hash_pat_span_free(h, p);
        }
        Pat::ListCons {
            head,
            tail,
            span: _,
        } => {
            hash_tag(h, 19);
            hash_pat_span_free(h, head);
            hash_pat_span_free(h, tail);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_state_pat_span_free(h: &mut blake3::Hasher, sp: &StatePat) {
    match sp {
        StatePat::Unit(name) => {
            h.update(&[0]);
            update_len_prefixed(h, name.as_bytes());
        }
        StatePat::Tuple(name, args) => {
            h.update(&[1]);
            update_len_prefixed(h, name.as_bytes());
            hash_usize(h, args.len());
            for a in args {
                hash_pat_span_free(h, a);
            }
        }
        StatePat::Struct(name, fields) => {
            h.update(&[2]);
            update_len_prefixed(h, name.as_bytes());
            hash_usize(h, fields.len());
            for f in fields {
                hash_field_pat_span_free(h, f);
            }
        }
    }
}

fn hash_hook_bind_span_free(h: &mut blake3::Hasher, hb: &HookBind) {
    update_len_prefixed(h, hb.hook.as_bytes());
    update_len_prefixed(h, hb.op.as_bytes());
    hash_usize(h, hb.args.len());
    for a in &hb.args {
        hash_expr_span_free(h, a);
    }
    hash_expr_span_free(h, &hb.result);
}

fn hash_handle_arm_span_free(h: &mut blake3::Hasher, arm: &HandleArm) {
    hash_state_pat_span_free(h, &arm.state_pat);
    update_len_prefixed(h, arm.rule_name.as_bytes());
    hash_expr_span_free(h, &arm.arg);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_query_clause_span_free(h: &mut blake3::Hasher, clause: &QueryClause) {
    match clause {
        QueryClause::Requires(expr, _) => {
            h.update(&[0]);
            hash_expr_span_free(h, expr);
        }
        QueryClause::RequiresForall {
            var,
            list_id,
            pred,
            span: _,
        } => {
            h.update(&[1]);
            update_len_prefixed(h, var.as_bytes());
            update_len_prefixed(h, list_id.as_bytes());
            hash_expr_span_free(h, pred);
        }
        QueryClause::Let(pat, expr, _) => {
            h.update(&[2]);
            hash_pat_span_free(h, pat);
            hash_expr_span_free(h, expr);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_unop(h: &mut blake3::Hasher, op: UnOp) {
    let tag = match op {
        UnOp::Not => 0_u8,
        UnOp::Neg => 1,
    };
    h.update(&[tag]);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn hash_binop(h: &mut blake3::Hasher, op: BinOp) {
    let tag = match op {
        BinOp::Add => 0_u8,
        BinOp::Sub => 1,
        BinOp::Mul => 2,
        BinOp::Div => 3,
        BinOp::Rem => 4,
        BinOp::BitAnd => 5,
        BinOp::BitOr => 6,
        BinOp::BitXor => 7,
        BinOp::Shl => 8,
        BinOp::Shr => 9,
        BinOp::Concat => 10,
        BinOp::Eq => 11,
        BinOp::Ne => 12,
        BinOp::Lt => 13,
        BinOp::Le => 14,
        BinOp::Gt => 15,
        BinOp::Ge => 16,
        BinOp::And => 17,
        BinOp::Or => 18,
        BinOp::Implies => 19,
    };
    h.update(&[tag]);
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive span-free structural hasher over every Expr variant"
)]
#[deny(clippy::wildcard_enum_match_arm)]
fn hash_expr_span_free(h: &mut blake3::Hasher, expr: &Expr) {
    match expr {
        Expr::Unit(_) => hash_tag(h, 0),
        Expr::Int(n, _) => {
            hash_tag(h, 1);
            h.update(&n.to_le_bytes());
        }
        Expr::BigInt(n, _) => {
            hash_tag(h, 2);
            update_len_prefixed(h, n.as_bytes());
        }
        Expr::Bool(b, _) => hash_tag2(h, 3, *b),
        Expr::Str(s, _) => {
            hash_tag(h, 4);
            update_len_prefixed(h, s.as_bytes());
        }
        Expr::Var(v, _) => {
            hash_tag(h, 5);
            update_len_prefixed(h, v.as_bytes());
        }
        Expr::Tuple(a, b, _) => {
            hash_tag(h, 6);
            hash_expr_span_free(h, a);
            hash_expr_span_free(h, b);
        }
        Expr::Forall {
            var,
            list_id,
            pred,
            span: _,
        } => {
            hash_tag(h, 7);
            update_len_prefixed(h, var.as_bytes());
            update_len_prefixed(h, list_id.as_bytes());
            hash_expr_span_free(h, pred);
        }
        Expr::Exists {
            var,
            list_id,
            pred,
            span: _,
        } => {
            hash_tag(h, 8);
            update_len_prefixed(h, var.as_bytes());
            update_len_prefixed(h, list_id.as_bytes());
            hash_expr_span_free(h, pred);
        }
        Expr::Some(e, _) => {
            hash_tag(h, 9);
            hash_expr_span_free(h, e);
        }
        Expr::None(_) => hash_tag(h, 10),
        Expr::Ok(e, _) => {
            hash_tag(h, 11);
            hash_expr_span_free(h, e);
        }
        Expr::Err(e, _) => {
            hash_tag(h, 12);
            hash_expr_span_free(h, e);
        }
        Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            span: _,
        } => {
            h.update(&[13]);
            update_len_prefixed(h, machine.as_bytes());
            hash_usize(h, fields.len());
            for (k, v) in fields {
                update_len_prefixed(h, k.as_bytes());
                hash_expr_span_free(h, v);
            }
            hash_usize(h, hook_binds.len());
            for hb in hook_binds {
                hash_hook_bind_span_free(h, hb);
            }
        }
        Expr::MachineRun {
            machine,
            fields,
            handle_arms,
            hook_binds,
            span: _,
        } => {
            h.update(&[14]);
            update_len_prefixed(h, machine.as_bytes());
            hash_usize(h, fields.len());
            for (k, v) in fields {
                update_len_prefixed(h, k.as_bytes());
                hash_expr_span_free(h, v);
            }
            hash_usize(h, handle_arms.len());
            for arm in handle_arms {
                hash_handle_arm_span_free(h, arm);
            }
            hash_usize(h, hook_binds.len());
            for hb in hook_binds {
                hash_hook_bind_span_free(h, hb);
            }
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            span: _,
        } => {
            h.update(&[15]);
            hash_expr_span_free(h, list);
            hash_expr_span_free(h, init);
            update_len_prefixed(h, acc_var.as_bytes());
            update_len_prefixed(h, elem_var.as_bytes());
            hash_expr_span_free(h, body);
        }
        Expr::QualCall {
            ns,
            op,
            args,
            span: _,
        } => {
            h.update(&[16]);
            update_len_prefixed(h, ns.as_bytes());
            update_len_prefixed(h, op.as_bytes());
            match args {
                Some(xs) => {
                    hash_tag(h, 1);
                    hash_usize(h, xs.len());
                    for a in xs {
                        hash_expr_span_free(h, a);
                    }
                }
                None => hash_tag(h, 0),
            }
        }
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            span: _,
        } => {
            h.update(&[17]);
            update_len_prefixed(h, enum_name.as_bytes());
            update_len_prefixed(h, variant.as_bytes());
            hash_usize(h, fields.len());
            for (k, v) in fields {
                update_len_prefixed(h, k.as_bytes());
                hash_expr_span_free(h, v);
            }
        }
        Expr::StructLit {
            name,
            base,
            fields,
            span: _,
        } => {
            h.update(&[18]);
            update_len_prefixed(h, name.as_bytes());
            match base {
                Some(b) => {
                    hash_tag(h, 1);
                    hash_expr_span_free(h, b);
                }
                None => hash_tag(h, 0),
            }
            hash_usize(h, fields.len());
            for (k, v) in fields {
                update_len_prefixed(h, k.as_bytes());
                hash_expr_span_free(h, v);
            }
        }
        Expr::List(xs, _) => {
            h.update(&[19]);
            hash_usize(h, xs.len());
            for x in xs {
                hash_expr_span_free(h, x);
            }
        }
        Expr::ListCons {
            head,
            tail,
            span: _,
        } => {
            h.update(&[20]);
            hash_expr_span_free(h, head);
            hash_expr_span_free(h, tail);
        }
        Expr::Call {
            callee,
            args,
            span: _,
        } => {
            h.update(&[21]);
            update_len_prefixed(h, callee.as_bytes());
            hash_usize(h, args.len());
            for a in args {
                hash_expr_span_free(h, a);
            }
        }
        Expr::MethodCall {
            base,
            method,
            args,
            span: _,
        } => {
            h.update(&[22]);
            hash_expr_span_free(h, base);
            update_len_prefixed(h, method.as_bytes());
            hash_usize(h, args.len());
            for a in args {
                hash_expr_span_free(h, a);
            }
        }
        Expr::Field {
            base,
            field,
            span: _,
        } => {
            h.update(&[23]);
            hash_expr_span_free(h, base);
            update_len_prefixed(h, field.as_bytes());
        }
        Expr::Try(e, _) => {
            h.update(&[24]);
            hash_expr_span_free(h, e);
        }
        Expr::Assert {
            cond,
            rest,
            span: _,
        } => {
            h.update(&[25]);
            hash_expr_span_free(h, cond);
            match rest {
                Some(r) => {
                    hash_tag(h, 1);
                    hash_expr_span_free(h, r);
                }
                None => hash_tag(h, 0),
            }
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span: _,
        } => {
            h.update(&[26]);
            hash_pat_span_free(h, pat);
            match ty {
                Some(t) => {
                    hash_tag(h, 1);
                    hash_type_expr(h, t);
                }
                None => hash_tag(h, 0),
            }
            hash_expr_span_free(h, value);
            hash_expr_span_free(h, body);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            span: _,
        } => {
            h.update(&[27]);
            hash_expr_span_free(h, cond);
            hash_expr_span_free(h, then_br);
            hash_expr_span_free(h, else_br);
        }
        Expr::Match {
            scrutinee,
            arms,
            span: _,
        } => {
            h.update(&[28]);
            hash_expr_span_free(h, scrutinee);
            hash_usize(h, arms.len());
            for (p, e) in arms {
                hash_pat_span_free(h, p);
                hash_expr_span_free(h, e);
            }
        }
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            span: _,
        } => {
            h.update(&[29]);
            hash_expr_span_free(h, trace);
            update_len_prefixed(h, s1.as_bytes());
            update_len_prefixed(h, mid.as_bytes());
            update_len_prefixed(h, s2.as_bytes());
            hash_usize(h, clauses.len());
            for c in clauses {
                hash_query_clause_span_free(h, c);
            }
            hash_expr_span_free(h, then_br);
            hash_expr_span_free(h, else_br);
        }
        Expr::Unary {
            op,
            expr: inner,
            span: _,
        } => {
            h.update(&[30]);
            hash_unop(h, *op);
            hash_expr_span_free(h, inner);
        }
        Expr::Binary {
            op,
            lhs,
            rhs,
            span: _,
        } => {
            h.update(&[31]);
            hash_binop(h, *op);
            hash_expr_span_free(h, lhs);
            hash_expr_span_free(h, rhs);
        }
        Expr::IsPat {
            expr: inner,
            pat,
            span: _,
        } => {
            h.update(&[32]);
            hash_expr_span_free(h, inner);
            hash_pat_span_free(h, pat);
        }
        Expr::Discard(e, _) => {
            h.update(&[33]);
            hash_expr_span_free(h, e);
        }
        Expr::Lambda {
            params,
            body,
            span: _,
        } => {
            h.update(&[34]);
            hash_usize(h, params.len());
            for p in params {
                hash_pat_span_free(h, p);
            }
            hash_expr_span_free(h, body);
        }
        Expr::HandleEffect {
            expr: inner,
            handlers,
            span: _,
        } => {
            h.update(&[35]);
            hash_expr_span_free(h, inner);
            hash_usize(h, handlers.len());
            for (eff, h_expr) in handlers {
                update_len_prefixed(h, eff.as_bytes());
                hash_expr_span_free(h, h_expr);
            }
        }
    }
}

/// Symbol in a desugared CFG production.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CfgSym {
    /// Terminal index into [`CfgGrammar::terms`] (`0` = EOF `$`).
    Term(usize),
    /// Nonterminal index into [`CfgGrammar::nonterms`] (`0` = augmented `$Start`, `1` = start NT).
    NonTerm(usize),
}

/// Terminal kind in a desugared CFG.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CfgTerm {
    /// End-of-input sentinel `$`.
    Eof,
    /// Exact string literal keyword/operator/delimiter (e.g. `"fn"`, `"+"`, `"("`).
    Lit(String),
    /// Named lexical token class (e.g. `Num`, `Ident`, `StrLit`).
    Tok(String),
}

impl CfgTerm {
    /// Human-readable display form for diagnostics and ambiguity witnesses.
    #[must_use]
    pub fn display(&self) -> String {
        match self {
            Self::Eof => "$".to_owned(),
            Self::Lit(s) => format!("\"{s}\""),
            Self::Tok(t) => t.clone(),
        }
    }
}

/// Nonterminal metadata in a desugared CFG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfgNonTerm {
    /// Nonterminal name (user name or synthetic `__opt_*` / `__many0_*` / ...).
    pub name: String,
    /// Target AST type string (`""` for synthetic EBNF wrappers).
    pub ast_ty: String,
    /// Synthetic EBNF descriptor used so `check_ll1` handles left-recursive LR list sugar accurately.
    pub ebnf_kind: EbnfNtKind,
}

/// Marks whether a CFG nonterminal is user-defined or an EBNF desugaring helper.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EbnfNtKind {
    /// Normal user-declared nonterminal (or `$Start`).
    User,
    /// Optional `X?`.
    Opt,
    /// Zero-or-more `X*` (left-recursive for LR, element sym stored).
    Many0(CfgSym),
    /// One-or-more `X+` (left-recursive for LR, element sym stored).
    Many1(CfgSym),
    /// Zero-or-more separated `X(sep)*` (delegates to `Sep1`).
    Sep0(usize),
    /// One-or-more separated `X(sep)+` (left-recursive for LR, `(elem, sep_term)` stored).
    Sep1(CfgSym, usize),
}

/// Semantic reduction action attached to each CFG production.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CfgAction {
    /// Augmented start production `$Start -> StartNt`.
    Accept,
    /// User-declared production `items => rhs`.
    UserRule {
        /// AST constructor or bracket pass-through variable.
        rhs: GrammarRhs,
        /// For `Ctor { args, .. }`: index into production RHS for each argument.
        /// For `BracketVar(_)`: single-element vec with the pass-through RHS slot.
        /// For `UnitCtor`: empty.
        arg_slots: Vec<usize>,
    },
    /// `Opt -> ε` (`Option::None`).
    OptNone,
    /// `Opt -> X` (`Option::Some(slot[0])`).
    OptSome,
    /// `List -> ε` (`[]`).
    ListEmpty,
    /// `List -> X` (`[slot[0]]`).
    ListSingle,
    /// `List -> List X` (push `slot[1]` onto list `slot[0]`).
    ListPush,
    /// `List -> List sep X` (push `slot[2]` onto list `slot[0]`).
    ListSepPush,
    /// `A -> B` pass-through (`slot[0]`).
    PassThrough,
}

/// Single CFG production in [`CfgGrammar`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfgProd {
    /// LHS nonterminal index.
    pub lhs: usize,
    /// RHS symbol sequence.
    pub rhs: Vec<CfgSym>,
    /// Precedence level (`0` = unranked, `1` = tightest .. `N` = loosest).
    pub level: usize,
    /// Associativity for equal-level shift/reduce resolution.
    pub assoc: Assoc,
    /// Human-readable production label for conflict reports.
    pub label: String,
    /// Reduction action for runtime execution.
    pub action: CfgAction,
}

/// Complete desugared multi-nonterminal CFG.
#[derive(Debug, Clone)]
pub struct CfgGrammar {
    /// Nonterminals (`0` = `$Start`, `1` = grammar start nonterminal).
    pub nonterms: Vec<CfgNonTerm>,
    /// Terminals (`0` = `$` EOF).
    pub terms: Vec<CfgTerm>,
    /// Lookup from literal text to terminal index.
    pub lit_to_term: BTreeMap<String, usize>,
    /// Lookup from token name to terminal index.
    pub tok_to_term: BTreeMap<String, usize>,
    /// Productions (`0` = `$Start -> StartNt`).
    pub prods: Vec<CfgProd>,
    /// Nullable flag per nonterminal.
    pub nullable: Vec<bool>,
    /// `FIRST(nt)` terminal indices per nonterminal.
    pub first: Vec<BTreeSet<usize>>,
    /// `FOLLOW(nt)` terminal indices per nonterminal.
    pub follow: Vec<BTreeSet<usize>>,
}

/// Action cell in an `LALR(1)` parse table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LrAction {
    /// Shift token and push target state.
    Shift(usize),
    /// Reduce by production index.
    Reduce(usize),
    /// Accept input (`$Start` reduced at EOF).
    Accept,
    /// Explicit non-associative syntax error.
    NonAssocError,
}

/// Compiled `LALR(1)` automaton and parse table for a [`CfgGrammar`].
#[derive(Debug, Clone)]
pub struct LrTable {
    /// Desugared CFG.
    pub cfg: CfgGrammar,
    /// Number of `LALR(1)` states.
    pub state_count: usize,
    /// Action table: `actions[state][term_idx]`.
    pub actions: Vec<BTreeMap<usize, LrAction>>,
    /// Goto table: `gotos[state][nt_idx]`.
    pub gotos: Vec<BTreeMap<usize, usize>>,
    /// Unresolved shift/reduce and reduce/reduce conflicts.
    pub conflicts: Vec<String>,
    /// Per-state lexical determinism clashes (Van Wyk GPCE '07).
    pub lexical_clashes: Vec<String>,
    /// Whether the grammar satisfies `LL(1)`.
    pub is_ll1: bool,
}

impl LrTable {
    /// Deterministic list of `(prod_idx, canonical_key)` for every user-declared grammar production.
    #[must_use]
    pub fn user_production_keys(&self, grammar_name: &str) -> Vec<(usize, String)> {
        self.cfg
            .prods
            .iter()
            .enumerate()
            .filter(|(_, p)| matches!(p.action, CfgAction::UserRule { .. }))
            .map(|(idx, p)| (idx, format!("grammar::{grammar_name}::{}", p.label)))
            .collect()
    }
}

/// Lower a [`CoreGrammar`] (single- or multi-nonterminal) into a [`CfgGrammar`].
#[must_use]
#[expect(clippy::too_many_lines, reason = "lowers single- and multi-nonterminal grammars + EBNF into CFG")]
pub fn lower_to_cfg(grammar: &CoreGrammar) -> CfgGrammar {
    let mut nonterms = vec![CfgNonTerm {
        name: "$Start".to_owned(),
        ast_ty: grammar.ast_ty.clone(),
        ebnf_kind: EbnfNtKind::User,
    }];
    let mut nt_index: BTreeMap<String, usize> = BTreeMap::new();
    for nt in &grammar.nonterms {
        let idx = nonterms.len();
        nt_index.insert(nt.name.clone(), idx);
        nonterms.push(CfgNonTerm {
            name: nt.name.clone(),
            ast_ty: nt.ast_ty.clone(),
            ebnf_kind: EbnfNtKind::User,
        });
    }

    let mut terms = vec![CfgTerm::Eof];
    let mut lit_to_term: BTreeMap<String, usize> = BTreeMap::new();
    let mut tok_to_term: BTreeMap<String, usize> = BTreeMap::new();

    let intern_lit = |lit: &str,
                      terms: &mut Vec<CfgTerm>,
                      lit_to_term: &mut BTreeMap<String, usize>|
     -> usize {
        if let Some(&idx) = lit_to_term.get(lit) {
            idx
        } else {
            let idx = terms.len();
            terms.push(CfgTerm::Lit(lit.to_owned()));
            lit_to_term.insert(lit.to_owned(), idx);
            idx
        }
    };
    let intern_tok = |tok: &str,
                      terms: &mut Vec<CfgTerm>,
                      tok_to_term: &mut BTreeMap<String, usize>|
     -> usize {
        if let Some(&idx) = tok_to_term.get(tok) {
            idx
        } else {
            let idx = terms.len();
            terms.push(CfgTerm::Tok(tok.to_owned()));
            tok_to_term.insert(tok.to_owned(), idx);
            idx
        }
    };

    let mut prods = vec![CfgProd {
        lhs: 0,
        rhs: vec![CfgSym::NonTerm(1)],
        level: 0,
        assoc: Assoc::Right,
        label: "$Start -> Start".to_owned(),
        action: CfgAction::Accept,
    }];

    // Cache synthetic EBNF helper nonterminals by key so identical `Param,*` share one nonterminal
    let mut synth_cache: BTreeMap<String, usize> = BTreeMap::new();
    let mut synth_prods: Vec<CfgProd> = Vec::new();

    for (nt_pos, nt) in grammar.nonterms.iter().enumerate() {
        let cur_nt = nt_pos + 1;
        for rule in &nt.rules {
            let mut rhs = Vec::with_capacity(rule.items.len());
            let mut var_slots: BTreeMap<&str, usize> = BTreeMap::new();
            for (slot, item) in rule.items.iter().enumerate() {
                match item {
                    GrammarItem::Lit(lit) => {
                        let tid = intern_lit(lit, &mut terms, &mut lit_to_term);
                        rhs.push(CfgSym::Term(tid));
                    }
                    GrammarItem::TokCap { tok_name, var } => {
                        let tid = intern_tok(tok_name, &mut terms, &mut tok_to_term);
                        rhs.push(CfgSym::Term(tid));
                        var_slots.insert(var.as_str(), slot);
                    }
                    GrammarItem::TokVariant {
                        enum_name,
                        variant,
                        vars,
                    } => {
                        let key = format!("{enum_name}::{variant}");
                        let tid = intern_tok(&key, &mut terms, &mut tok_to_term);
                        rhs.push(CfgSym::Term(tid));
                        if let Some(first_var) = vars.first() {
                            var_slots.insert(first_var.as_str(), slot);
                        }
                    }
                    GrammarItem::ByteRead { var, kind, .. } => {
                        let key = format!("Bytes::{kind:?}");
                        let tid = intern_tok(&key, &mut terms, &mut tok_to_term);
                        rhs.push(CfgSym::Term(tid));
                        var_slots.insert(var.as_str(), slot);
                    }
                    GrammarItem::NonTerm(var) => {
                        rhs.push(CfgSym::NonTerm(cur_nt));
                        var_slots.insert(var.as_str(), slot);
                    }
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat,
                        ..
                    } => {
                        let base_sym = if let Some(&target_nt) = nt_index.get(nonterm) {
                            CfgSym::NonTerm(target_nt)
                        } else {
                            let tid = intern_tok(nonterm, &mut terms, &mut tok_to_term);
                            CfgSym::Term(tid)
                        };
                        let sym = lower_repeat(
                            nonterm,
                            base_sym,
                            repeat,
                            &mut nonterms,
                            &mut terms,
                            &mut lit_to_term,
                            &mut synth_cache,
                            &mut synth_prods,
                        );
                        rhs.push(sym);
                        var_slots.insert(var.as_str(), slot);
                    }
                }
            }

            let arg_slots = match &rule.rhs {
                GrammarRhs::Ctor { args, .. } => args
                    .iter()
                    .filter_map(|a| var_slots.get(a.as_str()).copied())
                    .collect(),
                GrammarRhs::BracketVar(v) => var_slots.get(v.as_str()).copied().into_iter().collect(),
                GrammarRhs::UnitCtor { .. } => Vec::new(),
            };

            prods.push(CfgProd {
                lhs: cur_nt,
                rhs,
                level: rule.level,
                assoc: rule.assoc,
                label: format_rule_label(&nt.name, rule),
                action: CfgAction::UserRule {
                    rhs: rule.rhs.clone(),
                    arg_slots,
                },
            });
        }
    }
    prods.extend(synth_prods);

    let (nullable, first) = compute_nullable_and_first(nonterms.len(), &prods);
    let follow = compute_follow(nonterms.len(), &prods, &nullable, &first);

    CfgGrammar {
        nonterms,
        terms,
        lit_to_term,
        tok_to_term,
        prods,
        nullable,
        first,
        follow,
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "EBNF lowering helper mutating CFG symbol tables"
)]
fn lower_repeat(
    base_name: &str,
    base_sym: CfgSym,
    repeat: &GrammarRepeat,
    nonterms: &mut Vec<CfgNonTerm>,
    terms: &mut Vec<CfgTerm>,
    lit_to_term: &mut BTreeMap<String, usize>,
    synth_cache: &mut BTreeMap<String, usize>,
    synth_prods: &mut Vec<CfgProd>,
) -> CfgSym {
    match repeat {
        GrammarRepeat::One => base_sym,
        GrammarRepeat::Opt => {
            let key = format!("__opt_{base_name}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Opt,
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: Vec::new(),
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> ε"),
                action: CfgAction::OptNone,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {base_name}"),
                action: CfgAction::OptSome,
            });
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Many0 => {
            let key = format!("__many0_{base_name}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Many0(base_sym),
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: Vec::new(),
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> ε"),
                action: CfgAction::ListEmpty,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![CfgSym::NonTerm(id), base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {key} {base_name}"),
                action: CfgAction::ListPush,
            });
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Many1 => {
            let key = format!("__many1_{base_name}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Many1(base_sym),
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {base_name}"),
                action: CfgAction::ListSingle,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![CfgSym::NonTerm(id), base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {key} {base_name}"),
                action: CfgAction::ListPush,
            });
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Sep1(sep) => {
            let id = ensure_sep1(
                base_name,
                base_sym,
                sep,
                nonterms,
                terms,
                lit_to_term,
                synth_cache,
                synth_prods,
            );
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Sep0(sep) => {
            let sep1_id = ensure_sep1(
                base_name,
                base_sym,
                sep,
                nonterms,
                terms,
                lit_to_term,
                synth_cache,
                synth_prods,
            );
            let key = format!("__sep0_{base_name}_{sep}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Sep0(sep1_id),
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: Vec::new(),
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> ε"),
                action: CfgAction::ListEmpty,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![CfgSym::NonTerm(sep1_id)],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> sep1"),
                action: CfgAction::PassThrough,
            });
            CfgSym::NonTerm(id)
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "EBNF separated-list lowering helper")]
fn ensure_sep1(
    base_name: &str,
    base_sym: CfgSym,
    sep: &str,
    nonterms: &mut Vec<CfgNonTerm>,
    terms: &mut Vec<CfgTerm>,
    lit_to_term: &mut BTreeMap<String, usize>,
    synth_cache: &mut BTreeMap<String, usize>,
    synth_prods: &mut Vec<CfgProd>,
) -> usize {
    let key = format!("__sep1_{base_name}_{sep}");
    if let Some(&id) = synth_cache.get(&key) {
        return id;
    }
    let sep_tid = if let Some(&idx) = lit_to_term.get(sep) {
        idx
    } else {
        let idx = terms.len();
        terms.push(CfgTerm::Lit(sep.to_owned()));
        lit_to_term.insert(sep.to_owned(), idx);
        idx
    };
    let id = nonterms.len();
    nonterms.push(CfgNonTerm {
        name: key.clone(),
        ast_ty: String::new(),
        ebnf_kind: EbnfNtKind::Sep1(base_sym, sep_tid),
    });
    synth_cache.insert(key.clone(), id);
    synth_prods.push(CfgProd {
        lhs: id,
        rhs: vec![base_sym],
        level: 0,
        assoc: Assoc::Right,
        label: format!("{key} -> {base_name}"),
        action: CfgAction::ListSingle,
    });
    synth_prods.push(CfgProd {
        lhs: id,
        rhs: vec![CfgSym::NonTerm(id), CfgSym::Term(sep_tid), base_sym],
        level: 0,
        assoc: Assoc::Right,
        label: format!("{key} -> {key} \"{sep}\" {base_name}"),
        action: CfgAction::ListSepPush,
    });
    id
}

/// Format a human-readable, deterministic production label for coverage and diagnostics.
#[must_use]
pub fn format_rule_label(nt_name: &str, rule: &CoreGrammarRule) -> String {
    let lhs: Vec<String> = rule
        .items
        .iter()
        .map(|it| match it {
            GrammarItem::Lit(s) => format!("\"{s}\""),
            GrammarItem::TokCap { tok_name, .. } => tok_name.clone(),
            GrammarItem::TokVariant {
                enum_name, variant, ..
            } => format!("{enum_name}::{variant}"),
            GrammarItem::ByteRead { kind, .. } => format!("Bytes::{kind:?}"),
            GrammarItem::NonTerm(v) => v.clone(),
            GrammarItem::TypedNonTerm {
                nonterm, repeat, ..
            } => match repeat {
                GrammarRepeat::One => nonterm.clone(),
                GrammarRepeat::Opt => format!("{nonterm}?"),
                GrammarRepeat::Many0 => format!("{nonterm}*"),
                GrammarRepeat::Many1 => format!("{nonterm}+"),
                GrammarRepeat::Sep0(s) if s == "," => format!("{nonterm},*"),
                GrammarRepeat::Sep1(s) if s == "," => format!("{nonterm},+"),
                GrammarRepeat::Sep0(s) => format!("{nonterm}(\"{s}\")*"),
                GrammarRepeat::Sep1(s) => format!("{nonterm}(\"{s}\")+"),
            },
        })
        .collect();
    let rhs = match &rule.rhs {
        GrammarRhs::Ctor { variant, .. } | GrammarRhs::UnitCtor { variant, .. } => variant.clone(),
        GrammarRhs::BracketVar(v) => v.clone(),
    };
    format!("{nt_name}: {} => {rhs}", lhs.join(" "))
}

fn compute_nullable_and_first(
    nt_count: usize,
    prods: &[CfgProd],
) -> (Vec<bool>, Vec<BTreeSet<usize>>) {
    let mut nullable = vec![false; nt_count];
    let mut first: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nt_count];
    loop {
        let mut changed = false;
        for p in prods {
            let mut all_null = true;
            for &sym in &p.rhs {
                match sym {
                    CfgSym::Term(t) => {
                        if first[p.lhs].insert(t) {
                            changed = true;
                        }
                        all_null = false;
                        break;
                    }
                    CfgSym::NonTerm(nt) => {
                        let to_add: Vec<usize> = first[nt].iter().copied().collect();
                        for t in to_add {
                            if first[p.lhs].insert(t) {
                                changed = true;
                            }
                        }
                        if !nullable[nt] {
                            all_null = false;
                            break;
                        }
                    }
                }
            }
            if all_null && !nullable[p.lhs] {
                nullable[p.lhs] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (nullable, first)
}

fn compute_follow(
    nt_count: usize,
    prods: &[CfgProd],
    nullable: &[bool],
    first: &[BTreeSet<usize>],
) -> Vec<BTreeSet<usize>> {
    let mut follow: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nt_count];
    follow[0].insert(0); // EOF in FOLLOW($Start)
    if nt_count > 1 {
        follow[1].insert(0); // EOF in FOLLOW(Start)
    }
    loop {
        let mut changed = false;
        for p in prods {
            for (idx, &sym) in p.rhs.iter().enumerate() {
                let CfgSym::NonTerm(target) = sym else {
                    continue;
                };
                let mut suffix_null = true;
                for &next in &p.rhs[idx + 1..] {
                    match next {
                        CfgSym::Term(t) => {
                            if follow[target].insert(t) {
                                changed = true;
                            }
                            suffix_null = false;
                            break;
                        }
                        CfgSym::NonTerm(nt) => {
                            let to_add: Vec<usize> = first[nt].iter().copied().collect();
                            for t in to_add {
                                if follow[target].insert(t) {
                                    changed = true;
                                }
                            }
                            if !nullable[nt] {
                                suffix_null = false;
                                break;
                            }
                        }
                    }
                }
                if suffix_null {
                    let parent_follow: Vec<usize> = follow[p.lhs].iter().copied().collect();
                    for t in parent_follow {
                        if follow[target].insert(t) {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    follow
}

fn first_of_seq(
    seq: &[CfgSym],
    nullable: &[bool],
    first: &[BTreeSet<usize>],
) -> (bool, BTreeSet<usize>) {
    let mut out = BTreeSet::new();
    let mut all_null = true;
    for &sym in seq {
        match sym {
            CfgSym::Term(t) => {
                out.insert(t);
                all_null = false;
                break;
            }
            CfgSym::NonTerm(nt) => {
                out.extend(first[nt].iter().copied());
                if !nullable[nt] {
                    all_null = false;
                    break;
                }
            }
        }
    }
    (all_null, out)
}

fn first_of_sym(sym: CfgSym, first: &[BTreeSet<usize>]) -> BTreeSet<usize> {
    match sym {
        CfgSym::Term(t) => BTreeSet::from([t]),
        CfgSym::NonTerm(nt) => first[nt].clone(),
    }
}

/// Exact `N`-nonterminal `LL(1)` check (handling synthetic left-recursive EBNF list helpers
/// via their equivalent right-recursive LL(1) condition).
#[must_use]
pub fn check_cfg_ll1(cfg: &CfgGrammar) -> bool {
    let mut by_lhs: Vec<Vec<usize>> = vec![Vec::new(); cfg.nonterms.len()];
    for (pidx, p) in cfg.prods.iter().enumerate().skip(1) {
        by_lhs[p.lhs].push(pidx);
    }

    for (nt_idx, nt) in cfg.nonterms.iter().enumerate().skip(1) {
        match nt.ebnf_kind {
            EbnfNtKind::Many0(elem) | EbnfNtKind::Many1(elem) => {
                let elem_first = first_of_sym(elem, &cfg.first);
                if elem_first.intersection(&cfg.follow[nt_idx]).next().is_some() {
                    return false;
                }
            }
            EbnfNtKind::Sep1(_, sep_tid) => {
                if cfg.follow[nt_idx].contains(&sep_tid) {
                    return false;
                }
            }
            EbnfNtKind::User | EbnfNtKind::Opt | EbnfNtKind::Sep0(_) => {
                let mut seen: BTreeSet<usize> = BTreeSet::new();
                for &pidx in &by_lhs[nt_idx] {
                    let p = &cfg.prods[pidx];
                    if matches!(p.rhs.first(), Some(&CfgSym::NonTerm(lhs)) if lhs == nt_idx) {
                        return false;
                    }
                    let (p_null, mut predict) =
                        first_of_seq(&p.rhs, &cfg.nullable, &cfg.first);
                    if p_null {
                        predict.extend(cfg.follow[nt_idx].iter().copied());
                    }
                    for t in predict {
                        if !seen.insert(t) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Lr0Item {
    prod_idx: usize,
    dot: usize,
}

fn lr0_closure(seed: BTreeSet<Lr0Item>, prods_by_lhs: &[Vec<usize>], prods: &[CfgProd]) -> BTreeSet<Lr0Item> {
    let mut items = seed;
    let mut queue: VecDeque<Lr0Item> = items.iter().copied().collect();
    while let Some(it) = queue.pop_front() {
        if let Some(&CfgSym::NonTerm(nt)) = prods[it.prod_idx].rhs.get(it.dot) {
            for &q in &prods_by_lhs[nt] {
                let cand = Lr0Item {
                    prod_idx: q,
                    dot: 0,
                };
                if items.insert(cand) {
                    queue.push_back(cand);
                }
            }
        }
    }
    items
}

/// Build the complete `LALR(1)` automaton, action/goto table, conflict list, and `LL(1)` check
/// for `grammar`.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "complete LALR(1) LR(0)-core construction, lookahead propagation, and precedence-aware action table"
)]
pub fn build_lalr1_table(grammar: &CoreGrammar) -> LrTable {
    const MAX_STATES: usize = 2048;

    let cfg = lower_to_cfg(grammar);
    let is_ll1 = check_cfg_ll1(&cfg);

    let mut prods_by_lhs: Vec<Vec<usize>> = vec![Vec::new(); cfg.nonterms.len()];
    for (pidx, p) in cfg.prods.iter().enumerate() {
        prods_by_lhs[p.lhs].push(pidx);
    }

    // 1. Build LR(0) state collection & transitions
    let s0 = lr0_closure(
        BTreeSet::from([Lr0Item {
            prod_idx: 0,
            dot: 0,
        }]),
        &prods_by_lhs,
        &cfg.prods,
    );
    let mut states: Vec<BTreeSet<Lr0Item>> = vec![s0.clone()];
    let mut state_map: BTreeMap<BTreeSet<Lr0Item>, usize> = BTreeMap::new();
    state_map.insert(s0, 0);
    let mut transitions: Vec<BTreeMap<CfgSym, usize>> = vec![BTreeMap::new()];
    let mut queue = VecDeque::from([0usize]);

    while let Some(sid) = queue.pop_front() {
        let mut by_sym: BTreeMap<CfgSym, BTreeSet<Lr0Item>> = BTreeMap::new();
        for &it in &states[sid] {
            if let Some(&sym) = cfg.prods[it.prod_idx].rhs.get(it.dot) {
                by_sym.entry(sym).or_default().insert(Lr0Item {
                    prod_idx: it.prod_idx,
                    dot: it.dot + 1,
                });
            }
        }
        let mut trans = BTreeMap::new();
        for (sym, seed) in by_sym {
            let closed = lr0_closure(seed, &prods_by_lhs, &cfg.prods);
            let target = if let Some(&existing) = state_map.get(&closed) {
                existing
            } else if states.len() < MAX_STATES {
                let next_id = states.len();
                state_map.insert(closed.clone(), next_id);
                states.push(closed);
                transitions.push(BTreeMap::new());
                queue.push_back(next_id);
                next_id
            } else {
                continue;
            };
            trans.insert(sym, target);
        }
        transitions[sid] = trans;
    }

    // 2. Exact LALR(1) lookahead propagation across LR(0) states until fixed point
    let mut lookaheads: Vec<BTreeMap<Lr0Item, BTreeSet<usize>>> =
        vec![BTreeMap::new(); states.len()];
    lookaheads[0]
        .entry(Lr0Item {
            prod_idx: 0,
            dot: 0,
        })
        .or_default()
        .insert(0); // `$` EOF

    loop {
        let mut changed = false;
        for sid in 0..states.len() {
            // In-state closure propagation
            let mut local_queue: VecDeque<Lr0Item> =
                lookaheads[sid].keys().copied().collect();
            while let Some(it) = local_queue.pop_front() {
                let p = &cfg.prods[it.prod_idx];
                if let Some(&CfgSym::NonTerm(nt)) = p.rhs.get(it.dot) {
                    let suffix = &p.rhs[it.dot + 1..];
                    let (suf_null, mut suf_first) =
                        first_of_seq(suffix, &cfg.nullable, &cfg.first);
                    if suf_null && let Some(item_las) = lookaheads[sid].get(&it) {
                        suf_first.extend(item_las.iter().copied());
                    }
                    if suf_first.is_empty() {
                        continue;
                    }
                    for &q in &prods_by_lhs[nt] {
                        let target = Lr0Item {
                            prod_idx: q,
                            dot: 0,
                        };
                        let entry = lookaheads[sid].entry(target).or_default();
                        let before = entry.len();
                        entry.extend(suf_first.iter().copied());
                        if entry.len() > before {
                            changed = true;
                            local_queue.push_back(target);
                        }
                    }
                }
            }

            // Cross-state goto/shift propagation
            let items_snapshot: Vec<(Lr0Item, Vec<usize>)> = lookaheads[sid]
                .iter()
                .map(|(&it, las)| (it, las.iter().copied().collect()))
                .collect();
            for (it, las) in items_snapshot {
                if let Some(&sym) = cfg.prods[it.prod_idx].rhs.get(it.dot)
                    && let Some(&next_sid) = transitions[sid].get(&sym)
                {
                    let next_it = Lr0Item {
                        prod_idx: it.prod_idx,
                        dot: it.dot + 1,
                    };
                    let entry = lookaheads[next_sid].entry(next_it).or_default();
                    let before = entry.len();
                    entry.extend(las);
                    if entry.len() > before {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 3. Build action & goto tables with item-level precedence/associativity conflict resolution
    let mut actions: Vec<BTreeMap<usize, LrAction>> = vec![BTreeMap::new(); states.len()];
    let mut gotos: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new(); states.len()];
    let mut conflicts = Vec::new();
    let mut seen_conflicts = BTreeSet::new();

    for sid in 0..states.len() {
        // Fill shifts and gotos
        for (&sym, &target) in &transitions[sid] {
            match sym {
                CfgSym::Term(tid) => {
                    actions[sid].insert(tid, LrAction::Shift(target));
                }
                CfgSym::NonTerm(nt) => {
                    gotos[sid].insert(nt, target);
                }
            }
        }

        // Collect reductions per lookahead terminal
        let mut reduces: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (&it, las) in &lookaheads[sid] {
            if it.dot == cfg.prods[it.prod_idx].rhs.len() {
                for &la in las {
                    reduces.entry(la).or_default().push(it.prod_idx);
                }
            }
        }

        for (la, mut r_prods) in reduces {
            r_prods.sort_unstable();
            r_prods.dedup();
            if r_prods.contains(&0) && la == 0 {
                actions[sid].insert(0, LrAction::Accept);
                continue;
            }
            if r_prods.len() > 1 {
                let names: Vec<&str> = r_prods
                    .iter()
                    .map(|&i| cfg.prods[i].label.as_str())
                    .collect();
                let msg = format!(
                    "reduce/reduce on {}: {}",
                    cfg.terms[la].display(),
                    names.join(" vs ")
                );
                if seen_conflicts.insert(msg.clone()) {
                    conflicts.push(msg);
                }
            }

            if let Some(&LrAction::Shift(shift_target)) = actions[sid].get(&la) {
                let shift_prec = compute_state_shift_precedence(&states[sid], la, &cfg.prods);
                for &rp in &r_prods {
                    let r_lvl = cfg.prods[rp].level;
                    let r_assoc = cfg.prods[rp].assoc;
                    if r_lvl > 0
                        && let Some((s_lvl, s_assoc)) = shift_prec
                        && (r_lvl != s_lvl || r_assoc == s_assoc)
                    {
                        match r_lvl.cmp(&s_lvl) {
                            std::cmp::Ordering::Less => {
                                // Tighter reduce level wins
                                actions[sid].insert(la, LrAction::Reduce(rp));
                            }
                            std::cmp::Ordering::Greater => {
                                // Tighter shift level wins
                                actions[sid].insert(la, LrAction::Shift(shift_target));
                            }
                            std::cmp::Ordering::Equal => {
                                // Equal precedence level: resolve by associativity
                                match r_assoc {
                                    Assoc::Left => {
                                        actions[sid].insert(la, LrAction::Reduce(rp));
                                    }
                                    Assoc::Right => {
                                        actions[sid].insert(la, LrAction::Shift(shift_target));
                                    }
                                    Assoc::NonAssoc => {
                                        actions[sid].insert(la, LrAction::NonAssocError);
                                    }
                                }
                            }
                        }
                    } else {
                        let msg = format!(
                            "shift/reduce on {} against rule `{}` (missing precedence)",
                            cfg.terms[la].display(),
                            cfg.prods[rp].label
                        );
                        if seen_conflicts.insert(msg.clone()) {
                            conflicts.push(msg);
                        }
                    }
                }
            } else if let Some(&first_rp) = r_prods.first() {
                actions[sid].insert(la, LrAction::Reduce(first_rp));
            }
        }
    }

    let lexical_clashes = check_state_lexical_determinism(grammar, &cfg, &actions);

    LrTable {
        cfg,
        state_count: states.len(),
        actions,
        gotos,
        conflicts,
        lexical_clashes,
        is_ll1,
    }
}

/// Van Wyk & Schwerdfeger (GPCE '07) static per-state lexical determinism check:
/// verifies that no LR state activates two distinct token classes with identical patterns.
fn check_state_lexical_determinism(
    grammar: &CoreGrammar,
    cfg: &CfgGrammar,
    actions: &[BTreeMap<usize, LrAction>],
) -> Vec<String> {
    let spec_by_name: BTreeMap<&str, &CoreTokenSpec> = grammar
        .tokens
        .iter()
        .filter(|t| !t.is_skip)
        .map(|t| (t.name.as_str(), t))
        .collect();
    let mut clashes = Vec::new();
    let mut seen = BTreeSet::new();
    for (sid, row) in actions.iter().enumerate() {
        let mut active_pats: BTreeMap<&str, &str> = BTreeMap::new();
        for &tid in row.keys() {
            if let CfgTerm::Tok(tname) = &cfg.terms[tid]
                && let Some(spec) = spec_by_name.get(tname.as_str())
                && let Some(&prev) = active_pats.get(spec.pattern.as_str())
                && prev != tname.as_str()
            {
                let msg = format!(
                    "lexical clash in LR state {sid}: tokens `{prev}` and `{tname}` share identical pattern `{}`",
                    spec.pattern
                );
                if seen.insert((prev.to_owned(), tname.clone())) {
                    clashes.push(msg);
                }
            } else if let CfgTerm::Tok(tname) = &cfg.terms[tid]
                && let Some(spec) = spec_by_name.get(tname.as_str())
            {
                active_pats.insert(spec.pattern.as_str(), tname.as_str());
            }
        }
    }
    clashes
}

fn compute_state_shift_precedence(
    state: &BTreeSet<Lr0Item>,
    term_idx: usize,
    prods: &[CfgProd],
) -> Option<(usize, Assoc)> {
    let mut prec: Option<(usize, Assoc)> = None;
    for &it in state {
        let p = &prods[it.prod_idx];
        if p.rhs.get(it.dot) == Some(&CfgSym::Term(term_idx)) {
            if p.level == 0 {
                return None;
            }
            match prec {
                None => prec = Some((p.level, p.assoc)),
                Some(existing) if existing == (p.level, p.assoc) => {}
                Some(_) => return None,
            }
        }
    }
    prec
}

type DerivedTable = Vec<Vec<BTreeMap<Vec<String>, BTreeSet<(usize, usize)>>>>;

/// Bounded shortest-string ambiguity witness search across all `N` nonterminals.
///
/// Enumerates derivations up to `max_len` tokens bottom-up and returns the shortest token
/// string admitting >= 2 distinct derivations from any nonterminal (preferring the start
/// nonterminal when possible).
#[must_use]
pub fn find_ambiguity_witness_cfg(cfg: &CfgGrammar, max_len: usize) -> Option<String> {
    let nt_count = cfg.nonterms.len();
    // `derived[nt][len]` maps concrete token string -> set of `(prod_idx, split_sig)`
    let mut derived: DerivedTable = vec![vec![BTreeMap::new(); max_len + 1]; nt_count];
    let mut first_sub_witness: Option<String> = None;

    // Seed terminal-only (and epsilon) productions
    for (pidx, p) in cfg.prods.iter().enumerate().skip(1) {
        if p.rhs.len() <= max_len && p.rhs.iter().all(|s| matches!(s, CfgSym::Term(_))) {
            let toks: Vec<String> = p
                .rhs
                .iter()
                .map(|s| match s {
                    CfgSym::Term(t) => cfg.terms[*t].display(),
                    CfgSym::NonTerm(_) => unreachable!(),
                })
                .collect();
            let set = derived[p.lhs][toks.len()].entry(toks.clone()).or_default();
            set.insert((pidx, 0));
            if set.len() >= 2 {
                let s = toks.join(" ");
                if p.lhs == 1 {
                    return Some(s);
                }
                if first_sub_witness.is_none() {
                    first_sub_witness = Some(format!("({}) {}", cfg.nonterms[p.lhs].name, s));
                }
            }
        }
    }

    for target_len in 0..=max_len {
        let mut newly_added: Vec<(usize, Vec<String>, usize, usize)> = Vec::new();
        for (pidx, p) in cfg.prods.iter().enumerate().skip(1) {
            if p.rhs.iter().all(|s| matches!(s, CfgSym::Term(_))) {
                continue;
            }
            let mut acc_toks = Vec::new();
            enumerate_cfg_splits(
                pidx,
                p,
                0,
                target_len,
                cfg,
                &derived,
                &mut acc_toks,
                &mut newly_added,
                0,
            );
        }
        for (lhs, toks, pidx, split_sig) in newly_added {
            let set = derived[lhs][toks.len()].entry(toks.clone()).or_default();
            set.insert((pidx, split_sig));
            if set.len() >= 2 {
                let s = toks.join(" ");
                if lhs == 1 {
                    return Some(s);
                }
                if first_sub_witness.is_none() {
                    first_sub_witness = Some(format!("({}) {}", cfg.nonterms[lhs].name, s));
                }
            }
        }
    }

    first_sub_witness
}

#[expect(clippy::too_many_arguments, reason = "bounded DP split enumerator for CFG ambiguity witness")]
fn enumerate_cfg_splits(
    pidx: usize,
    prod: &CfgProd,
    pos: usize,
    rem_len: usize,
    cfg: &CfgGrammar,
    derived: &DerivedTable,
    acc_toks: &mut Vec<String>,
    out: &mut Vec<(usize, Vec<String>, usize, usize)>,
    sig: usize,
) {
    if out.len() >= 512 {
        return;
    }
    if pos == prod.rhs.len() {
        if rem_len == 0 {
            out.push((prod.lhs, acc_toks.clone(), pidx, sig));
        }
        return;
    }
    match prod.rhs[pos] {
        CfgSym::Term(tid) => {
            if rem_len == 0 {
                return;
            }
            acc_toks.push(cfg.terms[tid].display());
            enumerate_cfg_splits(
                pidx,
                prod,
                pos + 1,
                rem_len - 1,
                cfg,
                derived,
                acc_toks,
                out,
                sig.wrapping_mul(31).wrapping_add(tid + 1),
            );
            acc_toks.pop();
        }
        CfgSym::NonTerm(nt) => {
            let start_len = usize::from(!cfg.nullable[nt]);
            for sub_len in start_len..=rem_len {
                let Some(bucket) = derived[nt].get(sub_len) else {
                    continue;
                };
                for sub_toks in bucket.keys().take(12) {
                    let prev_len = acc_toks.len();
                    acc_toks.extend(sub_toks.iter().cloned());
                    enumerate_cfg_splits(
                        pidx,
                        prod,
                        pos + 1,
                        rem_len - sub_len,
                        cfg,
                        derived,
                        acc_toks,
                        out,
                        sig.wrapping_mul(31).wrapping_add(sub_len + 7),
                    );
                    acc_toks.truncate(prev_len);
                    if out.len() >= 512 {
                        return;
                    }
                }
            }
        }
    }
}

/// Pure-Rust maximal-munch lexer for any [`CoreGrammar`] (`G_lex(src: Str) -> List<Str>`).
///
/// Automatically skips whitespace (`#[skip]`) and line/block comments (`//...`, `/*...*/`),
/// recognizes string literals, hex literals, decimal numbers, identifiers, and longest-match
/// literal punctuation/operators declared in `grammar.rules`.
#[must_use]
pub fn lex_grammar_source(grammar: &CoreGrammar, src: &str) -> Vec<String> {
    // Collect all literal punctuation/operator tokens (non-ident literals) sorted longest-first
    let mut sym_lits: Vec<String> = Vec::new();
    let mut seen = BTreeSet::new();
    for nt in &grammar.nonterms {
        for r in &nt.rules {
            for it in &r.items {
                match it {
                    GrammarItem::Lit(lit) => {
                        if !lit.is_empty()
                            && !lit.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            && seen.insert(lit.clone())
                        {
                            sym_lits.push(lit.clone());
                        }
                    }
                    GrammarItem::TypedNonTerm {
                        repeat: GrammarRepeat::Sep0(sep) | GrammarRepeat::Sep1(sep),
                        ..
                    } if !sep.is_empty() && seen.insert(sep.clone()) => {
                        sym_lits.push(sep.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    sym_lits.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));

    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment `// ...` (only when `"//"` is not a declared grammar literal)
        if !seen.contains("//") && b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment `/* ... */` (only when `"/*"` is not a declared grammar literal)
        if !seen.contains("/*") && b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        // String literal `"..."`
        if b == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // Hex literal `0x...`
        if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
            let start = i;
            i += 2;
            while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // Decimal integer literal
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // Identifier or keyword (check special `bits!` / `#[` literals too!)
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            // Allow `bits!` if `"bits!"` is a declared grammar literal
            if i < bytes.len() && bytes[i] == b'!' && seen.contains(&src[start..=i]) {
                i += 1;
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // Longest matching operator / delimiter literal from grammar
        let rest = &src[i..];
        if let Some(matched) = sym_lits.iter().find(|lit| rest.starts_with(lit.as_str())) {
            out.push(matched.clone());
            i += matched.len();
            continue;
        }
        // Single-char fallback (advance by 1 UTF-8 char)
        if let Some(ch) = rest.chars().next() {
            out.push(ch.to_string());
            i += ch.len_utf8();
        } else {
            break;
        }
    }

    out
}

/// Error encountered while skipping grammar trivia (e.g. an unterminated block comment).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TriviaError {
    /// A block comment starting at byte `offset` reached EOF without a closing `*/`.
    UnterminatedBlockComment {
        /// Zero-based byte offset of the opening `/*`.
        offset: usize,
    },
}

impl fmt::Display for TriviaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnterminatedBlockComment { .. } => f.write_str("unterminated block comment"),
        }
    }
}

impl std::error::Error for TriviaError {}

fn is_block_comment_pattern(pat: &str) -> bool {
    pat.starts_with("/*") || pat.starts_with("/\\*")
}

fn is_whitespace_pattern(pat: &str) -> bool {
    matches!(
        pat,
        "\\s+" | "\\s*" | "[ \\t\\r\\n]+" | "[ \t\r\n]+" | "[ \\t]+" | "[ \t]+"
    ) || (pat.starts_with('[')
        && (pat.ends_with("]+") || pat.ends_with("]*"))
        && pat[1..pat.len() - 2]
            .replace("\\t", "\t")
            .replace("\\r", "\r")
            .replace("\\n", "\n")
            .bytes()
            .all(|b| b.is_ascii_whitespace()))
}

fn match_whitespace_pattern(pat: &str, rest: &str) -> Option<usize> {
    let bytes = rest.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    if pat == "\\s+" || pat == "\\s*" {
        let len = bytes
            .iter()
            .take_while(|b| b.is_ascii_whitespace())
            .count();
        return (len > 0).then_some(len);
    }
    if let Some(inner) = pat
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix("]+").or_else(|| s.strip_suffix("]*")))
    {
        let allowed = inner
            .replace("\\t", "\t")
            .replace("\\r", "\r")
            .replace("\\n", "\n");
        let allowed_bytes = allowed.as_bytes();
        let len = bytes
            .iter()
            .take_while(|b| allowed_bytes.contains(b))
            .count();
        return (len > 0).then_some(len);
    }
    None
}

fn grammar_referenced_tokens_and_literals<'a>(
    grammar: &'a CoreGrammar,
) -> (BTreeSet<&'a str>, BTreeSet<&'a str>) {
    let mut used_toks = BTreeSet::new();
    let mut lits = BTreeSet::new();
    let mut visit_rules = |rules: &'a [CoreGrammarRule]| {
        for rule in rules {
            for item in &rule.items {
                match item {
                    GrammarItem::Lit(lit) => {
                        lits.insert(lit.as_str());
                    }
                    GrammarItem::TokCap { tok_name, .. } => {
                        used_toks.insert(tok_name.as_str());
                    }
                    GrammarItem::TypedNonTerm { nonterm, .. } => {
                        used_toks.insert(nonterm.as_str());
                    }
                    GrammarItem::TokVariant { .. }
                    | GrammarItem::ByteRead { .. }
                    | GrammarItem::NonTerm(_) => {}
                }
            }
        }
    };
    visit_rules(&grammar.rules);
    for nt in &grammar.nonterms {
        visit_rules(&nt.rules);
    }
    (used_toks, lits)
}

/// Advance `pos` past leading trivia declared by `grammar` (`#[skip]` tokens and unreferenced
/// `#[highlight(comment)]` / `#[highlight(block_comment)]` tokens).
///
/// Unlike legacy hardcoded trivia skipping, this honors the grammar's declared skip tokens so a
/// user grammar that uses `//` or `/*` as a real token parses cleanly, and fails loudly on
/// unterminated `/*` block comments instead of silently consuming to EOF.
///
/// # Errors
/// Returns [`TriviaError::UnterminatedBlockComment`] if a skipped block comment reaches EOF
/// without a closing `*/`.
pub fn try_skip_grammar_trivia_for_grammar(
    grammar: &CoreGrammar,
    src: &str,
    mut pos: usize,
) -> Result<usize, TriviaError> {
    let bytes = src.as_bytes();
    let has_explicit_skip = grammar.tokens.iter().any(|t| t.is_skip);
    let (used_toks, lits) = grammar_referenced_tokens_and_literals(grammar);

    let trivia_specs: Vec<&CoreTokenSpec> = grammar
        .tokens
        .iter()
        .filter(|spec| {
            if spec.is_skip {
                return true;
            }
            if (spec.scope == "comment" || spec.scope == "block_comment")
                && !used_toks.contains(spec.name.as_str())
            {
                if spec.pattern.starts_with("//") && lits.contains("//") {
                    return false;
                }
                if is_block_comment_pattern(&spec.pattern) && lits.contains("/*") {
                    return false;
                }
                return true;
            }
            false
        })
        .collect();

    let skip_default_line_comment = !lits.contains("//")
        && !grammar
            .tokens
            .iter()
            .any(|t| !t.is_skip && t.scope != "comment" && t.pattern.starts_with("//"));
    let skip_default_block_comment = !lits.contains("/*")
        && !grammar.tokens.iter().any(|t| {
            !t.is_skip && t.scope != "block_comment" && is_block_comment_pattern(&t.pattern)
        });

    while pos < bytes.len() {
        let rest = &src[pos..];
        let mut best_len = 0usize;
        for spec in &trivia_specs {
            if is_block_comment_pattern(&spec.pattern) && rest.starts_with("/*") {
                let mut i = 2;
                while i + 1 < rest.len()
                    && !(rest.as_bytes()[i] == b'*' && rest.as_bytes()[i + 1] == b'/')
                {
                    i += 1;
                }
                if i + 1 >= rest.len() {
                    return Err(TriviaError::UnterminatedBlockComment { offset: pos });
                }
                best_len = best_len.max(i + 2);
                continue;
            }
            if let Some(len) = match_token_prefix(spec, rest) {
                best_len = best_len.max(len);
            }
        }
        if best_len > 0 {
            pos += best_len;
            continue;
        }
        if skip_default_line_comment && rest.starts_with("//") {
            pos += 2;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if skip_default_block_comment && rest.starts_with("/*") {
            let start = pos;
            pos += 2;
            while pos + 1 < bytes.len() && !(bytes[pos] == b'*' && bytes[pos + 1] == b'/') {
                pos += 1;
            }
            if pos + 1 >= bytes.len() {
                return Err(TriviaError::UnterminatedBlockComment { offset: start });
            }
            pos += 2;
            continue;
        }
        if !has_explicit_skip && bytes[pos].is_ascii_whitespace() {
            pos += 1;
            continue;
        }
        break;
    }
    Ok(pos)
}

/// Advance `pos` past leading ASCII whitespace and `//` / `/* ... */` comments, returning
/// [`TriviaError::UnterminatedBlockComment`] if a `/*` comment is unterminated.
///
/// # Errors
/// Returns [`TriviaError::UnterminatedBlockComment`] when `/*` reaches EOF without `*/`.
pub fn try_skip_grammar_trivia(src: &str, mut pos: usize) -> Result<usize, TriviaError> {
    let bytes = src.as_bytes();
    while pos < bytes.len() {
        let b = bytes[pos];
        if b.is_ascii_whitespace() {
            pos += 1;
            continue;
        }
        if b == b'/' && pos + 1 < bytes.len() && bytes[pos + 1] == b'/' {
            pos += 2;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if b == b'/' && pos + 1 < bytes.len() && bytes[pos + 1] == b'*' {
            let start = pos;
            pos += 2;
            while pos + 1 < bytes.len() && !(bytes[pos] == b'*' && bytes[pos + 1] == b'/') {
                pos += 1;
            }
            if pos + 1 >= bytes.len() {
                return Err(TriviaError::UnterminatedBlockComment { offset: start });
            }
            pos += 2;
            continue;
        }
        break;
    }
    Ok(pos)
}

/// Advance `pos` past leading ASCII whitespace and `//` / `/* ... */` comments.
#[must_use]
pub fn skip_grammar_trivia(src: &str, pos: usize) -> usize {
    try_skip_grammar_trivia(src, pos).unwrap_or(src.len())
}

/// Match the longest prefix of `rest` accepted by `spec.pattern`, returning its byte length.
#[must_use]
pub fn match_token_prefix(spec: &CoreTokenSpec, rest: &str) -> Option<usize> {
    let bytes = rest.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let pat = spec.pattern.as_str();
    if is_whitespace_pattern(pat) {
        return match_whitespace_pattern(pat, rest);
    }
    if let Some(prefix) = pat
        .strip_suffix("[^\\n]*")
        .or_else(|| pat.strip_suffix("[^\n]*"))
        && !prefix.is_empty()
    {
        if rest.starts_with(prefix) {
            let len = bytes.iter().position(|&b| b == b'\n').unwrap_or(bytes.len());
            return Some(len);
        }
        return None;
    }
    if pat.starts_with("//") {
        if rest.starts_with("//") {
            let len = bytes.iter().position(|&b| b == b'\n').unwrap_or(bytes.len());
            return Some(len);
        }
        return None;
    }
    if pat.starts_with("/*") || pat.starts_with("/\\*") {
        if rest.starts_with("/*") {
            let mut i = 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            return if i + 1 < bytes.len() { Some(i + 2) } else { None };
        }
        return None;
    }
    if pat.starts_with('"') {
        if bytes[0] != b'"' {
            return None;
        }
        let mut i = 1;
        while i < bytes.len() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                return Some(i + 1);
            }
            i += 1;
        }
        return None;
    }
    if pat.starts_with("0x") {
        if bytes.len() > 2 && bytes[0] == b'0' && (bytes[1] == b'x' || bytes[1] == b'X') {
            let mut i = 2;
            while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                i += 1;
            }
            return (i > 2).then_some(i);
        }
        return None;
    }
    if pat.starts_with("[0-9]") {
        if !bytes[0].is_ascii_digit() {
            return None;
        }
        let mut i = 1;
        while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
            i += 1;
        }
        return Some(i);
    }
    if pat.contains("[A-Z]") && !pat.contains("a-zA-Z") {
        if !bytes[0].is_ascii_uppercase() {
            return None;
        }
        let mut i = 1;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        return Some(i);
    }
    if pat.contains("a-zA-Z") {
        if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
            return None;
        }
        let mut i = 1;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        return Some(i);
    }
    // Single wildcard character `.` (any UTF-8 char except newline unless DOTALL; matches any char here)
    if pat == "." {
        return rest.chars().next().map(char::len_utf8);
    }
    // Negated character class `[^...]` or `[^...]+`
    if let Some(inner) = pat.strip_prefix("[^") {
        let (excluded, many) = if let Some(ex) = inner.strip_suffix("]+") {
            (ex, true)
        } else if let Some(ex) = inner.strip_suffix(']') {
            (ex, false)
        } else {
            ("", false)
        };
        if !excluded.is_empty() {
            let mut len = 0usize;
            for ch in rest.chars() {
                let forbidden = excluded.chars().any(|e| e == ch)
                    || (excluded.contains("\\n") && ch == '\n')
                    || (excluded.contains("\\\"") && ch == '"');
                if forbidden {
                    break;
                }
                len += ch.len_utf8();
                if !many {
                    break;
                }
            }
            return (len > 0).then_some(len);
        }
    }
    rest.starts_with(pat).then_some(pat.len())
}

/// Van Wyk & Schwerdfeger (GPCE '07) Context-Aware `LR(1)` scanner:
/// scans the next token from `src[pos..]` considering ONLY terminals valid in `table.actions[state]`.
///
/// Returns `(term_id, token_text, tok_start_byte, tok_end_byte)` so both AST parsing and lossless
/// `Cst<T>` / `Span` provenance share one single scanner.
#[must_use]
pub fn scan_next_token_context_aware(
    grammar: &CoreGrammar,
    table: &LrTable,
    state: usize,
    src: &str,
    pos: usize,
) -> Option<(usize, String, usize, usize)> {
    let tok_start = try_skip_grammar_trivia_for_grammar(grammar, src, pos).ok()?;
    if tok_start >= src.len() {
        return Some((0usize, String::new(), tok_start, tok_start));
    }
    let rest = &src[tok_start..];
    let state_acts = &table.actions[state];

    // 1. Longest valid active literal in `state_acts` (word-boundary enforced for keyword literals)
    let mut best_lit: Option<(usize, usize)> = None;
    for &tid in state_acts.keys() {
        if let CfgTerm::Lit(lit) = &table.cfg.terms[tid]
            && !lit.is_empty()
            && rest.starts_with(lit.as_str())
        {
            let ends_word = lit
                .as_bytes()
                .last()
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
            if ends_word
                && rest
                    .as_bytes()
                    .get(lit.len())
                    .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
            {
                continue;
            }
            if best_lit.is_none_or(|(_, bl)| lit.len() > bl) {
                best_lit = Some((tid, lit.len()));
            }
        }
    }

    // 2. Longest valid active lexical token class in `state_acts` (in declaration order)
    let mut best_tok: Option<(usize, usize)> = None;
    for spec in &grammar.tokens {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        if !state_acts.contains_key(&tid) {
            continue;
        }
        if let Some(len) = match_token_prefix(spec, rest)
            && best_tok.is_none_or(|(_, bl)| len > bl)
        {
            best_tok = Some((tid, len));
        }
    }

    // 3. Maximal munch within `valid_terms(state)` with Van Wyk keyword priority on ties
    let (chosen_tid, chosen_len) = match (best_lit, best_tok) {
        (Some((lt, ll)), Some((tt, tl))) => {
            if ll >= tl {
                (lt, ll)
            } else {
                (tt, tl)
            }
        }
        (Some(l), None) => l,
        (None, Some(t)) => t,
        (None, None) => return None,
    };

    let tok_end = tok_start + chosen_len;
    Some((
        chosen_tid,
        src[tok_start..tok_end].to_owned(),
        tok_start,
        tok_end,
    ))
}

/// Match a single lexed token string against a [`CoreTokenSpec`] pattern (pure Rust, `wasm32`-safe).
#[must_use]
pub fn token_matches_spec(spec: &CoreTokenSpec, tok: &str) -> bool {
    if tok.is_empty() {
        return false;
    }
    let pat = spec.pattern.as_str();
    if is_whitespace_pattern(pat) {
        return match_whitespace_pattern(pat, tok) == Some(tok.len());
    }
    if pat.starts_with("//") {
        return tok.starts_with("//");
    }
    if pat.starts_with("/*") || pat.starts_with("/\\*") {
        return tok.starts_with("/*") && tok.ends_with("*/");
    }
    if pat.starts_with('"') {
        return tok.len() >= 2 && tok.starts_with('"') && tok.ends_with('"');
    }
    if pat.starts_with("0x") {
        return tok.len() > 2
            && (tok.starts_with("0x") || tok.starts_with("0X"))
            && tok[2..]
                .bytes()
                .all(|b| b.is_ascii_hexdigit() || b == b'_');
    }
    if pat.starts_with("[0-9]") {
        return tok.bytes().next().is_some_and(|b| b.is_ascii_digit())
            && tok.bytes().all(|b| b.is_ascii_digit() || b == b'_');
    }
    if pat.contains("[A-Z]") && !pat.contains("a-zA-Z") {
        let mut bs = tok.bytes();
        let Some(first) = bs.next() else {
            return false;
        };
        return first.is_ascii_uppercase()
            && bs.all(|b| b.is_ascii_alphanumeric() || b == b'_');
    }
    if pat.contains("a-zA-Z") {
        let mut bs = tok.bytes();
        let Some(first) = bs.next() else {
            return false;
        };
        return (first.is_ascii_alphabetic() || first == b'_')
            && bs.all(|b| b.is_ascii_alphanumeric() || b == b'_');
    }
    tok == pat
}

/// Parse a matched token text into an integer if `ty` is numeric, otherwise `None`.
#[must_use]
pub fn parse_token_int(ty: &TypeExpr, tok: &str) -> Option<i128> {
    if !matches!(
        ty,
        TypeExpr::Int | TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64
    ) {
        return None;
    }
    let clean = tok.replace('_', "");
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16).ok()
    } else {
        clean.parse::<i128>().ok()
    }
}

#[cfg(test)]
mod tests {
    use super::{
        GrammarDigest, TriviaError, cached_lalr1_table, try_skip_grammar_trivia,
        try_skip_grammar_trivia_for_grammar,
    };
    use crate::lang::ast::{Assoc, Expr, GrammarItem, GrammarRhs, TypeExpr};
    use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule, CoreNonTerm, CoreTokenSpec, GrammarSourceKind};
    use crate::lang::span::Span;
    use crate::lang::{elaborate_spec, eval_spec};

    #[test]
    fn grammar_honors_skip_tokens_so_double_slash_operator_is_not_eaten_as_comment() {
        let src = r#"
tokens FloorLex {
    #[skip] Ws  = "[ \t\r\n]+",
            Num : Int = "[0-9]+",
}

enum DivExpr {
    Lit(Int),
    FloorDiv(DivExpr, DivExpr),
}

grammar FloorGrammar : FloorLex <-> DivExpr {
    Num(n)     <-> DivExpr::Lit(n);
    a "//" b   <-> DivExpr::FloorDiv(a, b);

    precedence {
        left DivExpr::FloorDiv;
    }
}

test floor_div {
    FloorGrammar_parse_str("10 // 3")
}
"#;
        let out = eval_spec(src).expect("grammar with // operator should evaluate");
        assert!(
            matches!(
                out,
                crate::lang::core_eval::EvalOutcome::Finished(ref val)
                    if format!("{val:?}").contains("FloorDiv")
            ),
            "expected FloorDiv parse result, got {out:?}"
        );

        let hash_skip_src = r##"
tokens HashLex {
    #[skip] Ws          = "[ \t\r\n]+",
    #[skip] HashComment = "#[^\n]*",
            Num : Int   = "[0-9]+",
}

enum HExpr {
    Lit(Int),
    Add(HExpr, HExpr),
}

grammar HashG : HashLex <-> HExpr {
    HExpr {
        Num(n)  <-> HExpr::Lit(n);
        a "+" b <-> HExpr::Add(a, b);
        precedence {
            left HExpr::Add;
        }
    }
}
"##;
        let core = elaborate_spec(hash_skip_src).expect("elaborate HashG");
        let cst = crate::lang::cst::parse_cst_lr(&core.grammars[0], "# lead\n 1 + # mid\n 2")
            .expect("custom #[skip] HashComment must be skipped cleanly");
        assert_eq!(crate::lang::cst::unparse_cst(&cst), "# lead\n 1 + # mid\n 2");
    }

    #[test]
    fn unterminated_block_comment_errors_instead_of_consuming_to_eof() {
        assert_eq!(
            try_skip_grammar_trivia("  /* unterminated", 0),
            Err(TriviaError::UnterminatedBlockComment { offset: 2 })
        );
        assert_eq!(try_skip_grammar_trivia("  /* ok */ x", 0), Ok(11));

        let src = r#"
tokens CommentLex {
    #[skip] Ws           = "[ \t\r\n]+",
    #[skip] BlockComment = "/\\*(?:[^*]|\\*+[^*/])*\\*+/",
            Num : Int    = "[0-9]+",
}

enum E {
    Lit(Int),
    Add(E, E),
}

grammar CommentG : CommentLex <-> E {
    Num(n)  <-> E::Lit(n);
    a "+" b <-> E::Add(a, b);

    precedence {
        left E::Add;
    }
}

test ok_comment {
    CommentG_parse_str("1 /* ok */ + 2")
}
"#;
        let core = elaborate_spec(src).expect("elaborate CommentG");
        let grammar = &core.grammars[0];
        assert_eq!(
            try_skip_grammar_trivia_for_grammar(grammar, " /* unclosed", 0),
            Err(TriviaError::UnterminatedBlockComment { offset: 1 })
        );
        assert!(
            crate::lang::cst::parse_cst_lr(grammar, "1 /* ok */ + 2").is_some(),
            "closed block comment should parse"
        );
        assert!(
            crate::lang::cst::parse_cst_lr(grammar, "1 + /* unterminated").is_none(),
            "unterminated block comment must fail parse cleanly"
        );
    }

    #[test]
    fn grammar_digest_is_span_free_and_never_collides_by_name() {
        let make_grammar = |lit: &str, guard_span: Span| CoreGrammar {
            name: "SameName".to_owned(),
            source_kind: GrammarSourceKind::Str,
            ast_ty: "Ast".to_owned(),
            tokens: vec![CoreTokenSpec {
                name: "Ws".to_owned(),
                ty: TypeExpr::Unit,
                pattern: "[ \\t\\r\\n]+".to_owned(),
                scope: "whitespace".to_owned(),
                is_skip: true,
            }],
            rules: vec![CoreGrammarRule {
                level: 0,
                assoc: Assoc::Left,
                items: vec![GrammarItem::Lit(lit.to_owned())],
                rhs: GrammarRhs::UnitCtor {
                    enum_name: "Ast".to_owned(),
                    variant: "Unit".to_owned(),
                },
                guard: Some(Expr::Bool(true, guard_span)),
            }],
            nonterms: vec![CoreNonTerm {
                name: "Start".to_owned(),
                params: Vec::new(),
                ast_ty: "Ast".to_owned(),
                rules: vec![CoreGrammarRule {
                    level: 0,
                    assoc: Assoc::Left,
                    items: vec![GrammarItem::Lit(lit.to_owned())],
                    rhs: GrammarRhs::UnitCtor {
                        enum_name: "Ast".to_owned(),
                        variant: "Unit".to_owned(),
                    },
                    guard: Some(Expr::Bool(true, guard_span)),
                }],
            }],
        };

        let g1 = make_grammar("alpha", Span::new(1, 5, 1, 2));
        let g1_shifted = make_grammar("alpha", Span::new(99, 103, 10, 4));
        let g2 = make_grammar("beta", Span::new(1, 5, 1, 2));

        assert_eq!(
            GrammarDigest::of(&g1),
            GrammarDigest::of(&g1_shifted),
            "Span shifts in guard expressions must not change GrammarDigest"
        );
        assert_ne!(
            GrammarDigest::of(&g1),
            GrammarDigest::of(&g2),
            "distinct grammars sharing a name must have distinct GrammarDigests"
        );

        let t1 = cached_lalr1_table(&g1);
        let t2 = cached_lalr1_table(&g2);
        assert_ne!(
            t1.cfg.terms, t2.cfg.terms,
            "cached LALR tables for same-named grammars must never collide"
        );
    }
}
