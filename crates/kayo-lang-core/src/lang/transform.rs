#![forbid(unsafe_code)]
//! Native metamorphic digest and blast-radius invariance transforms.
//!
//! Provides deterministic source-level transformations that verify canonical digest invariants
//! (comment invariance, World-2 isolation, zero blast-radius leak for independent declarations,
//! alpha-renaming invariance, and top-level declaration order independence),
//! [`check_source_transforms`] over all of them, alongside
//! [`BlastRadiusReport`] and [`reverse_cone`] analysis over [`CoreDigestTable`].

use std::collections::{BTreeMap, BTreeSet};

use crate::lang::ast::{
    Expr, FieldPat, FnDecl, Pat, QueryClause, TopItem,
};
use crate::lang::core_hash::CoreDigestTable;
use crate::lang::core_ir::{CoreProgram, DeclKey, TestDecl};
use crate::lang::parser::parse_program;
use crate::lang::span::{LangError, Span};
use crate::lang::token::{TokenKind, lex};

/// Stratification diff between two [`CoreDigestTable`] snapshots measuring exact blast radius.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlastRadiusReport {
    /// Declarations present in `after` whose `interface` digest changed or that were newly added.
    pub interface_changed: BTreeSet<DeclKey>,
    /// Declarations present in `after` whose `semantic` digest changed or that were newly added.
    pub semantic_changed: BTreeSet<DeclKey>,
    /// Declarations present in `after` whose `transitive` digest changed or that were newly added.
    pub transitive_changed: BTreeSet<DeclKey>,
    /// Declarations present in `before` and absent from `after`.
    pub removed: BTreeSet<DeclKey>,
    /// Declarations present in both whose `interface`, `semantic`, and `transitive` digests are
    /// all byte-identical.
    pub unchanged: BTreeSet<DeclKey>,
}

/// Computes the exact stratified [`BlastRadiusReport`] between `before` and `after`.
#[must_use]
pub fn measure_blast_radius(
    before: &CoreDigestTable,
    after: &CoreDigestTable,
) -> BlastRadiusReport {
    let mut interface_changed = BTreeSet::new();
    let mut semantic_changed = BTreeSet::new();
    let mut transitive_changed = BTreeSet::new();
    let mut removed = BTreeSet::new();
    let mut unchanged = BTreeSet::new();

    for key in before.defs.keys() {
        if !after.defs.contains_key(key) {
            removed.insert(key.clone());
        }
    }

    for (key, after_def) in &after.defs {
        match before.defs.get(key) {
            None => {
                interface_changed.insert(key.clone());
                semantic_changed.insert(key.clone());
                transitive_changed.insert(key.clone());
            }
            Some(before_def) => {
                let mut any_changed = false;
                if before_def.interface != after_def.interface {
                    interface_changed.insert(key.clone());
                    any_changed = true;
                }
                if before_def.semantic != after_def.semantic {
                    semantic_changed.insert(key.clone());
                    any_changed = true;
                }
                if before_def.transitive != after_def.transitive {
                    transitive_changed.insert(key.clone());
                    any_changed = true;
                }
                if !any_changed {
                    unchanged.insert(key.clone());
                }
            }
        }
    }

    BlastRadiusReport {
        interface_changed,
        semantic_changed,
        transitive_changed,
        removed,
        unchanged,
    }
}

/// Computes the exact reverse dependency cone of `seeds` in `table`: every declaration in `table`
/// that transitively depends on any key in `seeds` (including the seeds present in `table`).
#[must_use]
pub fn reverse_cone(table: &CoreDigestTable, seeds: &BTreeSet<DeclKey>) -> BTreeSet<DeclKey> {
    let mut rev: BTreeMap<&DeclKey, Vec<&DeclKey>> = BTreeMap::new();
    for (decl, deps) in &table.direct_deps {
        for dep in deps {
            rev.entry(dep).or_default().push(decl);
        }
    }

    let mut visited = BTreeSet::new();
    let mut stack: Vec<DeclKey> = seeds
        .iter()
        .filter(|k| table.defs.contains_key(*k))
        .cloned()
        .collect();
    while let Some(key) = stack.pop() {
        if !visited.insert(key.clone()) {
            continue;
        }
        if let Some(parents) = rev.get(&key) {
            for &parent in parents {
                if !visited.contains(parent) {
                    stack.push(parent.clone());
                }
            }
        }
    }
    visited
}

/// Prepends a single-line comment to `src`, shifting every subsequent byte/line [`Span`].
///
/// Metamorphic invariant: preserves `canon_surface`, every `DefDigest`, and `semantic_digest`.
#[must_use]
pub fn prepend_comment(src: &str, comment: &str) -> String {
    let sanitized = comment.replace('\n', " ");
    format!("// {sanitized}\n{src}")
}

/// Inserts a World-2 `test` block before the first non-import declaration (shifting every
/// subsequent World-1 declaration's [`Span`]).
///
/// Metamorphic invariant: preserves every World-1 `DefDigest` and `semantic_digest`.
///
/// # Errors
/// Returns [`LangError`] if `src` fails to parse.
pub fn insert_world2_test_first(
    src: &str,
    test_name: &str,
    body: &str,
) -> Result<String, LangError> {
    let program = parse_program(src).map_err(|e| e.with_source_text(src))?;
    let insert_offset = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Import { span, .. } => Some(span.end),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    let prefix = &src[..insert_offset];
    let suffix = &src[insert_offset..];
    Ok(format!("{prefix}\ntest {test_name} {{ {body} }}\n{suffix}"))
}

/// Appends an independent top-level `fn` declaration to `src`.
///
/// Metamorphic invariant: preserves every pre-existing declaration's `DefDigest{interface,
/// semantic, transitive}` with zero blast-radius leak.
#[must_use]
pub fn append_independent_fn(src: &str, fn_src: &str) -> String {
    format!("{src}\n\n{fn_src}\n")
}

/// Alpha-renames local parameters and pattern-bound variables inside function `fn_name` by
/// appending `suffix`.
///
/// Metamorphic invariant: changes `canon_surface`, while preserving every `DefDigest{interface,
/// semantic, transitive}` and `semantic_digest`!
///
/// # Errors
/// Returns [`LangError`] if `src` fails to parse or `fn_name` is not found.
pub fn alpha_rename_fn_locals(
    src: &str,
    fn_name: &str,
    suffix: &str,
) -> Result<String, LangError> {
    let program = parse_program(src).map_err(|e| e.with_source_text(src))?;
    let target = program.items.iter().find_map(|item| match item {
        TopItem::Fn(f) if f.name == fn_name => Some(f.as_ref()),
        _ => None,
    });
    let Some(func) = target else {
        return Err(LangError::refusal(
            "transform-unknown-fn",
            Span::default(),
            format!("function `{fn_name}` not found"),
        ));
    };

    let edits = collect_fn_alpha_edits(src, func, suffix);
    Ok(apply_edits(src, edits))
}

/// Rotates the `struct`, `enum`, and `fn` declarations in `src` cyclically by 1 position (moving
/// the last one to the slot of the first) while preserving all text outside those slices.
/// Other declarations stay in place because a machine must follow the machines it is composed of.
///
/// Metamorphic invariant: preserves every World-1 `DefDigest{interface, semantic, transitive}`
/// and `semantic_digest`.
///
/// # Errors
/// Returns [`LangError`] if `src` fails to lex or parse.
pub fn rotate_independent_decls(src: &str) -> Result<String, LangError> {
    let program = parse_program(src).map_err(|e| e.with_source_text(src))?;
    let tokens = lex(src).map_err(|e| e.with_source_text(src))?;

    let mut ranges: Vec<(usize, usize)> = Vec::new();
    for item in &program.items {
        if !matches!(item, TopItem::Struct(_) | TopItem::Enum(_) | TopItem::Fn(_)) {
            continue;
        }
        let sp = top_item_span(item);
        let start = extend_start_for_prefixes(&tokens, sp.start);
        ranges.push((start, sp.end));
    }
    ranges.sort_by_key(|&(start, _)| start);

    // Bail out safely if fewer than 2 declarations or if any spans overlap.
    if ranges.len() < 2 || ranges.windows(2).any(|w| w[0].1 > w[1].0) {
        return Ok(src.to_owned());
    }

    let slices: Vec<&str> = ranges.iter().map(|&(s, e)| &src[s..e]).collect();
    let mut rotated: Vec<&str> = Vec::with_capacity(slices.len());
    rotated.push(slices[slices.len() - 1]);
    rotated.extend_from_slice(&slices[..slices.len() - 1]);

    let mut out = String::with_capacity(src.len());
    let mut cursor = 0;
    for ((start, end), replacement) in ranges.into_iter().zip(rotated) {
        out.push_str(&src[cursor..start]);
        out.push_str(replacement);
        cursor = end;
    }
    out.push_str(&src[cursor..]);
    Ok(out)
}

/// Name of the declaration that a [`SourceTransform`] adds to a program.
const TRANSFORM_PROBE: &str = "__kayo_transform_probe";

/// Source transformation that preserves World-1 digests, test outcomes, and coverage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SourceTransform {
    /// [`prepend_comment`].
    Comment,
    /// [`insert_world2_test_first`].
    World2Test,
    /// [`append_independent_fn`].
    IndependentFn,
    /// [`alpha_rename_fn_locals`] on every function.
    AlphaRename,
    /// [`rotate_independent_decls`].
    DeclOrder,
}

impl SourceTransform {
    /// Every transformation.
    pub const ALL: [Self; 5] = [
        Self::Comment,
        Self::World2Test,
        Self::IndependentFn,
        Self::AlphaRename,
        Self::DeclOrder,
    ];

    /// Applies the transformation to `src`.
    ///
    /// # Errors
    /// Returns [`LangError`] if `src` fails to parse.
    pub fn apply(self, src: &str) -> Result<String, LangError> {
        match self {
            Self::Comment => Ok(prepend_comment(src, TRANSFORM_PROBE)),
            Self::World2Test => insert_world2_test_first(src, TRANSFORM_PROBE, "1 + 1"),
            Self::IndependentFn => Ok(append_independent_fn(
                src,
                &format!("fn {TRANSFORM_PROBE}(x: Int) -> Int {{ x + 7 }}"),
            )),
            Self::AlphaRename => {
                let program = parse_program(src).map_err(|e| e.with_source_text(src))?;
                program.items.iter().try_fold(src.to_owned(), |out, item| match item {
                    TopItem::Fn(f) => alpha_rename_fn_locals(&out, &f.name, "_alpha"),
                    _ => Ok(out),
                })
            }
            Self::DeclOrder => rotate_independent_decls(src),
        }
    }
}

/// Outcome of one test together with the coverage recorded by the same run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evaluation<O, C> {
    /// Test outcome.
    pub outcome: O,
    /// Coverage recorded while producing `outcome`.
    pub coverage: C,
}

/// Cache of [`Evaluation`]s by program source and test name.
///
/// An entry holds the outcome and its coverage, so a hit always returns both.
#[derive(Debug)]
pub struct EvaluationCache<O, C> {
    entries: BTreeMap<([u8; 32], String), Evaluation<O, C>>,
}

impl<O, C> Default for EvaluationCache<O, C> {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }
}

impl<O, C> EvaluationCache<O, C> {
    /// Returns the evaluation of `test` in the program with source `src`, calling `run` on a miss.
    ///
    /// `src` must include the text of every module that the program loads.
    pub fn get_or_run(
        &mut self,
        src: &str,
        test: &str,
        run: impl FnOnce() -> Evaluation<O, C>,
    ) -> &Evaluation<O, C> {
        self.entries
            .entry((*blake3::hash(src.as_bytes()).as_bytes(), test.to_owned()))
            .or_insert_with(run)
    }
}

/// Applies every [`SourceTransform`] to `src` and returns one message per broken invariant.
///
/// A transformed program must keep every World-1 digest of the original declarations,
/// and each original test must keep its outcome and its coverage.
///
/// # Errors
/// Returns [`LangError`] if `src` itself fails to parse or elaborate.
pub fn check_source_transforms<O: PartialEq, C: PartialEq>(
    src: &str,
    cache: &mut EvaluationCache<O, C>,
    elaborate: impl Fn(&str) -> Result<CoreProgram, LangError>,
    eval: impl Fn(&CoreProgram, &TestDecl) -> Evaluation<O, C>,
) -> Result<Vec<String>, LangError> {
    let base = elaborate(src)?;
    let base_table = base.digest_table();
    let mut failures = Vec::new();
    for transform in SourceTransform::ALL {
        let changed_src = transform.apply(src)?;
        let changed = match elaborate(&changed_src) {
            Ok(core) => core,
            Err(err) => {
                failures.push(format!("{transform:?}: transformed program was rejected: {err}"));
                continue;
            }
        };
        let table = changed.digest_table();
        let digests_hold = if transform == SourceTransform::IndependentFn {
            measure_blast_radius(&base_table, &table).unchanged.len() == base_table.defs.len()
        } else {
            table == base_table
        };
        if !digests_hold {
            failures.push(format!("{transform:?}: World-1 digests changed"));
        }
        for test in &base.tests {
            let Some(moved) = changed.tests.iter().find(|t| t.name == test.name) else {
                failures.push(format!("{transform:?}: test `{}` is missing", test.name));
                continue;
            };
            let after = eval(&changed, moved);
            let before = cache.get_or_run(src, &test.name, || eval(&base, test));
            if before.outcome != after.outcome {
                failures.push(format!("{transform:?}: outcome of `{}` changed", test.name));
            }
            if before.coverage != after.coverage {
                failures.push(format!("{transform:?}: coverage of `{}` changed", test.name));
            }
        }
    }
    Ok(failures)
}

#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) const fn top_item_span(item: &TopItem) -> Span {
    match item {
        TopItem::Import { span, .. }
        | TopItem::Const { span, .. }
        | TopItem::TapesGroup { span, .. }
        | TopItem::TokensGroup { span, .. } => *span,
        TopItem::Struct(s) => s.span,
        TopItem::Enum(e) => e.span,
        TopItem::Fn(f) => f.span,
        TopItem::Effect(h) | TopItem::Abi(h) => h.span,
        TopItem::Law(l) => l.span,
        TopItem::LawGroup(g) => g.span,
        TopItem::UseLawGroup(u) => u.span,
        TopItem::Relation(r) => r.span,
        TopItem::Refinement(r) => r.span,
        TopItem::Mapping(m) => m.span,
        TopItem::Grammar(g) => g.span,
        TopItem::Machine(m) => m.span,
        TopItem::Query(q) => q.span,
    }
}

fn extend_start_for_prefixes(tokens: &[crate::lang::token::Token], item_start: usize) -> usize {
    let Some(mut idx) = tokens.iter().position(|t| t.span.start == item_start) else {
        return item_start;
    };
    let mut start = item_start;
    while idx > 0 {
        let prev = &tokens[idx - 1];
        if prev.kind == TokenKind::KwPub {
            start = prev.span.start;
            idx -= 1;
            continue;
        }
        if prev.kind == TokenKind::RBracket {
            // Walk back to matching `#[` attribute prefix.
            let mut j = idx - 1;
            let mut depth = 0_usize;
            let mut attr_start = None;
            loop {
                match tokens[j].kind {
                    TokenKind::RBracket => depth += 1,
                    TokenKind::LBracket => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 && j > 0 && tokens[j - 1].kind == TokenKind::Hash {
                            attr_start = Some((j - 1, tokens[j - 1].span.start));
                            break;
                        }
                    }
                    _ => {}
                }
                if j == 0 {
                    break;
                }
                j -= 1;
            }
            if let Some((new_idx, new_start)) = attr_start {
                idx = new_idx;
                start = new_start;
                continue;
            }
        }
        break;
    }
    start
}

struct TextEdit {
    start: usize,
    end: usize,
    replacement: String,
}

fn apply_edits(src: &str, mut edits: Vec<TextEdit>) -> String {
    edits.sort_by(|a, b| b.start.cmp(&a.start).then_with(|| b.end.cmp(&a.end)));
    edits.dedup_by(|a, b| a.start == b.start && a.end == b.end);

    let mut out = src.to_owned();
    let mut last_start = usize::MAX;
    for edit in edits {
        if edit.end <= last_start && edit.end <= out.len() {
            out.replace_range(edit.start..edit.end, &edit.replacement);
            last_start = edit.start;
        }
    }
    out
}

fn collect_fn_alpha_edits(src: &str, func: &FnDecl, suffix: &str) -> Vec<TextEdit> {
    let mut edits = Vec::new();
    let mut renamed: BTreeSet<String> = BTreeSet::new();

    for param in &func.params {
        if param.name != "_"
            && let Some((s, e)) = ident_range_at(src, param.span.start, &param.name)
        {
            renamed.insert(param.name.clone());
            edits.push(TextEdit {
                start: s,
                end: e,
                replacement: format!("{}{suffix}", param.name),
            });
        }
    }

    if let Some(dec) = &func.decreases {
        collect_expr_edits(src, dec, suffix, &renamed, &mut edits);
    }
    if let Some(req) = &func.requires {
        collect_expr_edits(src, req, suffix, &renamed, &mut edits);
    }
    collect_expr_edits(src, &func.body, suffix, &renamed, &mut edits);
    edits
}

fn ident_range_at(src: &str, start: usize, ident: &str) -> Option<(usize, usize)> {
    let end = start.checked_add(ident.len())?;
    if src.get(start..end) == Some(ident) {
        Some((start, end))
    } else {
        None
    }
}

fn collect_pat_edits(
    src: &str,
    pat: &Pat,
    suffix: &str,
    scope: &mut BTreeSet<String>,
    edits: &mut Vec<TextEdit>,
) {
    match pat {
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
        Pat::Var(name, sp) => {
            if name != "_"
                && let Some((s, e)) = ident_range_at(src, sp.start, name)
            {
                scope.insert(name.clone());
                edits.push(TextEdit {
                    start: s,
                    end: e,
                    replacement: format!("{name}{suffix}"),
                });
            }
        }
        Pat::At(name, inner, sp) => {
            if name != "_"
                && let Some((s, e)) = ident_range_at(src, sp.start, name)
            {
                scope.insert(name.clone());
                edits.push(TextEdit {
                    start: s,
                    end: e,
                    replacement: format!("{name}{suffix}"),
                });
            }
            collect_pat_edits(src, inner, suffix, scope, edits);
        }
        Pat::Or(a, b, _) | Pat::Tuple(a, b, _, _) => {
            collect_pat_edits(src, a, suffix, scope, edits);
            collect_pat_edits(src, b, suffix, scope, edits);
        }
        Pat::TupleList(es, _) => {
            for p in es {
                collect_pat_edits(src, p, suffix, scope, edits);
            }
        }
        Pat::Neg(inner, _)
        | Pat::Some(inner, _)
        | Pat::Ok(inner, _)
        | Pat::Err(inner, _)
        | Pat::ListSingle(inner, _) => {
            collect_pat_edits(src, inner, suffix, scope, edits);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_pat_edits(src, head, suffix, scope, edits);
            collect_pat_edits(src, tail, suffix, scope, edits);
        }
        Pat::Ctor { args, .. } => {
            for arg in args {
                collect_pat_edits(src, arg, suffix, scope, edits);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Named(_, inner) => {
                        collect_pat_edits(src, inner, suffix, scope, edits);
                    }
                    FieldPat::Shorthand(field_name) => {
                        // Shorthand pattern binds `field_name` with the field's name; shadow any
                        // outer renamed binding so references stay consistent.
                        scope.remove(field_name);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(bits, _) => {
            for bf in bits {
                if let crate::lang::ast::BitField::Var { name, span, .. } = bf
                    && name != "_"
                    && let Some((s, e)) = ident_range_at(src, span.start, name)
                {
                    scope.insert(name.clone());
                    edits.push(TextEdit {
                        start: s,
                        end: e,
                        replacement: format!("{name}{suffix}"),
                    });
                }
            }
        }
    }
}

fn collect_field_expr_edits(
    src: &str,
    fields: &[(String, Expr)],
    suffix: &str,
    scope: &BTreeSet<String>,
    edits: &mut Vec<TextEdit>,
) {
    for (field_name, value) in fields {
        if let Expr::Var(var_name, sp) = value
            && var_name == field_name
            && scope.contains(var_name)
            && is_shorthand_field_expr(src, sp.start)
            && let Some((s, e)) = ident_range_at(src, sp.start, var_name)
        {
            edits.push(TextEdit {
                start: s,
                end: e,
                replacement: format!("{field_name}: {var_name}{suffix}"),
            });
            continue;
        }
        collect_expr_edits(src, value, suffix, scope, edits);
    }
}

fn is_shorthand_field_expr(src: &str, start: usize) -> bool {
    let prefix = src[..start].trim_end();
    !prefix.ends_with(':')
}

#[expect(
    clippy::too_many_lines,
    reason = "scope-aware alpha-renaming traversal across all surface Expr variants"
)]
fn collect_expr_edits(
    src: &str,
    expr: &Expr,
    suffix: &str,
    scope: &BTreeSet<String>,
    edits: &mut Vec<TextEdit>,
) {
    match expr {
        Expr::Unconstrained(..)
        | Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_) => {}
        Expr::Var(name, sp) => {
            if scope.contains(name)
                && let Some((s, e)) = ident_range_at(src, sp.start, name)
            {
                edits.push(TextEdit {
                    start: s,
                    end: e,
                    replacement: format!("{name}{suffix}"),
                });
            }
        }
        Expr::Pipe { lhs: a, rhs: b, .. }
        | Expr::Tuple(a, b, _, _)
        | Expr::ListCons {
            head: a, tail: b, ..
        }
        | Expr::Binary { lhs: a, rhs: b, .. } => {
            collect_expr_edits(src, a, suffix, scope, edits);
            collect_expr_edits(src, b, suffix, scope, edits);
        }
        Expr::TupleList(es, _) => {
            for e in es {
                collect_expr_edits(src, e, suffix, scope, edits);
            }
        }
        Expr::Some(inner, _)
        | Expr::Ok(inner, _)
        | Expr::Err(inner, _)
        | Expr::Field { base: inner, .. }
        | Expr::Try(inner, _)
        | Expr::Discard(inner, _)
        | Expr::Unary { expr: inner, .. }
        | Expr::IsPat { expr: inner, .. } => {
            collect_expr_edits(src, inner, suffix, scope, edits);
        }
        Expr::Assert { cond, rest, .. } => {
            collect_expr_edits(src, cond, suffix, scope, edits);
            if let Some(r) = rest {
                collect_expr_edits(src, r, suffix, scope, edits);
            }
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            collect_expr_edits(src, value, suffix, scope, edits);
            let mut inner_scope = scope.clone();
            collect_pat_edits(src, pat, suffix, &mut inner_scope, edits);
            collect_expr_edits(src, body, suffix, &inner_scope, edits);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            collect_expr_edits(src, cond, suffix, scope, edits);
            collect_expr_edits(src, then_br, suffix, scope, edits);
            collect_expr_edits(src, else_br, suffix, scope, edits);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_expr_edits(src, scrutinee, suffix, scope, edits);
            for (pat, body) in arms {
                let mut arm_scope = scope.clone();
                collect_pat_edits(src, pat, suffix, &mut arm_scope, edits);
                collect_expr_edits(src, body, suffix, &arm_scope, edits);
            }
        }
        Expr::List(items, _) | Expr::Call { args: items, .. } => {
            for item in items {
                collect_expr_edits(src, item, suffix, scope, edits);
            }
        }
        Expr::QualCall { args, .. } => {
            if let Some(xs) = args {
                for a in xs {
                    collect_expr_edits(src, a, suffix, scope, edits);
                }
            }
        }
        Expr::MethodCall { base, args, .. } => {
            collect_expr_edits(src, base, suffix, scope, edits);
            for a in args {
                collect_expr_edits(src, a, suffix, scope, edits);
            }
        }
        Expr::CtorStruct { fields, .. } => {
            collect_field_expr_edits(src, fields, suffix, scope, edits);
        }
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                collect_expr_edits(src, b, suffix, scope, edits);
            }
            collect_field_expr_edits(src, fields, suffix, scope, edits);
        }
        Expr::MachineInit {
            fields, hook_binds, ..
        } => {
            collect_field_expr_edits(src, fields, suffix, scope, edits);
            for hb in hook_binds {
                for a in &hb.args {
                    collect_expr_edits(src, a, suffix, scope, edits);
                }
                collect_expr_edits(src, &hb.result, suffix, scope, edits);
            }
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            collect_field_expr_edits(src, fields, suffix, scope, edits);
            for arm in handle_arms {
                let mut arm_scope = BTreeSet::new();
                collect_expr_edits(src, &arm.arg, suffix, &arm_scope, edits);
                arm_scope.clear();
            }
            for hb in hook_binds {
                for a in &hb.args {
                    collect_expr_edits(src, a, suffix, scope, edits);
                }
                collect_expr_edits(src, &hb.result, suffix, scope, edits);
            }
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            collect_expr_edits(src, list, suffix, scope, edits);
            collect_expr_edits(src, init, suffix, scope, edits);
            let mut inner = scope.clone();
            inner.remove(acc_var);
            inner.remove(elem_var);
            collect_expr_edits(src, body, suffix, &inner, edits);
        }
        Expr::Lambda { params, body, .. } => {
            let mut inner = scope.clone();
            for p in params {
                collect_pat_edits(src, p, suffix, &mut inner, edits);
            }
            collect_expr_edits(src, body, suffix, &inner, edits);
        }
        Expr::Forall { var, pred, .. } | Expr::Exists { var, pred, .. } => {
            let mut inner = scope.clone();
            inner.remove(var);
            collect_expr_edits(src, pred, suffix, &inner, edits);
        }
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            collect_expr_edits(src, trace, suffix, scope, edits);
            let mut inner = scope.clone();
            inner.remove(s1);
            inner.remove(mid);
            inner.remove(s2);
            for c in clauses {
                match c {
                    QueryClause::Requires(e, _) => {
                        collect_expr_edits(src, e, suffix, &inner, edits);
                    }
                    QueryClause::RequiresForall { var, pred, .. } => {
                        let mut q_scope = inner.clone();
                        q_scope.remove(var);
                        collect_expr_edits(src, pred, suffix, &q_scope, edits);
                    }
                    QueryClause::Let(p, e, _) => {
                        collect_expr_edits(src, e, suffix, &inner, edits);
                        collect_pat_edits(src, p, suffix, &mut inner, edits);
                    }
                }
            }
            collect_expr_edits(src, then_br, suffix, &inner, edits);
            collect_expr_edits(src, else_br, suffix, scope, edits);
        }
        Expr::HandleEffect {
            expr: inner,
            handlers,
            ..
        } => {
            collect_expr_edits(src, inner, suffix, scope, edits);
            for (_, h) in handlers {
                collect_expr_edits(src, h, suffix, scope, edits);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use crate::lang::core_ir::DeclNamespace;
    use crate::lang::hash::canon_surface_source;
    use crate::lang::{elaborate_spec, load_and_elaborate_with_overrides};

    use super::*;

    const SAMPLE_SPEC: &str = r"
struct Point { x: Int, y: Int }

fn leaf(n: Int) -> Int {
    let bumped = n + 1;
    bumped * 2
}

fn caller(p: Point) -> Int {
    let sum = p.x + p.y;
    leaf(sum)
}

fn independent(k: Int) -> Int {
    k + 42
}

test smoke {
    caller(new Point { x: 3, y: 4 }) + independent(1)
}
";

    #[test]
    fn prepend_comment_preserves_surface_and_core_digests() {
        let transformed = prepend_comment(SAMPLE_SPEC, "leading comment shifting all spans");
        assert_eq!(
            canon_surface_source(SAMPLE_SPEC).expect("base surface"),
            canon_surface_source(&transformed).expect("transformed surface")
        );
        let base = elaborate_spec(SAMPLE_SPEC).expect("base");
        let after = elaborate_spec(&transformed).expect("after");
        assert_eq!(base.digest_table(), after.digest_table());
        assert_eq!(base.semantic_digest, after.semantic_digest);
    }

    #[test]
    fn insert_world2_test_first_preserves_all_world1_digests() {
        let transformed =
            insert_world2_test_first(SAMPLE_SPEC, "added_first", "independent(7)").expect("insert");
        let base = elaborate_spec(SAMPLE_SPEC).expect("base");
        let after = elaborate_spec(&transformed).expect("after");
        let report = measure_blast_radius(&base.digest_table(), &after.digest_table());
        assert!(report.interface_changed.is_empty());
        assert!(report.semantic_changed.is_empty());
        assert!(report.transitive_changed.is_empty());
        assert_eq!(base.semantic_digest, after.semantic_digest);
    }

    #[test]
    fn append_independent_fn_has_zero_blast_radius_leak() {
        let transformed = append_independent_fn(
            SAMPLE_SPEC,
            "fn brand_new(v: Int) -> Int { v * 3 }",
        );
        let base = elaborate_spec(SAMPLE_SPEC).expect("base");
        let after = elaborate_spec(&transformed).expect("after");
        let report = measure_blast_radius(&base.digest_table(), &after.digest_table());
        let expected_new = BTreeSet::from([(DeclNamespace::Value, "brand_new".to_owned())]);
        assert_eq!(report.interface_changed, expected_new);
        assert_eq!(report.semantic_changed, expected_new);
        assert_eq!(report.transitive_changed, expected_new);
        assert_eq!(
            report.unchanged,
            base.digest_table().defs.keys().cloned().collect()
        );
    }

    #[test]
    fn alpha_rename_fn_locals_changes_surface_but_preserves_core_digests() {
        let transformed =
            alpha_rename_fn_locals(SAMPLE_SPEC, "leaf", "_alpha").expect("alpha rename");
        assert_ne!(
            canon_surface_source(SAMPLE_SPEC).expect("base surface"),
            canon_surface_source(&transformed).expect("renamed surface"),
            "alpha-renaming must change verbatim surface digest"
        );
        let base = elaborate_spec(SAMPLE_SPEC).expect("base");
        let after = elaborate_spec(&transformed).expect("after");
        assert_eq!(base.digest_table(), after.digest_table());
        assert_eq!(base.semantic_digest, after.semantic_digest);
    }

    #[test]
    fn rotate_independent_decls_preserves_all_core_digests() {
        let transformed = rotate_independent_decls(SAMPLE_SPEC).expect("rotate");
        assert_ne!(
            canon_surface_source(SAMPLE_SPEC).expect("base surface"),
            canon_surface_source(&transformed).expect("rotated surface")
        );
        let base = elaborate_spec(SAMPLE_SPEC).expect("base");
        let after = elaborate_spec(&transformed).expect("after");
        assert_eq!(base.digest_table(), after.digest_table());
        assert_eq!(base.semantic_digest, after.semantic_digest);
    }

    fn body_digest(_: &CoreProgram, test: &TestDecl) -> Evaluation<String, usize> {
        Evaluation {
            outcome: format!("{:?}", test.body),
            coverage: 1,
        }
    }

    #[test]
    fn source_transforms_hold_and_reuse_the_base_evaluation() {
        let mut cache = EvaluationCache::default();
        let runs = std::cell::Cell::new(0_usize);
        for _ in 0..2 {
            let failures = check_source_transforms(SAMPLE_SPEC, &mut cache, elaborate_spec, |c, t| {
                runs.set(runs.get() + 1);
                body_digest(c, t)
            })
            .expect("sample spec");
            assert_eq!(failures, Vec::<String>::new());
        }
        assert_eq!(runs.get(), 2 * SourceTransform::ALL.len() + 1);
    }

    #[test]
    fn cached_evaluation_keeps_its_coverage() {
        let mut cache = EvaluationCache::default();
        let first = Evaluation {
            outcome: "ok",
            coverage: BTreeSet::from(["leaf"]),
        };
        cache.get_or_run("src", "t", || first.clone());
        assert_eq!(*cache.get_or_run("src", "t", || panic!("cache miss")), first);
        let other = Evaluation {
            outcome: "ok",
            coverage: BTreeSet::new(),
        };
        assert_eq!(*cache.get_or_run("src", "u", || other.clone()), other);
        assert_eq!(*cache.get_or_run("src2", "t", || other.clone()), other);
    }

    #[test]
    fn lost_coverage_and_changed_outcomes_are_reported() {
        let is_base = |core: &CoreProgram| core.tests.len() == 1;
        let failures = check_source_transforms(
            SAMPLE_SPEC,
            &mut EvaluationCache::default(),
            elaborate_spec,
            |c, _| Evaluation {
                outcome: is_base(c),
                coverage: usize::from(is_base(c)),
            },
        )
        .expect("sample spec");
        assert_eq!(
            failures,
            [
                "World2Test: outcome of `smoke` changed",
                "World2Test: coverage of `smoke` changed",
            ]
        );
    }

    #[test]
    fn changed_digests_are_reported() {
        let failures = check_source_transforms(
            SAMPLE_SPEC,
            &mut EvaluationCache::default(),
            |src| elaborate_spec(&if src.starts_with("// ") {
                src.replace("bumped * 2", "bumped * 3")
            } else {
                src.to_owned()
            }),
            body_digest,
        )
        .expect("sample spec");
        assert_eq!(failures, ["Comment: World-1 digests changed"]);
    }

    #[test]
    fn real_kayo_lang_spec_leaf_mutation_rotates_exact_reverse_cone_only() {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/spec/main.kayo");
        let eval_base_path = entry
            .parent()
            .expect("spec dir")
            .join("eval_base.kayo");
        let eval_base_src = std::fs::read_to_string(&eval_base_path).expect("read eval_base.kayo");

        let (_, base_core) =
            load_and_elaborate_with_overrides(&entry, &BTreeMap::new()).expect("base spec");
        let base_table = base_core.digest_table();

        // 1. Alpha-renaming a real function in `eval_base.kayo` produces zero blast radius.
        let alpha_src =
            alpha_rename_fn_locals(&eval_base_src, "clamp_int", "_renamed").expect("alpha rename");
        let mut overrides = BTreeMap::new();
        overrides.insert(eval_base_path.clone(), alpha_src);
        let (_, alpha_core) =
            load_and_elaborate_with_overrides(&entry, &overrides).expect("alpha spec");
        assert_eq!(base_table, alpha_core.digest_table());
        assert_eq!(base_core.semantic_digest, alpha_core.semantic_digest);

        // 2. Appending an independent helper to `eval_base.kayo` has zero blast-radius leak onto
        //    any pre-existing declaration across all 7 modules!
        let appended_src = append_independent_fn(
            &eval_base_src,
            "fn __isolated_function_probe(x: Int) -> Int { x + 7 }",
        );
        overrides.insert(eval_base_path.clone(), appended_src);
        let (_, appended_core) =
            load_and_elaborate_with_overrides(&entry, &overrides).expect("appended spec");
        let report = measure_blast_radius(&base_table, &appended_core.digest_table());
        let expected =
            BTreeSet::from([(DeclNamespace::Value, "__isolated_function_probe".to_owned())]);
        assert_eq!(report.transitive_changed, expected);
        assert_eq!(
            report.unchanged.len(),
            base_table.defs.len(),
            "every pre-existing declaration in kayo-lang/spec must remain unchanged"
        );

        // 3. Mutating `clamp_int` body rotates ONLY `reverse_cone({(Value, "clamp_int")})`
        //    with zero interface changes and zero unrelated transitive churn!
        let mutated_src = eval_base_src.replacen(
            "if n < lo {",
            "if n <= lo {",
            1,
        );
        assert_ne!(mutated_src, eval_base_src, "clamp_int mutation must apply");
        overrides.insert(eval_base_path, mutated_src);
        let (_, mutated_core) =
            load_and_elaborate_with_overrides(&entry, &overrides).expect("mutated spec");
        let mut_report = measure_blast_radius(&base_table, &mutated_core.digest_table());

        let seed = (DeclNamespace::Value, "clamp_int".to_owned());
        let expected_cone = reverse_cone(&base_table, &BTreeSet::from([seed.clone()]));
        assert!(expected_cone.contains(&seed));
        assert!(
            expected_cone.len() < base_table.defs.len(),
            "clamp_int reverse cone must be strictly smaller than the whole spec"
        );
        assert!(mut_report.interface_changed.is_empty());
        assert_eq!(mut_report.semantic_changed, BTreeSet::from([seed]));
        assert_eq!(mut_report.transitive_changed, expected_cone);
    }
}
