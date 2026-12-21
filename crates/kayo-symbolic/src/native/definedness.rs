//! Sound definedness (`\ceil`) and pairwise apartness checking for compact native terms.
//!
//! Builtin `Set` and `Map` collections are only defined when every contained element (and map
//! key/value) is itself defined AND every pair of set elements (or map keys) is provably apart.
//! Partial function applications such as integer division inside a ground collection are never
//! assumed defined merely because the surrounding term is ground.

use kayo_hooks::{ExactFloat, FloatFormat, FloatLiteral, FloatValueKind, descriptor};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::native::collections::{PersistentMap, PersistentSet};
use crate::native::predicate::Predicate;
use crate::native::symbol::{Symbol, SymbolFlags, SymbolTable};
use crate::native::term::{Term, TermFlags, TermKind};
use crate::request::ReadingPolicy;

const MEMO_DEPTH_THRESHOLD: usize = 4;

/// Outcome of checking whether a symbolic [`Term`] is provably defined (`\ceil(t)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefinednessResult {
    /// The term is provably defined (`\ceil(t) = \top`).
    Defined,
    /// The term is provably undefined (`\ceil(t) = \bottom`).
    Bottom,
    /// Definedness could not be discharged purely syntactically; carries the residual
    /// definedness or apartness [`Predicate`] that remains required.
    Unknown(Predicate),
}

impl DefinednessResult {
    /// Returns `true` when this result is [`Self::Defined`].
    #[must_use]
    pub const fn is_defined(&self) -> bool {
        matches!(self, Self::Defined)
    }

    /// Returns `true` when this result is [`Self::Bottom`].
    #[must_use]
    pub const fn is_bottom(&self) -> bool {
        matches!(self, Self::Bottom)
    }

    /// Returns `true` when this result is [`Self::Unknown`].
    #[must_use]
    pub const fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown(_))
    }

    /// Converts this outcome into a [`Predicate`] (`\top`, `\bottom`, or the residual condition).
    #[must_use]
    pub fn into_residual_predicate(self) -> Predicate {
        match self {
            Self::Defined => Predicate::truth(),
            Self::Bottom => Predicate::falsity(),
            Self::Unknown(predicate) => predicate,
        }
    }
}

/// Outcome of checking whether two terms are provably distinct (apart) as set elements or map keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Apartness {
    /// The two terms are provably distinct in every valid model (`left != right`).
    Apart,
    /// The two terms are provably equal (`left == right`), collapsing a set or map to `\bottom`.
    Equal,
    /// Distinctness cannot be proven purely syntactically (symbolic, non-constructor, or open).
    Unknown,
}

/// Checks whether `term` is provably defined, provably `\bottom`, or carries a residual
/// definedness/apartness [`Predicate`].
///
/// # Soundness contract
/// - Uses the O(1) synthesized [`TermFlags::IS_CEIL_FREE`] fast path when already guaranteed.
/// - Recursively verifies every element of `BuiltinSet` and every key/value of `BuiltinMap` so
///   partial function applications (for example `SetItem(1 /Int 0)`) always produce
///   `DefinednessResult::Unknown(Predicate::ceil(...))` rather than `DefinednessResult::Defined`.
/// - Verifies that all pairs of `BuiltinSet` elements and `BuiltinMap` keys are provably apart;
///   duplicate keys or elements collapse to [`DefinednessResult::Bottom`], while non-ground or
///   non-constructor-like entries yield residual apartness constraints.
#[must_use]
pub fn check_term_definedness(term: &Term, reading_policy: ReadingPolicy) -> DefinednessResult {
    check_term_definedness_opt_table(term, None, reading_policy)
}

/// Checks whether `term` is provably defined using subsort and domain-sort metadata from `table`.
#[must_use]
pub fn check_term_definedness_with_table(
    term: &Term,
    table: &SymbolTable,
    reading_policy: ReadingPolicy,
) -> DefinednessResult {
    check_term_definedness_opt_table(term, Some(table), reading_policy)
}

fn check_term_definedness_opt_table(
    term: &Term,
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
) -> DefinednessResult {
    if matches!(term.kind(), TermKind::Bottom { .. }) {
        return DefinednessResult::Bottom;
    }
    if term.flags().contains(TermFlags::IS_CEIL_FREE) {
        return DefinednessResult::Defined;
    }
    let mut memo = None;
    check_term_inner(term, table, reading_policy, 0, &mut memo)
}

/// Checks whether `left` and `right` are provably distinct constructor-like ground values with
/// zero open readings, provably identical, or syntactically undecided.
#[must_use]
pub fn check_terms_apart(
    left: &Term,
    right: &Term,
    reading_policy: ReadingPolicy,
) -> Apartness {
    check_terms_apart_opt_table(left, right, None, reading_policy)
}

/// Checks whether `left` and `right` are provably distinct using sort-hook, subsort, and explicit
/// no-confusion metadata from `table`.
#[must_use]
pub fn check_terms_apart_with_table(
    left: &Term,
    right: &Term,
    table: &SymbolTable,
    reading_policy: ReadingPolicy,
) -> Apartness {
    check_terms_apart_opt_table(left, right, Some(table), reading_policy)
}

fn is_non_canonical_domain_sort(table: &SymbolTable, sort: crate::native::symbol::SortId) -> bool {
    if matches!(
        table.sort_hook_name(sort),
        Some("FLOAT.Float" | "MINT.MInt")
    ) {
        return true;
    }
    table
        .sort(sort)
        .is_some_and(|s| matches!(s.name(), "SortFloat" | "SortMInt"))
}

fn is_inj_apart_constructor(term: &Term, table: &SymbolTable) -> bool {
    let TermKind::Application { symbol, .. } = term.kind() else {
        return false;
    };
    !symbol.is_function()
        && !symbol.is_hooked()
        && !symbol.is_overloaded()
        && symbol.name() != "inj"
        && (symbol.is_constructor()
            || table
                .sort(symbol.result_sort())
                .is_some_and(|s| s.name() != "SortK"))
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive pairwise apartness dispatch over all TermKind variants"
)]
fn check_terms_apart_opt_table(
    left: &Term,
    right: &Term,
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
) -> Apartness {
    if left == right {
        return if is_at_most_single_valued(left) {
            Apartness::Equal
        } else {
            Apartness::Unknown
        };
    }

    if let (
        TermKind::Application { symbol: sa, args: aa },
        TermKind::Application { symbol: sb, args: ab },
    ) = (left.kind(), right.kind())
    {
        if let Some(t) = table
            && t.are_symbols_apart(sa.id(), sb.id())
        {
            return Apartness::Apart;
        }
        if sa != sb
            && sa.is_constructor()
            && !sa.is_function()
            && !sa.is_overloaded()
            && sb.is_constructor()
            && !sb.is_function()
            && !sb.is_overloaded()
        {
            return Apartness::Apart;
        }
        // KORE `SortArray` identity (under default `array-value-identity = "rest"`):
        // two `SortArray` constructor applications `arr(store, len, default)` are apart if their
        // lengths differ or if some index maps to apart elements (using `default` past `store.len()`);
        // otherwise their identity is held open (`Unknown`).
        if sa == sb
            && aa.len() == 3
            && ab.len() == 3
            && table.is_some_and(|t| {
                t.sort(sa.result_sort())
                    .is_some_and(|s| s.name() == "SortArray")
            })
        {
            if check_terms_apart_opt_table(&aa[1], &ab[1], table, reading_policy)
                == Apartness::Apart
            {
                return Apartness::Apart;
            }
            if let (
                TermKind::BuiltinList { items: ia, .. },
                TermKind::BuiltinList { items: ib, .. },
            ) = (aa[0].kind(), ab[0].kind())
            {
                let max_len = ia.len().max(ib.len());
                for i in 0..max_len {
                    let va = ia.get(i).unwrap_or(&aa[2]);
                    let vb = ib.get(i).unwrap_or(&ab[2]);
                    if check_terms_apart_opt_table(va, vb, table, reading_policy)
                        == Apartness::Apart
                    {
                        return Apartness::Apart;
                    }
                }
            }
            return Apartness::Unknown;
        }
        if sa == sb && sa.is_injective() && aa.len() == ab.len() {
            let mut all_equal = true;
            for (x, y) in aa.iter().zip(ab.iter()) {
                match check_terms_apart_opt_table(x, y, table, reading_policy) {
                    Apartness::Apart => return Apartness::Apart,
                    Apartness::Equal => {}
                    Apartness::Unknown => all_equal = false,
                }
            }
            if all_equal
                && !aa.is_empty()
                && table.is_some_and(|t| {
                    check_term_definedness_with_table(left, t, reading_policy)
                        == DefinednessResult::Defined
                        && check_term_definedness_with_table(right, t, reading_policy)
                            == DefinednessResult::Defined
                })
            {
                return Apartness::Equal;
            }
        }
        if let (Some(buf_a), Some(buf_b)) = (
            extract_normalized_buffer_content(sa, aa),
            extract_normalized_buffer_content(sb, ab),
        ) {
            return apart_from_eq(buf_a == buf_b);
        }
    }

    match (left.kind(), right.kind()) {
        (
            TermKind::Injection {
                from: fa,
                to: ta,
                child: ca,
            },
            TermKind::Injection {
                from: fb,
                to: tb,
                child: cb,
            },
        ) if ta == tb => {
            if fa == fb {
                if check_terms_apart_opt_table(ca, cb, table, reading_policy) == Apartness::Apart {
                    return Apartness::Apart;
                }
            } else if let Some(t) = table
                && (!t.have_common_subsort(*fa, *fb)
                    || (is_inj_apart_constructor(ca, t) && !t.is_subsort(*fa, *fb))
                    || (is_inj_apart_constructor(cb, t) && !t.is_subsort(*fb, *fa)))
            {
                return Apartness::Apart;
            }
        }
        (
            TermKind::Application { symbol: sa, .. },
            TermKind::Injection { from, to, .. },
        )
        | (
            TermKind::Injection { from, to, .. },
            TermKind::Application { symbol: sa, .. },
        ) if !sa.is_function()
            && !sa.is_hooked()
            && !sa.is_overloaded()
            && sa.name() != "inj"
            && table.is_some_and(|t| {
                (sa.is_constructor()
                    || t.sort(sa.result_sort())
                        .is_some_and(|s| s.name() != "SortK"))
                    && t.is_subsort(*from, *to)
                    && !t.is_subsort(*to, *from)
            }) =>
        {
            return Apartness::Apart;
        }
        _ => {}
    }

    if let Some(t) = table {
        match crate::native::hooks_extra::rangemap_choice_apartness(left, right, t) {
            Apartness::Apart => return Apartness::Apart,
            Apartness::Equal => return Apartness::Equal,
            Apartness::Unknown => {}
        }
    }

    if let (Some((cls_l, fmt_l)), Some((cls_r, fmt_r))) =
        (infer_float_class(left), infer_float_class(right))
        && (cls_l != cls_r || fmt_l != fmt_r)
    {
        return Apartness::Apart;
    }

    if !left.is_ground()
        || !right.is_ground()
        || !left.is_constructor_like()
        || !right.is_constructor_like()
        || left.contains_overloaded()
        || right.contains_overloaded()
    {
        return Apartness::Unknown;
    }

    match (left.kind(), right.kind()) {
        (TermKind::Bool(a), TermKind::Bool(b)) => apart_from_eq(a == b),
        (TermKind::Int(a), TermKind::Int(b)) => apart_from_eq(a == b),
        (TermKind::String(a), TermKind::String(b)) => apart_from_eq(a == b),
        (TermKind::Bytes(a), TermKind::Bytes(b)) => apart_from_eq(a == b),
        (
            TermKind::DomainValue {
                sort: sa,
                value: va,
            },
            TermKind::DomainValue {
                sort: sb,
                value: vb,
            },
        ) => {
            if sa != sb {
                Apartness::Unknown
            } else if va == vb
                || (table.is_some_and(|t| t.sort_hook_name(*sa) == Some("FLOAT.Float"))
                    && FloatLiteral::parse(va).is_ok_and(|la| {
                        FloatLiteral::parse(vb).is_ok_and(|lb| la.semantic_eq(&lb))
                    }))
            {
                Apartness::Equal
            } else if reading_policy.allow_implementation_choice
                || table.is_some_and(|t| !is_non_canonical_domain_sort(t, *sa))
            {
                Apartness::Apart
            } else {
                Apartness::Unknown
            }
        }
        (
            TermKind::Injection {
                from: fa,
                to: ta,
                child: ca,
            },
            TermKind::Injection {
                from: fb,
                to: tb,
                child: cb,
            },
        ) => {
            if ta != tb {
                Apartness::Unknown
            } else if fa == fb {
                check_terms_apart_opt_table(ca, cb, table, reading_policy)
            } else if let Some(t) = table
                && (!t.have_common_subsort(*fa, *fb)
                    || (is_inj_apart_constructor(ca, t) && !t.is_subsort(*fa, *fb))
                    || (is_inj_apart_constructor(cb, t) && !t.is_subsort(*fb, *fa)))
            {
                Apartness::Apart
            } else {
                Apartness::Unknown
            }
        }
        (
            TermKind::Application {
                symbol: sa,
                args: aa,
            },
            TermKind::Application {
                symbol: sb,
                args: ab,
            },
        ) => check_applications_apart(sa, aa, sb, ab, table, reading_policy),
        (
            TermKind::BuiltinList {
                sort: sa,
                items: ia,
            },
            TermKind::BuiltinList {
                sort: sb,
                items: ib,
            },
        ) => {
            if sa != sb {
                Apartness::Unknown
            } else if ia.len() != ib.len() {
                Apartness::Apart
            } else {
                check_slices_apart(ia, ib, table, reading_policy)
            }
        }
        (
            TermKind::BuiltinSet {
                sort: sa,
                elements: ea,
            },
            TermKind::BuiltinSet {
                sort: sb,
                elements: eb,
            },
        ) => {
            if sa != sb {
                Apartness::Unknown
            } else if ea.len() != eb.len() {
                Apartness::Apart
            } else if left.is_sorted_collection() && right.is_sorted_collection() {
                let mut all_equal = true;
                for (a, b) in ea.iter().zip(eb.iter()) {
                    match check_terms_apart_opt_table(a, b, table, reading_policy) {
                        Apartness::Apart => return Apartness::Apart,
                        Apartness::Equal => {}
                        Apartness::Unknown => all_equal = false,
                    }
                }
                if all_equal {
                    Apartness::Equal
                } else {
                    Apartness::Unknown
                }
            } else {
                let mut left_sorted: Vec<Term> = ea.to_vec();
                let mut right_sorted: Vec<Term> = eb.to_vec();
                left_sorted.sort_by(crate::native::term::cmp_term);
                right_sorted.sort_by(crate::native::term::cmp_term);
                check_slices_apart(&left_sorted, &right_sorted, table, reading_policy)
            }
        }
        (
            TermKind::BuiltinMap {
                sort: sa,
                entries: ea,
            },
            TermKind::BuiltinMap {
                sort: sb,
                entries: eb,
            },
        ) => {
            if sa != sb {
                Apartness::Unknown
            } else if ea.len() != eb.len() {
                Apartness::Apart
            } else {
                let mut ma: Vec<&(Term, Term)> = ea.iter().collect();
                let mut mb: Vec<&(Term, Term)> = eb.iter().collect();
                ma.sort_by(|(ka, _), (kb, _)| crate::native::term::cmp_term(ka, kb));
                mb.sort_by(|(ka, _), (kb, _)| crate::native::term::cmp_term(ka, kb));
                let mut all_equal = true;
                for ((ka, va), (kb, vb)) in ma.iter().zip(mb.iter()) {
                    match check_terms_apart_opt_table(ka, kb, table, reading_policy) {
                        Apartness::Apart => return Apartness::Apart,
                        Apartness::Equal => {}
                        Apartness::Unknown => all_equal = false,
                    }
                    match check_terms_apart_opt_table(va, vb, table, reading_policy) {
                        Apartness::Apart => return Apartness::Apart,
                        Apartness::Equal => {}
                        Apartness::Unknown => all_equal = false,
                    }
                }
                if all_equal {
                    Apartness::Equal
                } else {
                    Apartness::Unknown
                }
            }
        }
        _ => Apartness::Unknown,
    }
}

const fn apart_from_eq(equal: bool) -> Apartness {
    if equal {
        Apartness::Equal
    } else {
        Apartness::Apart
    }
}

fn extract_normalized_buffer_content<'a>(symbol: &Symbol, args: &'a [Term]) -> Option<&'a str> {
    let hook_name = symbol
        .hook()
        .and_then(kayo_hooks::descriptor)
        .map(|d| d.canonical_name)?;
    match (hook_name, args) {
        ("BUFFER.empty", []) => Some(""),
        ("BUFFER.concat", [inner, chunk]) => {
            let TermKind::Application {
                symbol: inner_sym,
                args: inner_args,
            } = inner.kind()
            else {
                return None;
            };
            let inner_hook = inner_sym
                .hook()
                .and_then(kayo_hooks::descriptor)
                .map(|d| d.canonical_name)?;
            if inner_hook == "BUFFER.empty"
                && inner_args.is_empty()
                && let TermKind::String(s) = chunk.kind()
            {
                Some(s.as_ref())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn check_applications_apart(
    sa: &Symbol,
    aa: &[Term],
    sb: &Symbol,
    ab: &[Term],
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
) -> Apartness {
    if !is_free_constructor(sa) || !is_free_constructor(sb) {
        return Apartness::Unknown;
    }
    if sa != sb {
        return if sa.epoch() == sb.epoch() && sa.result_sort() == sb.result_sort() {
            Apartness::Apart
        } else {
            Apartness::Unknown
        };
    }
    if aa.len() != ab.len() {
        return Apartness::Unknown;
    }
    check_slices_apart(aa, ab, table, reading_policy)
}

fn check_slices_apart(
    left: &[Term],
    right: &[Term],
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
) -> Apartness {
    let mut saw_unknown = false;
    for (item_a, item_b) in left.iter().zip(right.iter()) {
        match check_terms_apart_opt_table(item_a, item_b, table, reading_policy) {
            Apartness::Apart => return Apartness::Apart,
            Apartness::Equal => {}
            Apartness::Unknown => saw_unknown = true,
        }
    }
    if saw_unknown {
        Apartness::Unknown
    } else {
        Apartness::Equal
    }
}

/// Returns `true` when `term` contains a malformed/held domain literal on a hooked sort whose
/// definedness is not established (e.g. `\dv{SortInt}("x")` or `\dv{SortFloat}("0.0p0x8")`).
#[must_use]
pub(crate) fn contains_held_invalid_domain_value(term: &Term, table: &SymbolTable) -> bool {
    if !term.may_contain_held_invalid_dv() {
        return false;
    }
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            TermKind::DomainValue { sort, value } => match table.sort_hook_name(*sort) {
                Some("INT.Int" | "BOOL.Bool" | "STRING.String" | "BYTES.Bytes") => {
                    return true;
                }
                Some("FLOAT.Float") if FloatLiteral::parse(value).is_err() => {
                    return true;
                }
                _ => {}
            },
            TermKind::Application { args, .. } => stack.extend(args.iter()),
            TermKind::Injection { child, .. } => stack.push(child),
            TermKind::As { pattern, .. } => stack.push(pattern),
            TermKind::BuiltinList { items, .. } => stack.extend(items.iter()),
            TermKind::BuiltinSet { elements, .. } => stack.extend(elements.iter()),
            TermKind::BuiltinMap { entries, .. } => {
                for (k, v) in entries {
                    stack.push(k);
                    stack.push(v);
                }
            }
            TermKind::Variable { .. }
            | TermKind::Bool(_)
            | TermKind::Int(_)
            | TermKind::String(_)
            | TermKind::Bytes(_)
            | TermKind::Bottom { .. } => {}
        }
    }
    false
}

fn check_term_inner(
    term: &Term,
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
    depth: usize,
    memo: &mut Option<FxHashMap<Term, DefinednessResult>>,
) -> DefinednessResult {
    if matches!(term.kind(), TermKind::Bottom { .. }) {
        return DefinednessResult::Bottom;
    }
    if term.flags().contains(TermFlags::IS_CEIL_FREE) {
        return DefinednessResult::Defined;
    }
    if let Some(m) = memo.as_ref()
        && let Some(cached) = m.get(term)
    {
        return cached.clone();
    }

    let next_depth = depth.saturating_add(1);
    let result = match term.kind() {
        TermKind::Bottom { .. } => DefinednessResult::Bottom,
        TermKind::Variable { is_set: false, .. }
        | TermKind::Bool(_)
        | TermKind::Int(_)
        | TermKind::String(_)
        | TermKind::Bytes(_) => DefinednessResult::Defined,
        TermKind::DomainValue { .. } => {
            if table.is_some_and(|t| contains_held_invalid_domain_value(term, t)) {
                DefinednessResult::Unknown(Predicate::ceil(term.clone()))
            } else if term.is_ceil_free() {
                DefinednessResult::Defined
            } else {
                DefinednessResult::Unknown(Predicate::ceil(term.clone()))
            }
        }
        TermKind::Variable { is_set: true, .. } => {
            DefinednessResult::Unknown(Predicate::ceil(term.clone()))
        }
        TermKind::Injection { child, .. } => {
            check_term_inner(child, table, reading_policy, next_depth, memo)
        }
        TermKind::As { pattern, .. } => {
            check_term_inner(pattern, table, reading_policy, next_depth, memo)
        }
        TermKind::BuiltinList { items, .. } => {
            let mut residuals = Vec::new();
            for item in items {
                match check_term_inner(item, table, reading_policy, next_depth, memo) {
                    DefinednessResult::Defined => {}
                    DefinednessResult::Bottom => return DefinednessResult::Bottom,
                    DefinednessResult::Unknown(pred) => residuals.push(pred),
                }
            }
            combine_residuals(residuals)
        }
        TermKind::Application { symbol, args } => {
            check_application_definedness(term, symbol, args, table, reading_policy, next_depth, memo)
        }
        TermKind::BuiltinSet { elements, .. } => {
            check_set_definedness(elements, table, reading_policy, next_depth, memo)
        }
        TermKind::BuiltinMap { entries, .. } => {
            check_map_definedness(entries, table, reading_policy, next_depth, memo)
        }
    };

    if depth >= MEMO_DEPTH_THRESHOLD || memo.is_some() {
        memo.get_or_insert_with(FxHashMap::default)
            .insert(term.clone(), result.clone());
    }
    result
}

fn check_application_definedness(
    term: &Term,
    symbol: &Symbol,
    args: &[Term],
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
    next_depth: usize,
    memo: &mut Option<FxHashMap<Term, DefinednessResult>>,
) -> DefinednessResult {
    let mut arg_residuals = Vec::new();
    for arg in args {
        match check_term_inner(arg, table, reading_policy, next_depth, memo) {
            DefinednessResult::Defined => {}
            DefinednessResult::Bottom => return DefinednessResult::Bottom,
            DefinednessResult::Unknown(pred) => arg_residuals.push(pred),
        }
    }

    if is_total_symbol(symbol) {
        return combine_residuals(arg_residuals);
    }
    if arg_residuals.is_empty() && is_defined_hook_application(term, symbol, args, table) {
        return DefinednessResult::Defined;
    }
    DefinednessResult::Unknown(Predicate::ceil(term.clone()))
}

/// Coarse IEEE 754 value classification for unnamed/symbolic float expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FloatValueClass {
    NaN,
    Zero,
    NonZeroFinite,
    Infinite,
}

/// Infers the guaranteed `(FloatValueClass, FloatFormat)` of a float literal or stuck float hook
/// application (such as `FLOAT.neg(NaN)` or `FLOAT.floor(0.5)`).
pub(crate) fn infer_float_class(term: &Term) -> Option<(FloatValueClass, FloatFormat)> {
    match term.kind() {
        TermKind::DomainValue { value, .. } => {
            let lit = FloatLiteral::parse(value).ok()?;
            let cls = match lit.kind {
                FloatValueKind::NaN => FloatValueClass::NaN,
                FloatValueKind::Infinity { .. } => FloatValueClass::Infinite,
                FloatValueKind::Zero { .. } => FloatValueClass::Zero,
                FloatValueKind::Finite(_) if lit.infinity_sign().is_some() => {
                    FloatValueClass::Infinite
                }
                FloatValueKind::Finite(_) => FloatValueClass::NonZeroFinite,
            };
            Some((cls, lit.format))
        }
        TermKind::Application { symbol, args } => {
            let hook_id = symbol.hook()?;
            let desc = descriptor(hook_id)?;
            match (desc.canonical_name, args.as_ref()) {
                ("FLOAT.neg" | "FLOAT.abs", [a]) => {
                    let (cls, fmt) = infer_float_class(a)?;
                    (cls == FloatValueClass::NaN).then_some((FloatValueClass::NaN, fmt))
                }
                ("FLOAT.floor" | "FLOAT.ceil" | "FLOAT.trunc", [a]) => {
                    if let TermKind::DomainValue { value, .. } = a.kind()
                        && let Ok(Some(f)) = ExactFloat::parse(value)
                        && !f.is_nan()
                    {
                        let res = match desc.canonical_name {
                            "FLOAT.floor" => f.floor(),
                            "FLOAT.ceil" => f.ceil(),
                            _ => f.trunc(),
                        };
                        if res.is_zero() {
                            return Some((FloatValueClass::Zero, f.format));
                        }
                    }
                    None
                }
                (
                    "FLOAT.add"
                    | "FLOAT.sub"
                    | "FLOAT.mul"
                    | "FLOAT.div"
                    | "FLOAT.rem"
                    | "FLOAT.pow",
                    [a, b],
                ) => {
                    let (ca, fa) = infer_float_class(a)?;
                    let (cb, fb) = infer_float_class(b)?;
                    if fa == fb {
                        if ca == FloatValueClass::NaN || cb == FloatValueClass::NaN {
                            return Some((FloatValueClass::NaN, fa));
                        }
                        if matches!(desc.canonical_name, "FLOAT.div" | "FLOAT.rem")
                            && ca == FloatValueClass::Zero
                            && cb == FloatValueClass::Zero
                        {
                            return Some((FloatValueClass::NaN, fa));
                        }
                        if desc.canonical_name == "FLOAT.rem"
                            && (cb == FloatValueClass::Zero || ca == FloatValueClass::Infinite)
                        {
                            return Some((FloatValueClass::NaN, fa));
                        }
                        if matches!(desc.canonical_name, "FLOAT.add" | "FLOAT.sub")
                            && ca == FloatValueClass::Infinite
                            && cb == FloatValueClass::Infinite
                        {
                            // IEEE 754 §7.2: only `(+∞) + (−∞)` and `(+∞) − (+∞)` (and their
                            // mirrors) are invalid; same-direction infinities stay infinite.
                            let negative_a = float_dv_infinity_sign(a)?;
                            let negative_b = float_dv_infinity_sign(b)?;
                            let same_direction = if desc.canonical_name == "FLOAT.add" {
                                negative_a == negative_b
                            } else {
                                negative_a != negative_b
                            };
                            let cls = if same_direction {
                                FloatValueClass::Infinite
                            } else {
                                FloatValueClass::NaN
                            };
                            return Some((cls, fa));
                        }
                    }
                    None
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Returns `Some(negative)` when `term` is a float domain value denoting a signed infinity.
fn float_dv_infinity_sign(term: &Term) -> Option<bool> {
    match term.kind() {
        TermKind::DomainValue { value, .. } => FloatLiteral::parse(value).ok()?.infinity_sign(),
        _ => None,
    }
}

fn is_valid_float_dv(term: &Term) -> bool {
    matches!(term.kind(), TermKind::DomainValue { value, .. } if FloatLiteral::parse(value).is_ok())
}

fn is_defined_hook_application(
    term: &Term,
    symbol: &Symbol,
    args: &[Term],
    table: Option<&SymbolTable>,
) -> bool {
    let Some(hook_id) = symbol.hook() else {
        return false;
    };
    let Some(desc) = descriptor(hook_id) else {
        return false;
    };
    match (desc.canonical_name, args) {
        (
            "FLOAT.add"
            | "FLOAT.sub"
            | "FLOAT.mul"
            | "FLOAT.div"
            | "FLOAT.rem"
            | "FLOAT.pow",
            [a, b],
        ) => is_valid_float_dv(a) && is_valid_float_dv(b),
        ("FLOAT.min" | "FLOAT.max", [a, b]) => {
            matches!(
                (a.kind(), b.kind()),
                (
                    TermKind::DomainValue { value: va, .. },
                    TermKind::DomainValue { value: vb, .. }
                ) if FloatLiteral::parse(va).ok().zip(FloatLiteral::parse(vb).ok()).is_some_and(|(la, lb)| la.format == lb.format)
            )
        }
        ("FLOAT.log", [a]) => {
            matches!(
                a.kind(),
                TermKind::DomainValue { value, .. }
                    if ExactFloat::parse(value).is_ok_and(|opt| opt.is_some_and(|f| {
                        (f.is_nan() && f.format == FloatFormat::F64)
                            || (!f.is_nan() && !f.is_sign_negative())
                    }))
            )
        }
        ("JSON.string2json" | "JSON.parse", [a]) => {
            matches!(a.kind(), TermKind::String(s) if crate::native::hooks_extra::is_valid_rfc8259_json(s))
        }
        ("KREFLECTION.printKORE", [_]) => true,
        ("RANGEMAP.elementRng" | "RANGEMAP.concat", _) => {
            table.is_some_and(|t| crate::native::hooks_extra::is_valid_defined_rangemap(term, t))
        }
        ("RANGEMAP.choice", [m]) => {
            table.is_some_and(|t| crate::native::hooks_extra::is_nonempty_valid_rangemap(m, t))
        }
        ("FLOAT.root", [f, n]) => {
            is_valid_float_dv(f) && matches!(n.kind(), TermKind::Int(deg) if deg.is_positive())
        }
        ("FLOAT.round", [f, p, e]) => {
            is_valid_float_dv(f)
                && matches!(
                    (p.kind(), e.kind()),
                    (TermKind::Int(pv), TermKind::Int(ev))
                        if pv.to_u32().is_some_and(|pu| pu >= 2)
                            && ev.to_u32().is_some_and(|eu| eu >= 1)
                )
        }
        ("JSON.json2string", [a]) => a.is_ground() && a.is_ceil_free(),
        _ => false,
    }
}

fn check_set_definedness(
    elements: &PersistentSet,
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
    next_depth: usize,
    memo: &mut Option<FxHashMap<Term, DefinednessResult>>,
) -> DefinednessResult {
    let mut residuals = Vec::new();
    for elem in elements {
        match check_term_inner(elem, table, reading_policy, next_depth, memo) {
            DefinednessResult::Defined => {}
            DefinednessResult::Bottom => return DefinednessResult::Bottom,
            DefinednessResult::Unknown(pred) => residuals.push(pred),
        }
    }

    if elements.len() > 1 && !elements.is_validated_distinct() {
        if let Some(has_duplicate) = try_linear_canonical_uniqueness(elements.iter()) {
            if has_duplicate {
                return DefinednessResult::Bottom;
            }
            return combine_residuals(residuals);
        }

        let elem_vec: Vec<&Term> = elements.iter().collect();
        for (i, left) in elem_vec.iter().enumerate() {
            for right in &elem_vec[i + 1..] {
                match check_terms_apart_opt_table(left, right, table, reading_policy) {
                    Apartness::Apart => {}
                    Apartness::Equal => return DefinednessResult::Bottom,
                    Apartness::Unknown => {
                        residuals.push(Predicate::not(Predicate::equals(
                            (*left).clone(),
                            (*right).clone(),
                        )));
                    }
                }
            }
        }
    }

    combine_residuals(residuals)
}

fn check_map_definedness(
    entries: &PersistentMap,
    table: Option<&SymbolTable>,
    reading_policy: ReadingPolicy,
    next_depth: usize,
    memo: &mut Option<FxHashMap<Term, DefinednessResult>>,
) -> DefinednessResult {
    let mut residuals = Vec::new();
    for (key, value) in entries {
        match check_term_inner(key, table, reading_policy, next_depth, memo) {
            DefinednessResult::Defined => {}
            DefinednessResult::Bottom => return DefinednessResult::Bottom,
            DefinednessResult::Unknown(pred) => residuals.push(pred),
        }
        match check_term_inner(value, table, reading_policy, next_depth, memo) {
            DefinednessResult::Defined => {}
            DefinednessResult::Bottom => return DefinednessResult::Bottom,
            DefinednessResult::Unknown(pred) => residuals.push(pred),
        }
    }

    if entries.len() > 1 && !entries.is_validated_distinct() {
        if let Some(has_duplicate) =
            try_linear_canonical_uniqueness(entries.iter().map(|(key, _)| key))
        {
            if has_duplicate {
                return DefinednessResult::Bottom;
            }
            return combine_residuals(residuals);
        }

        let entry_vec: Vec<&(Term, Term)> = entries.iter().collect();
        for (i, (left_key, _)) in entry_vec.iter().enumerate() {
            for (right_key, _) in &entry_vec[i + 1..] {
                match check_terms_apart_opt_table(left_key, right_key, table, reading_policy) {
                    Apartness::Apart => {}
                    Apartness::Equal => return DefinednessResult::Bottom,
                    Apartness::Unknown => {
                        residuals.push(Predicate::not(Predicate::equals(
                            left_key.clone(),
                            right_key.clone(),
                        )));
                    }
                }
            }
        }
    }

    combine_residuals(residuals)
}

fn try_linear_canonical_uniqueness<'a, I>(keys: I) -> Option<bool>
where
    I: Iterator<Item = &'a Term> + Clone,
{
    let mut first_sort = None;
    for key in keys.clone() {
        if !is_strictly_canonical_ground_value(key) {
            return None;
        }
        let sort = key.sort();
        if let Some(expected) = first_sort {
            if sort != expected {
                return None;
            }
        } else {
            first_sort = Some(sort);
        }
    }

    let mut seen = FxHashSet::default();
    for key in keys {
        if !seen.insert(key) {
            return Some(true);
        }
    }
    Some(false)
}

fn is_strictly_canonical_ground_value(term: &Term) -> bool {
    if !term.is_ground() || !term.is_constructor_like() || term.contains_overloaded() {
        return false;
    }

    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Bool(_)
            | TermKind::Int(_)
            | TermKind::String(_)
            | TermKind::Bytes(_) => {}
            TermKind::Application { symbol, args } => {
                if !is_free_constructor(symbol) {
                    return false;
                }
                stack.extend(args.iter());
            }
            TermKind::BuiltinList { items, .. } => {
                stack.extend(items.iter());
            }
            TermKind::Variable { .. }
            | TermKind::DomainValue { .. }
            | TermKind::BuiltinSet { .. }
            | TermKind::BuiltinMap { .. }
            | TermKind::Injection { .. }
            | TermKind::As { .. }
            | TermKind::Bottom { .. } => return false,
        }
    }
    true
}

fn is_free_constructor(symbol: &Symbol) -> bool {
    let flags = symbol.flags();
    let non_free_mask = SymbolFlags::FUNCTION
        | SymbolFlags::MACRO
        | SymbolFlags::OVERLOADED
        | SymbolFlags::COMMUTATIVE
        | SymbolFlags::ASSOCIATIVE
        | SymbolFlags::IDEMPOTENT;
    flags.contains(SymbolFlags::CONSTRUCTOR) && !flags.intersects(non_free_mask)
}

fn is_total_symbol(symbol: &Symbol) -> bool {
    let flags = symbol.flags();
    if flags.contains(SymbolFlags::MACRO) {
        return false;
    }
    let is_ctor = flags.contains(SymbolFlags::CONSTRUCTOR) && !flags.contains(SymbolFlags::FUNCTION);
    is_ctor
        || flags.intersects(
            SymbolFlags::TOTAL | SymbolFlags::FUNCTIONAL | SymbolFlags::CEIL_FREE,
        )
}

fn is_at_most_single_valued(term: &Term) -> bool {
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Variable { is_set, .. } => {
                if *is_set {
                    return false;
                }
            }
            TermKind::Bool(_)
            | TermKind::Int(_)
            | TermKind::String(_)
            | TermKind::Bytes(_)
            | TermKind::DomainValue { .. }
            | TermKind::Bottom { .. } => {}
            TermKind::Injection { child, .. } => stack.push(child),
            TermKind::As { pattern, .. } => stack.push(pattern),
            TermKind::BuiltinList { items, .. } => stack.extend(items.iter()),
            TermKind::BuiltinSet { elements, .. } => stack.extend(elements.iter()),
            TermKind::BuiltinMap { entries, .. } => {
                for (key, value) in entries {
                    stack.push(key);
                    stack.push(value);
                }
            }
            TermKind::Application { symbol, args } => {
                let single_valued = symbol.flags().intersects(
                    SymbolFlags::CONSTRUCTOR | SymbolFlags::FUNCTION | SymbolFlags::FUNCTIONAL,
                );
                if !single_valued {
                    return false;
                }
                stack.extend(args.iter());
            }
        }
    }
    true
}

fn combine_residuals(mut residuals: Vec<Predicate>) -> DefinednessResult {
    match residuals.len() {
        0 => DefinednessResult::Defined,
        1 => {
            if let Some(single) = residuals.pop() {
                DefinednessResult::Unknown(single)
            } else {
                DefinednessResult::Defined
            }
        }
        _ => DefinednessResult::Unknown(Predicate::and(residuals)),
    }
}

#[cfg(test)]
mod tests {
    use crate::native::definedness::{
        Apartness, DefinednessResult, check_term_definedness, check_terms_apart,
    };
    use crate::native::predicate::{Predicate, PredicateKind};
    use crate::native::symbol::{DefinitionEpoch, SortId, SymbolFlags, SymbolTable};
    use crate::native::term::Term;
    use crate::request::ReadingPolicy;

    struct Fixture {
        table: SymbolTable,
        sort_int: SortId,
        sort_kitem: SortId,
        sort_set: SortId,
        sort_map: SortId,
        sort_list: SortId,
    }

    impl Fixture {
        fn new() -> Self {
            let mut table = SymbolTable::new(DefinitionEpoch::new(100));
            let sort_int = table.intern_sort("SortInt").id();
            let sort_kitem = table.intern_sort("SortKItem").id();
            let sort_set = table.intern_sort("SortSet").id();
            let sort_map = table.intern_sort("SortMap").id();
            let sort_list = table.intern_sort("SortList").id();
            Self {
                table,
                sort_int,
                sort_kitem,
                sort_set,
                sort_map,
                sort_list,
            }
        }
    }

    #[test]
    fn ground_set_of_distinct_constructors_is_defined() {
        let mut fx = Fixture::new();
        let tag_a = fx.table.intern_symbol(
            "tagA",
            &[fx.sort_int],
            fx.sort_kitem,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let tag_b = fx.table.intern_symbol(
            "tagB",
            &[fx.sort_int],
            fx.sort_kitem,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let e1 = Term::application(tag_a.clone(), [Term::int_literal(fx.sort_int, 1_i64)]);
        let e2 = Term::application(tag_a, [Term::int_literal(fx.sort_int, 2_i64)]);
        let e3 = Term::application(tag_b, [Term::int_literal(fx.sort_int, 1_i64)]);
        let set = Term::builtin_set(fx.sort_set, [e1, e2, e3]);

        assert_eq!(
            check_term_definedness(&set, ReadingPolicy::strict()),
            DefinednessResult::Defined
        );
    }

    #[test]
    fn ground_set_with_duplicate_constructor_is_bottom() {
        let fx = Fixture::new();
        let one = Term::int_literal(fx.sort_int, 1_i64);
        let duplicate_set = Term::builtin_set(fx.sort_set, [one.clone(), one]);

        assert_eq!(
            check_term_definedness(&duplicate_set, ReadingPolicy::strict()),
            DefinednessResult::Bottom
        );
    }

    #[test]
    fn ground_set_with_partial_function_application_is_never_defined() {
        let mut fx = Fixture::new();
        let div_int = fx.table.intern_symbol(
            "divInt",
            &[fx.sort_int, fx.sort_int],
            fx.sort_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let div_by_zero = Term::application(
            div_int,
            [
                Term::int_literal(fx.sort_int, 1_i64),
                Term::int_literal(fx.sort_int, 0_i64),
            ],
        );
        assert!(div_by_zero.is_ground());

        let single_set = Term::builtin_set(fx.sort_set, [div_by_zero.clone()]);
        assert!(single_set.is_ground());
        assert_eq!(
            check_term_definedness(&single_set, ReadingPolicy::strict()),
            DefinednessResult::Unknown(Predicate::ceil(div_by_zero.clone()))
        );

        let pair_set = Term::builtin_set(
            fx.sort_set,
            [Term::int_literal(fx.sort_int, 7_i64), div_by_zero.clone()],
        );
        assert!(pair_set.is_ground());
        match check_term_definedness(&pair_set, ReadingPolicy::strict()) {
            DefinednessResult::Unknown(pred) => {
                assert!(matches!(pred.kind(), PredicateKind::And(items) if items.len() == 2));
            }
            other => panic!("expected Unknown residual for partial element in set, got {other:?}"),
        }
    }

    #[test]
    fn symbolic_set_with_variable_element_returns_unknown_apartness() {
        let fx = Fixture::new();
        let x = Term::element_variable(0, fx.sort_int);
        let one = Term::int_literal(fx.sort_int, 1_i64);
        let set = Term::builtin_set(fx.sort_set, [x.clone(), one.clone()]);

        assert_eq!(
            check_term_definedness(&set, ReadingPolicy::strict()),
            DefinednessResult::Unknown(Predicate::not(Predicate::equals(x.clone(), one)))
        );

        let dup_var_set = Term::builtin_set(fx.sort_set, [x.clone(), x]);
        assert_eq!(
            check_term_definedness(&dup_var_set, ReadingPolicy::strict()),
            DefinednessResult::Bottom
        );
    }

    #[test]
    fn ground_map_checks_keys_and_values_recursively() {
        let mut fx = Fixture::new();
        let total_add = fx.table.intern_symbol(
            "addInt",
            &[fx.sort_int, fx.sort_int],
            fx.sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );
        let div_int = fx.table.intern_symbol(
            "divInt",
            &[fx.sort_int, fx.sort_int],
            fx.sort_int,
            SymbolFlags::FUNCTION,
            None,
        );

        let k1 = Term::int_literal(fx.sort_int, 1_i64);
        let k2 = Term::int_literal(fx.sort_int, 2_i64);
        let total_val = Term::application(total_add, [k1.clone(), k2.clone()]);
        let partial_val = Term::application(
            div_int,
            [k1.clone(), Term::int_literal(fx.sort_int, 0_i64)],
        );

        let defined_map = Term::builtin_map(
            fx.sort_map,
            [(k1.clone(), total_val.clone()), (k2.clone(), k1.clone())],
        );
        assert_eq!(
            check_term_definedness(&defined_map, ReadingPolicy::strict()),
            DefinednessResult::Defined
        );

        let duplicate_key_map = Term::builtin_map(
            fx.sort_map,
            [(k1.clone(), total_val.clone()), (k1.clone(), k2.clone())],
        );
        assert_eq!(
            check_term_definedness(&duplicate_key_map, ReadingPolicy::strict()),
            DefinednessResult::Bottom
        );

        let partial_single_map =
            Term::builtin_map(fx.sort_map, [(k1.clone(), partial_val.clone())]);
        assert_eq!(
            check_term_definedness(&partial_single_map, ReadingPolicy::strict()),
            DefinednessResult::Unknown(Predicate::ceil(partial_val.clone()))
        );

        let partial_multi_map = Term::builtin_map(
            fx.sort_map,
            [(k1, total_val), (k2, partial_val.clone())],
        );
        assert_eq!(
            check_term_definedness(&partial_multi_map, ReadingPolicy::strict()),
            DefinednessResult::Unknown(Predicate::ceil(partial_val))
        );
    }

    #[test]
    fn list_injection_variables_and_bottom_follow_definedness_rules() {
        let mut fx = Fixture::new();
        let total_fn = fx.table.intern_symbol(
            "inc",
            &[fx.sort_int],
            fx.sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );

        let bottom = Term::bottom(fx.sort_int);
        assert_eq!(
            check_term_definedness(&bottom, ReadingPolicy::strict()),
            DefinednessResult::Bottom
        );

        let strict_call = Term::application(total_fn, [bottom.clone()]);
        assert_eq!(
            check_term_definedness(&strict_call, ReadingPolicy::strict()),
            DefinednessResult::Bottom
        );

        let list_with_bottom = Term::builtin_list(
            fx.sort_list,
            [Term::int_literal(fx.sort_int, 1_i64), bottom],
        );
        assert_eq!(
            check_term_definedness(&list_with_bottom, ReadingPolicy::strict()),
            DefinednessResult::Bottom
        );

        let set_var = Term::set_variable(3, fx.sort_int);
        assert_eq!(
            check_term_definedness(&set_var, ReadingPolicy::strict()),
            DefinednessResult::Unknown(Predicate::ceil(set_var.clone()))
        );

        let injected_set_var = Term::injection(fx.sort_int, fx.sort_kitem, set_var.clone());
        assert_eq!(
            check_term_definedness(&injected_set_var, ReadingPolicy::strict()),
            DefinednessResult::Unknown(Predicate::ceil(set_var))
        );

        let inj_one = Term::injection(
            fx.sort_int,
            fx.sort_kitem,
            Term::int_literal(fx.sort_int, 1_i64),
        );
        let inj_two = Term::injection(
            fx.sort_int,
            fx.sort_kitem,
            Term::int_literal(fx.sort_int, 2_i64),
        );
        assert_eq!(
            check_terms_apart(&inj_one, &inj_two, ReadingPolicy::strict()),
            Apartness::Apart
        );
    }

    #[test]
    fn stuck_float_floor_at_p64x15_is_not_classed_as_value() {
        use kayo_hooks::lookup_hook;

        let mut fx = Fixture::new();
        let sort_float = fx.table.intern_sort("SortFloat").id();
        let floor_sym = fx.table.intern_symbol(
            "LblfloorFloat",
            &[sort_float],
            sort_float,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("FLOAT.floor").expect("FLOAT.floor").id),
        );
        let ceil_sym = fx.table.intern_symbol(
            "LblceilFloat",
            &[sort_float],
            sort_float,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("FLOAT.ceil").expect("FLOAT.ceil").id),
        );
        let trunc_sym = fx.table.intern_symbol(
            "LbltruncFloat",
            &[sort_float],
            sort_float,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("FLOAT.trunc").expect("FLOAT.trunc").id),
        );

        // 1 - 2^-64 at p64x15: parses to 1.0 in binary64, so any f64 shortcut misclassifies it.
        // With ExactFloat, floor/trunc accurately recognize it as Zero at p64x15 while ceil is nonzero.
        let p64x15 = kayo_hooks::FloatFormat::new(64, 15).expect("p64x15");
        let near_one = Term::domain_value(
            sort_float,
            "0.9999999999999999999457898913757247782996273599565029144287109375p64x15",
        );
        for (sym, expected) in [
            (floor_sym, Some((super::FloatValueClass::Zero, p64x15))),
            (trunc_sym, Some((super::FloatValueClass::Zero, p64x15))),
            (ceil_sym, None),
        ] {
            let stuck_app = Term::application(sym, [near_one.clone()]);
            assert_eq!(
                super::infer_float_class(&stuck_app),
                expected,
                "stuck FLOAT rounding application must use ExactFloat rather than f64"
            );
            assert_eq!(
                check_term_definedness(&stuck_app, ReadingPolicy::strict()),
                DefinednessResult::Unknown(Predicate::ceil(stuck_app))
            );
        }
    }

    #[test]
    fn infinity_addition_classes_follow_ieee_754() {
        use kayo_hooks::lookup_hook;

        let mut fx = Fixture::new();
        let sort_float = fx.table.intern_sort("SortFloat").id();
        let mk = |table: &mut SymbolTable, name: &str, hook: &str| {
            table.intern_symbol(
                name,
                &[sort_float, sort_float],
                sort_float,
                SymbolFlags::FUNCTION,
                Some(lookup_hook(hook).expect("float hook").id),
            )
        };
        let add = mk(&mut fx.table, "LbladdFloat", "FLOAT.add");
        let sub = mk(&mut fx.table, "LblsubFloat", "FLOAT.sub");
        let pos = Term::domain_value(sort_float, "Infinity");
        let neg = Term::domain_value(sort_float, "-Infinity");
        let overflow = Term::domain_value(sort_float, "1e400");
        let one = Term::domain_value(sort_float, "1.0");
        let f64_fmt = kayo_hooks::FloatFormat::F64;
        let inf = Some((super::FloatValueClass::Infinite, f64_fmt));
        let nan = Some((super::FloatValueClass::NaN, f64_fmt));
        let cases = [
            (&add, &pos, &pos, inf),
            (&add, &neg, &neg, inf),
            (&add, &pos, &neg, nan),
            (&add, &neg, &pos, nan),
            (&sub, &pos, &neg, inf),
            (&sub, &neg, &pos, inf),
            (&sub, &pos, &pos, nan),
            (&sub, &neg, &neg, nan),
            (&add, &overflow, &pos, inf),
            (&sub, &overflow, &pos, nan),
        ];
        for (sym, l, r, expected) in cases {
            let app = Term::application(sym.clone(), [l.clone(), r.clone()]);
            assert_eq!(super::infer_float_class(&app), expected, "{app:?}");
        }
        assert_eq!(
            super::infer_float_class(&overflow),
            inf,
            "decimal overflow denotes infinity"
        );
        let pos_sum = Term::application(add.clone(), [pos.clone(), pos.clone()]);
        let finite_sum = Term::application(add.clone(), [one.clone(), one]);
        assert_eq!(super::infer_float_class(&finite_sum), None);
        assert_ne!(
            check_terms_apart(&pos_sum, &pos, ReadingPolicy::strict()),
            Apartness::Apart,
            "+Inf + +Inf must not be judged apart from +Inf"
        );
        let nested = Term::application(add, [pos_sum, neg]);
        assert_eq!(
            super::infer_float_class(&nested),
            None,
            "unknown infinity direction makes no class claim"
        );
    }
}
