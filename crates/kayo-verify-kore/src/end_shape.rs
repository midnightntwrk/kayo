//! Corpus `<answer>` and `finals` shape validation (`SCHEMA.md` 2.3).

use kayo_check::{AnswerShapeCheck, AnswerTerm};
use kayo_kore::ast::{Identifier, Pattern, Sort, Variable};
use kayo_kore::kast_bridge::{KastTerm, kast_to_pattern};
use kayo_kore::string::unquote_strict;
use kayo_kore::tools::{decode_kore_label, free_variables};
use serde::{Deserialize, Serialize};

// =============================================================================
// 6. End shape violation (`SCHEMA.md` 2.3 `<answer>` + finals shape checker)
// =============================================================================

/// Exact failure category for a final pattern violating `SCHEMA.md` section 2.3.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum EndShapeViolationKind {
    /// Final is `\bottom{S}()` at the end's sort.
    Bottom,
    /// Final is `\or{S}(...)` at the end's sort.
    Disjunction,
    /// Final is neither a term nor an `\and`.
    NotTermOrConjunction,
    /// Final is an `\and` at a sort different from the end's sort.
    ConjunctionSort {
        /// Actual sort of the `\and`.
        found: Sort,
    },
    /// Final `\and` contains no term operand.
    NoState,
    /// Final `\and` contains more than one term operand.
    SeveralStates {
        /// Index of the first term operand.
        first: usize,
        /// Index of the second term operand.
        operand: usize,
    },
    /// Operand of `\and` is neither a term nor a valid condition.
    NotCondition {
        /// Index of the offending operand.
        operand: usize,
    },
    /// Condition operand uses a connective or predicate result sort other than the `\and`'s sort.
    ConditionSort {
        /// Index of the offending operand.
        operand: usize,
    },
    /// Outer `\exists` binder is at a sort other than the end's sort.
    BinderSort {
        /// Actual sort of the `\exists`.
        found: Sort,
    },
    /// Outer `\exists` binder binds a variable not read free by the state term (or shadowed).
    BinderNotInState {
        /// Name of the unused/shadowed variable.
        variable: String,
    },
}

impl EndShapeViolationKind {
    /// Returns the camelCase kind string matching `k-rust`'s `endShapeViolation`.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        match self {
            Self::Bottom => "bottom",
            Self::Disjunction => "disjunction",
            Self::NotTermOrConjunction => "notTermOrConjunction",
            Self::ConjunctionSort { .. } => "conjunctionSort",
            Self::NoState => "noState",
            Self::SeveralStates { .. } => "severalStates",
            Self::NotCondition { .. } => "notCondition",
            Self::ConditionSort { .. } => "conditionSort",
            Self::BinderSort { .. } => "binderSort",
            Self::BinderNotInState { .. } => "binderNotInState",
        }
    }
}

/// First final in a `finals` list violating `SCHEMA.md` section 2.3's final shape.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EndShapeViolation {
    /// Zero-based index of the offending final.
    pub index: usize,
    /// Violation kind.
    pub kind: EndShapeViolationKind,
    /// Human-readable diagnostic message.
    pub message: String,
}

impl std::fmt::Display for EndShapeViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// Checks whether every final in `finals` conforms to `SCHEMA.md` 2.3's conditioned-final shape
/// at `sort` (matching `k-rust`'s `kore::end_form::end_shape_violation`).
///
/// Returns `None` when every final is well-shaped, or the first [`EndShapeViolation`].
#[must_use]
pub fn end_shape_violation_finals(sort: &Sort, finals: &[Pattern]) -> Option<EndShapeViolation> {
    finals.iter().enumerate().find_map(|(index, pattern)| {
        check_final_shape(sort, pattern).map(|kind| {
            let message = format_shape_violation(index, &kind);
            EndShapeViolation {
                index,
                kind,
                message,
            }
        })
    })
}

fn format_shape_violation(index: usize, kind: &EndShapeViolationKind) -> String {
    match kind {
        EndShapeViolationKind::Bottom => {
            format!("final {index} is \\bottom at the end's sort, which the normal form drops")
        }
        EndShapeViolationKind::Disjunction => format!(
            "final {index} is an \\or at the end's sort; its disjuncts are written as separate finals"
        ),
        EndShapeViolationKind::NotTermOrConjunction => {
            format!("final {index} is neither a term nor an \\and")
        }
        EndShapeViolationKind::ConjunctionSort { .. } => {
            format!("final {index} is an \\and at a sort other than the end's")
        }
        EndShapeViolationKind::NoState => {
            format!("final {index} is an \\and with no term operand")
        }
        EndShapeViolationKind::SeveralStates { first, operand } => format!(
            "final {index} is an \\and with term operands {first} and {operand}; it holds exactly one"
        ),
        EndShapeViolationKind::NotCondition { operand } => format!(
            "operand {operand} of final {index} is neither a term nor a condition (a predicate, or \\not of a term or of \\exists over a term)"
        ),
        EndShapeViolationKind::ConditionSort { operand } => format!(
            "operand {operand} of final {index} is a condition at a sort other than its \\and's"
        ),
        EndShapeViolationKind::BinderSort { .. } => {
            format!("final {index} has an \\exists binder at a sort other than the end's")
        }
        EndShapeViolationKind::BinderNotInState { variable } => format!(
            "final {index} has an \\exists binder of {variable}, which its state does not read; a variable a condition alone reads is bound inside its \\ceil"
        ),
    }
}

fn is_kore_term(pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::Application { args, .. }
            | Pattern::LeftAssoc { args, .. }
            | Pattern::RightAssoc { args, .. } => work.extend(args.iter()),
            Pattern::DomainValue { .. } | Pattern::ElementVariable { .. } => {}
            _ => return false,
        }
    }
    true
}

fn check_final_shape(sort: &Sort, pattern: &Pattern) -> Option<EndShapeViolationKind> {
    let mut current = pattern;
    let mut binders: Vec<&Variable> = Vec::new();
    while let Pattern::Exists {
        sort: exists_sort,
        variable,
        body,
    } = current
    {
        if exists_sort != sort {
            return Some(EndShapeViolationKind::BinderSort {
                found: exists_sort.clone(),
            });
        }
        binders.push(variable);
        current = body;
    }
    let state = match check_body_shape(sort, current) {
        Ok(state) => state,
        Err(kind) => return Some(kind),
    };
    let read = free_variables(state);
    binders.iter().enumerate().find_map(|(at, variable)| {
        let shadowed = binders[at + 1..].contains(variable);
        (shadowed || !read.element_vars.contains(*variable)).then(|| {
            EndShapeViolationKind::BinderNotInState {
                variable: variable.name.as_str().to_owned(),
            }
        })
    })
}

fn check_body_shape<'a>(
    sort: &Sort,
    pattern: &'a Pattern,
) -> Result<&'a Pattern, EndShapeViolationKind> {
    if is_kore_term(pattern) {
        return Ok(pattern);
    }
    let (conj_sort, operands) = match pattern {
        Pattern::And { sort, args } => (sort, args),
        Pattern::Bottom { sort: bottom } if bottom == sort => {
            return Err(EndShapeViolationKind::Bottom);
        }
        Pattern::Or { sort: or_sort, .. } if or_sort == sort => {
            return Err(EndShapeViolationKind::Disjunction);
        }
        _ => return Err(EndShapeViolationKind::NotTermOrConjunction),
    };
    if conj_sort != sort {
        return Err(EndShapeViolationKind::ConjunctionSort {
            found: conj_sort.clone(),
        });
    }
    let mut state = None;
    for (operand, item) in operands.iter().enumerate() {
        if is_kore_term(item) {
            if let Some((first, _)) = state {
                return Err(EndShapeViolationKind::SeveralStates { first, operand });
            }
            state = Some((operand, item));
            continue;
        }
        match classify_condition(sort, item) {
            ConditionKind::Sorted => {}
            ConditionKind::OtherSort => {
                return Err(EndShapeViolationKind::ConditionSort { operand });
            }
            ConditionKind::Not => return Err(EndShapeViolationKind::NotCondition { operand }),
        }
    }
    state
        .map(|(_, s)| s)
        .ok_or(EndShapeViolationKind::NoState)
}

enum ConditionKind {
    Sorted,
    OtherSort,
    Not,
}

fn classify_condition(sort: &Sort, pattern: &Pattern) -> ConditionKind {
    if let Pattern::Not {
        sort: not_sort,
        arg,
    } = pattern
    {
        let mut sorted = not_sort == sort;
        let mut body = arg.as_ref();
        while let Pattern::Exists {
            sort: exists_sort,
            body: inner,
            ..
        } = body
        {
            sorted &= exists_sort == sort;
            body = inner;
        }
        if is_kore_term(body) {
            return if sorted {
                ConditionKind::Sorted
            } else {
                ConditionKind::OtherSort
            };
        }
    }
    let mut sorted = true;
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        let at = match node {
            Pattern::Top { sort } | Pattern::Bottom { sort } => sort,
            Pattern::Ceil { result_sort, .. }
            | Pattern::Floor { result_sort, .. }
            | Pattern::Equals { result_sort, .. }
            | Pattern::In { result_sort, .. } => result_sort,
            Pattern::Not { sort, arg } => {
                work.push(arg);
                sort
            }
            Pattern::And { sort, args } | Pattern::Or { sort, args } => {
                work.extend(args.iter());
                sort
            }
            _ => return ConditionKind::Not,
        };
        sorted &= at == sort;
    }
    if sorted {
        ConditionKind::Sorted
    } else {
        ConditionKind::OtherSort
    }
}

fn check_final_inferred_sort(index: usize, pattern: &Pattern) -> Option<String> {
    match pattern {
        Pattern::Bottom { sort } => {
            end_shape_violation_finals(sort, std::slice::from_ref(pattern))
                .map(|v| format_shape_violation(index, &v.kind))
        }
        Pattern::Or { sort, .. } => {
            end_shape_violation_finals(sort, std::slice::from_ref(pattern))
                .map(|v| format_shape_violation(index, &v.kind))
        }
        Pattern::Exists { sort, .. } | Pattern::And { sort, .. } => {
            check_final_shape(sort, pattern).map(|kind| format_shape_violation(index, &kind))
        }
        other if is_kore_term(other) => None,
        _ => Some(format_shape_violation(
            index,
            &EndShapeViolationKind::NotTermOrConjunction,
        )),
    }
}

fn normalize_answer_label(label: &str) -> String {
    decode_kore_label(label)
}

fn unwrap_kast_inj(mut term: &KastTerm) -> &KastTerm {
    while let KastTerm::Apply { label, args } = term {
        let decoded = normalize_answer_label(label);
        if (decoded == "inj" || label == "inj" || label.starts_with("inj{")) && args.len() == 1 {
            term = &args[0];
        } else {
            break;
        }
    }
    term
}

fn extract_kast_set_items(set_term: &KastTerm) -> Result<Vec<&KastTerm>, String> {
    let mut items = Vec::new();
    let mut work = vec![unwrap_kast_inj(set_term)];
    while let Some(node) = work.pop() {
        let KastTerm::Apply { label, args } = node else {
            return Err("expected a Set term, found a token".to_owned());
        };
        let decoded = normalize_answer_label(label);
        match (decoded.as_str(), args.as_slice()) {
            (".Set", []) => {}
            ("SetItem", [elem]) => items.push(unwrap_kast_inj(elem)),
            ("_Set_", [left, right]) => {
                work.push(unwrap_kast_inj(right));
                work.push(unwrap_kast_inj(left));
            }
            _ => {
                return Err(format!(
                    "malformed Set constructor {label:?} with {} argument(s)",
                    args.len()
                ));
            }
        }
    }
    Ok(items)
}

fn extract_kast_nonempty_string(term: &KastTerm, context: &str) -> Result<String, String> {
    let term = unwrap_kast_inj(term);
    let KastTerm::Token { value, sort } = term else {
        return Err(format!("{context}: expected String token, found application"));
    };
    if sort != "String" && sort != "SortString" {
        return Err(format!(
            "{context}: expected String token sort, found {sort:?}"
        ));
    }
    let decoded = if value.starts_with('"') && value.ends_with('"') && value.len() >= 2 {
        unquote_strict(value, 0)
            .map_err(|err| format!("{context}: invalid String literal {value:?}: {err}"))?
    } else {
        value.clone()
    };
    if decoded.is_empty() {
        return Err(format!("{context}: string payload must be non-empty"));
    }
    Ok(decoded)
}

/// Validates an `<answer>` cell [`KastTerm`] against `SCHEMA.md` section 2.3 and `kore-decls.k`.
///
/// Accepts:
/// - `done(Set)` where every element decodes to a well-shaped final KORE pattern;
/// - `open(Set)` / `nomodel(Set)` with a non-empty set of non-empty `String` entry ids;
/// - `refused(String)` / `unsupported(String)` / `undetermined(String)` with a non-empty `String`;
/// - `unwritable(String, String)` with two non-empty `String` arguments.
///
/// Returns `None` when valid, or `Some(reason)` describing the first structural violation.
#[must_use]
pub fn end_shape_violation(answer: &KastTerm) -> Option<String> {
    let root = unwrap_kast_inj(answer);
    let KastTerm::Apply { label, args } = root else {
        return Some("answer must be an Answer constructor application, found token".to_owned());
    };
    let head = normalize_answer_label(label);
    match head.as_str() {
        "done" => {
            let [set_arg] = args.as_slice() else {
                return Some(format!("done expects 1 argument (Set), got {}", args.len()));
            };
            let items = match extract_kast_set_items(set_arg) {
                Ok(items) => items,
                Err(err) => return Some(format!("done: {err}")),
            };
            for (index, item) in items.iter().enumerate() {
                let pat = match kast_to_pattern(item) {
                    Ok(pat) => pat,
                    Err(err) => {
                        return Some(format!("done final {index} is not a valid KORE pattern: {err}"));
                    }
                };
                if let Some(msg) = check_final_inferred_sort(index, &pat) {
                    return Some(msg);
                }
            }
            None
        }
        "open" | "nomodel" => {
            let [set_arg] = args.as_slice() else {
                return Some(format!(
                    "{head} expects 1 argument (Set), got {}",
                    args.len()
                ));
            };
            let items = match extract_kast_set_items(set_arg) {
                Ok(items) => items,
                Err(err) => return Some(format!("{head}: {err}")),
            };
            if items.is_empty() {
                return Some(format!("{head} set must be non-empty"));
            }
            for (index, item) in items.iter().enumerate() {
                if let Err(err) = extract_kast_nonempty_string(item, &format!("{head} item {index}"))
                {
                    return Some(err);
                }
            }
            None
        }
        "refused" | "unsupported" | "undetermined" => {
            let [arg] = args.as_slice() else {
                return Some(format!(
                    "{head} expects 1 argument (String), got {}",
                    args.len()
                ));
            };
            extract_kast_nonempty_string(arg, &head).err()
        }
        "unwritable" => {
            let [sort_arg, entry_arg] = args.as_slice() else {
                return Some(format!(
                    "unwritable expects 2 arguments (String, String), got {}",
                    args.len()
                ));
            };
            if let Err(err) = extract_kast_nonempty_string(sort_arg, "unwritable sort") {
                return Some(err);
            }
            extract_kast_nonempty_string(entry_arg, "unwritable entry").err()
        }
        _ => Some(format!("unknown answer constructor {label:?}")),
    }
}

fn unwrap_kore_inj(mut pattern: &Pattern) -> &Pattern {
    while let Pattern::Application { symbol, args, .. } = pattern {
        if symbol.as_str() == "inj" && args.len() == 1 {
            pattern = &args[0];
        } else {
            break;
        }
    }
    pattern
}

fn extract_kore_set_items(set_pattern: &Pattern) -> Result<Vec<&Pattern>, String> {
    let mut items = Vec::new();
    let mut work = vec![unwrap_kore_inj(set_pattern)];
    while let Some(node) = work.pop() {
        let Pattern::Application { symbol, args, .. } = node else {
            return Err("expected a KORE Set application".to_owned());
        };
        let decoded = normalize_answer_label(symbol.as_str());
        match (decoded.as_str(), args.as_ref()) {
            (".Set", []) => {}
            ("SetItem", [elem]) => items.push(unwrap_kore_inj(elem)),
            ("_Set_", [left, right]) => {
                work.push(unwrap_kore_inj(right));
                work.push(unwrap_kore_inj(left));
            }
            _ => {
                return Err(format!(
                    "malformed KORE Set constructor {:?} with {} argument(s)",
                    symbol.as_str(),
                    args.len()
                ));
            }
        }
    }
    Ok(items)
}

fn extract_kore_nonempty_string<'a>(
    pattern: &'a Pattern,
    context: &str,
) -> Result<&'a str, String> {
    let pattern = unwrap_kore_inj(pattern);
    match pattern {
        Pattern::DomainValue { sort, value } => {
            let is_string_sort = matches!(
                sort,
                Sort::Actual { name, args }
                    if (name.as_str() == "SortString" || name.as_str() == "String")
                        && args.is_empty()
            );
            if !is_string_sort {
                return Err(format!(
                    "{context}: expected SortString domain value, found {}",
                    sort.to_kore_string()
                ));
            }
            if value.is_empty() {
                return Err(format!("{context}: string payload must be non-empty"));
            }
            Ok(value.as_str())
        }
        Pattern::StringLiteral(value) => {
            if value.is_empty() {
                return Err(format!("{context}: string payload must be non-empty"));
            }
            Ok(value.as_str())
        }
        _ => Err(format!(
            "{context}: expected SortString domain value or string literal"
        )),
    }
}

/// Validates an `<answer>` cell KORE [`Pattern`] against `SCHEMA.md` section 2.3 and `kore-decls.k`.
///
/// Accepts both KORE-encoded (`Lbldone`, `Lblopen`, `Lblnomodel`, `Lblrefused`, `Lblunsupported`,
/// `Lblunwritable`, `Lblundetermined`) and plain constructor names, with optional `inj` wrappers.
#[must_use]
pub fn end_shape_violation_kore(answer: &Pattern) -> Option<String> {
    let root = unwrap_kore_inj(answer);
    let Pattern::Application { symbol, args, .. } = root else {
        return Some("answer must be an Answer constructor application".to_owned());
    };
    let head = normalize_answer_label(symbol.as_str());
    match head.as_str() {
        "done" => {
            let [set_arg] = args.as_ref() else {
                return Some(format!("done expects 1 argument (Set), got {}", args.len()));
            };
            let items = match extract_kore_set_items(set_arg) {
                Ok(items) => items,
                Err(err) => return Some(format!("done: {err}")),
            };
            for (index, item) in items.iter().enumerate() {
                if let Some(msg) = check_final_inferred_sort(index, item) {
                    return Some(msg);
                }
            }
            None
        }
        "open" | "nomodel" => {
            let [set_arg] = args.as_ref() else {
                return Some(format!(
                    "{head} expects 1 argument (Set), got {}",
                    args.len()
                ));
            };
            let items = match extract_kore_set_items(set_arg) {
                Ok(items) => items,
                Err(err) => return Some(format!("{head}: {err}")),
            };
            if items.is_empty() {
                return Some(format!("{head} set must be non-empty"));
            }
            for (index, item) in items.iter().enumerate() {
                if let Err(err) =
                    extract_kore_nonempty_string(item, &format!("{head} item {index}"))
                {
                    return Some(err);
                }
            }
            None
        }
        "refused" | "unsupported" | "undetermined" => {
            let [arg] = args.as_ref() else {
                return Some(format!(
                    "{head} expects 1 argument (String), got {}",
                    args.len()
                ));
            };
            extract_kore_nonempty_string(arg, &head).err()
        }
        "unwritable" => {
            let [sort_arg, entry_arg] = args.as_ref() else {
                return Some(format!(
                    "unwritable expects 2 arguments (String, String), got {}",
                    args.len()
                ));
            };
            if let Err(err) = extract_kore_nonempty_string(sort_arg, "unwritable sort") {
                return Some(err);
            }
            extract_kore_nonempty_string(entry_arg, "unwritable entry").err()
        }
        _ => Some(format!("unknown answer constructor {:?}", symbol.as_str())),
    }
}

/// The flow gate's KORE `<answer>` shape validator ([`end_shape_violation_kore`]), installed by
/// [`crate::load_kore_flow`] and its siblings.
pub const KORE_ANSWER_SHAPE: AnswerShapeCheck =
    AnswerShapeCheck::new("kore-end-shape", kore_answer_shape_violation);

/// Runs [`end_shape_violation_kore`] on a gate `<answer>` term.
///
/// An answer whose set elements do not decode to KORE patterns is itself a violation.
#[must_use]
pub fn kore_answer_shape_violation(answer: &AnswerTerm) -> Option<String> {
    match answer_to_kore(answer) {
        Ok(pattern) => end_shape_violation_kore(&pattern),
        Err(reason) => Some(reason),
    }
}

fn answer_to_kore(answer: &AnswerTerm) -> Result<Pattern, String> {
    let AnswerTerm::Apply { label, args } = answer else {
        return Err("answer must be an Answer constructor application".to_owned());
    };
    let args = args
        .iter()
        .map(answer_arg_to_kore)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(kore_application(&format!("Lbl{label}"), args))
}

fn answer_arg_to_kore(arg: &AnswerTerm) -> Result<Pattern, String> {
    match arg {
        AnswerTerm::Set(items) => {
            let mut set: Option<Pattern> = None;
            for item in items {
                let pattern = match item {
                    AnswerTerm::String(text) => Pattern::StringLiteral(text.clone()),
                    _ => item.to_kore_pattern().ok_or_else(|| {
                        format!("set element `{}` is not a KORE pattern", item.to_expect_cell())
                    })?,
                };
                let element = kore_application("LblSetItem", vec![pattern]);
                set = Some(match set {
                    None => element,
                    Some(rest) => kore_application("Lbl'Unds'Set'Unds'", vec![rest, element]),
                });
            }
            Ok(set.unwrap_or_else(|| kore_application("Lbl'Stop'Set", Vec::new())))
        }
        AnswerTerm::String(text) => Ok(Pattern::StringLiteral(text.clone())),
        AnswerTerm::Apply { .. } | AnswerTerm::Token { .. } => {
            arg.to_kore_pattern().ok_or_else(|| {
                format!("answer argument `{}` is not a KORE pattern", arg.to_expect_cell())
            })
        }
    }
}

fn kore_application(symbol: &str, args: Vec<Pattern>) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(symbol),
        sort_args: Box::default(),
        args: args.into_boxed_slice(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::{
        BoundaryClause, BoundaryFact, BoundaryVerdict, Erratum, Silence, StatedFact,
        kompile_boundary, stated_fact_axioms,
    };
    use kayo_kore::kast_bridge::pattern_to_kast;
    use kayo_kore::parser::{parse_definition, parse_pattern, parse_sort};
    use kayo_kore::tools::free_variables;

    #[test]
    fn end_shape_violation_covers_answer_terms_and_finals_schema() {
        let sort_s = parse_sort("SortS{}").expect("sort");
        let valid_term = parse_pattern(r"a{}()").expect("a");
        let valid_cond = parse_pattern(
            r"\exists{SortS{}}(X:SortInt{}, \and{SortS{}}(f{}(X:SortInt{}), \ceil{SortInt{}, SortS{}}(g{}(X:SortInt{}))))",
        )
        .expect("cond");
        assert_eq!(
            end_shape_violation_finals(&sort_s, &[valid_term.clone(), valid_cond.clone()]),
            None
        );

        let bottom = parse_pattern(r"\bottom{SortS{}}()").expect("bottom");
        assert_eq!(
            end_shape_violation_finals(&sort_s, &[bottom]).map(|v| v.kind),
            Some(EndShapeViolationKind::Bottom)
        );
        let disj = parse_pattern(r"\or{SortS{}}(a{}(), b{}())").expect("or");
        assert_eq!(
            end_shape_violation_finals(&sort_s, &[disj]).map(|v| v.kind),
            Some(EndShapeViolationKind::Disjunction)
        );
        let two_states = parse_pattern(r"\and{SortS{}}(a{}(), b{}())").expect("two states");
        assert_eq!(
            end_shape_violation_finals(&sort_s, &[two_states]).map(|v| v.kind),
            Some(EndShapeViolationKind::SeveralStates {
                first: 0,
                operand: 1
            })
        );
        let unused_binder =
            parse_pattern(r"\exists{SortS{}}(X:SortInt{}, a{}())").expect("unused binder");
        assert_eq!(
            end_shape_violation_finals(&sort_s, &[unused_binder]).map(|v| v.kind),
            Some(EndShapeViolationKind::BinderNotInState {
                variable: "X".to_owned()
            })
        );

        // KAST <answer> checks.
        let done_ok = KastTerm::apply(
            "done",
            vec![KastTerm::apply(
                "SetItem",
                vec![pattern_to_kast(&valid_term).expect("kast")],
            )],
        );
        assert_eq!(end_shape_violation(&done_ok), None);

        let open_ok = KastTerm::apply(
            "open",
            vec![KastTerm::apply(
                "SetItem",
                vec![KastTerm::token("\"example:fn-no-equation\"", "String")],
            )],
        );
        assert_eq!(end_shape_violation(&open_ok), None);

        let open_empty = KastTerm::apply("open", vec![KastTerm::apply(".Set", Vec::new())]);
        assert!(end_shape_violation(&open_empty).is_some());

        let nomodel_ok = KastTerm::apply(
            "nomodel",
            vec![KastTerm::apply(
                "SetItem",
                vec![KastTerm::token("\"example:eq-several-owise\"", "String")],
            )],
        );
        assert_eq!(end_shape_violation(&nomodel_ok), None);

        let refused_ok = KastTerm::apply(
            "refused",
            vec![KastTerm::token("\"example:duplicate-declaration\"", "String")],
        );
        assert_eq!(end_shape_violation(&refused_ok), None);

        let refused_empty =
            KastTerm::apply("refused", vec![KastTerm::token("\"\"", "String")]);
        assert!(end_shape_violation(&refused_empty).is_some());

        let unwritable_ok = KastTerm::apply(
            "unwritable",
            vec![
                KastTerm::token("\"SortS{}\"", "String"),
                KastTerm::token("\"example:unstated-fact-conditional-end\"", "String"),
            ],
        );
        assert_eq!(end_shape_violation(&unwritable_ok), None);

        let undetermined_ok = KastTerm::apply(
            "undetermined",
            vec![KastTerm::token("\"example:unstated-fact-conditional-end (7)\"", "String")],
        );
        assert_eq!(end_shape_violation(&undetermined_ok), None);

        let unknown = KastTerm::apply("bogus", Vec::new());
        assert!(end_shape_violation(&unknown).is_some());

        // KORE <answer> checks.
        let kore_done_ok =
            parse_pattern(r"Lbldone{}(LblSetItem{}(a{}()))").expect("kore done");
        assert_eq!(end_shape_violation_kore(&kore_done_ok), None);
        let kore_done_bad =
            parse_pattern(r"Lbldone{}(LblSetItem{}(\bottom{SortS{}}()))").expect("kore done bad");
        assert!(end_shape_violation_kore(&kore_done_bad).is_some());
        let kore_refused =
            parse_pattern(r#"Lblrefused{}(\dv{SortString{}}("example:requested-module-absent"))"#)
                .expect("kore refused");
        assert_eq!(end_shape_violation_kore(&kore_refused), None);
        let kore_unwritable = parse_pattern(
            r#"Lblunwritable{}(\dv{SortString{}}("SortS{}"), \dv{SortString{}}("example:constructor-unit"))"#,
        )
        .expect("kore unwritable");
        assert_eq!(end_shape_violation_kore(&kore_unwritable), None);
    }

    #[test]
    fn stated_fact_axioms_recognises_f1_f2_f3_errata_and_silence() {
        let source = r"[]
        module M
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}()]
          symbol b{}(SortS{}) : SortS{} [constructor{}()]
          symbol c{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(a{}())]
          symbol p{T}(T) : SortS{} []
          axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, a{}())) []
          axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, p{SortS{}}(X:SortS{}))) []
          axiom{} \not{SortS{}}(\and{SortS{}}(a{}(), b{}(X:SortS{}))) []
          axiom{} \implies{SortS{}}(\and{SortS{}}(b{}(X:SortS{}), b{}(Y:SortS{})), b{}(\and{SortS{}}(X:SortS{}, Y:SortS{}))) []
          axiom{} \not{SortS{}}(\and{SortS{}}(c{}(X0:SortS{}, X1:SortS{}), a{}())) []
          axiom{R} \not{SortS{}}(\and{SortS{}}(c{}(X0:SortS{}, X1:SortS{}), a{}())) []
          axiom{} \rewrites{SortS{}}(a{}(), a{}()) []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        let facts = stated_fact_axioms(&def, None);
        // Rewrite axiom is skipped, so 6 non-rewrite axioms.
        assert_eq!(facts.len(), 6);
        assert_eq!(
            facts[0].fact,
            Some(StatedFact::OneValue {
                symbol: "a".to_owned()
            })
        );
        assert_eq!(
            facts[1].fact,
            Some(StatedFact::OneValueAt {
                symbol: "p".to_owned(),
                sort_arguments: vec![Sort::concrete("SortS")],
            })
        );
        assert_eq!(
            facts[2].fact,
            Some(StatedFact::Apart {
                left: "a".to_owned(),
                right: "b".to_owned(),
            })
        );
        assert_eq!(
            facts[3].fact,
            Some(StatedFact::OneWay {
                symbol: "b".to_owned()
            })
        );
        // Sentence 9 is the constructor-unit overlap erratum (no sort params).
        assert_eq!(facts[4].fact, None);
        assert_eq!(facts[4].erratum, Some(Erratum::ConstructorUnitOverlap));
        assert_eq!(
            facts[4].erratum.map(Erratum::id),
            Some("constructor-unit-overlap")
        );
        assert_eq!(facts[4].silence, None);
        // Sentence 10 is the sort-parametric constructor-unit variant (silence).
        assert_eq!(facts[5].fact, None);
        assert_eq!(facts[5].erratum, None);
        assert_eq!(
            facts[5].silence,
            Some(Silence {
                entry: "constructor-unit".to_owned(),
                point: "sort-parameter-variant".to_owned(),
            })
        );
    }

    #[test]
    fn kompile_boundary_classifies_inside_outside_and_unjudged() {
        let inside_src = r"[]
        module M
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}(), functional{}()]
          symbol b{}() : SortS{} [constructor{}(), functional{}()]
          axiom{} \rewrites{SortS{}}(a{}(), b{}()) []
        endmodule []
        ";
        let inside_def = parse_definition(inside_src).expect("inside parses");
        let inside_report = kompile_boundary(&inside_def, Some("M"));
        assert_eq!(inside_report.verdict, BoundaryVerdict::Inside);
        assert!(inside_report.outside.is_empty());
        assert!(inside_report.unjudged.is_empty());
        assert_eq!(inside_report.scope, vec!["M"]);

        // Missing functional / F1 on constructor -> Outside (UnstatedFact(OneValue)).
        let outside_src = r"[]
        module M
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}()]
        endmodule []
        ";
        let outside_def = parse_definition(outside_src).expect("outside parses");
        let outside_report = kompile_boundary(&outside_def, None);
        assert_eq!(outside_report.verdict, BoundaryVerdict::Outside);
        assert!(outside_report.outside.iter().any(|r| {
            r.clause == BoundaryClause::UnstatedFact(BoundaryFact::OneValue)
                && r.symbols == vec!["a"]
        }));

        // Equated constructor -> Outside (EquatedConstructor).
        let equated_src = r"[]
        module M
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}(), functional{}()]
          symbol b{}() : SortS{} [constructor{}(), functional{}()]
          axiom{R} \equals{SortS{}, R}(a{}(), b{}()) []
        endmodule []
        ";
        let equated_def = parse_definition(equated_src).expect("equated parses");
        let equated_report = kompile_boundary(&equated_def, Some("M"));
        assert_eq!(equated_report.verdict, BoundaryVerdict::Outside);
        assert!(
            equated_report
                .outside
                .iter()
                .any(|r| r.clause == BoundaryClause::EquatedConstructor)
        );

        // Absent main module -> Unjudged (MainModuleAbsent).
        let missing_mod = kompile_boundary(&inside_def, Some("NO_SUCH_MODULE"));
        assert_eq!(missing_mod.verdict, BoundaryVerdict::Unjudged);
        assert_eq!(missing_mod.unjudged.len(), 1);
        assert_eq!(
            missing_mod.unjudged[0].clause,
            BoundaryClause::MainModuleAbsent
        );
    }

    #[test]
    fn real_control_kore_boundary_and_stated_facts() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kore/controls");
        if !root.exists() {
            return;
        }
        let cases = [
            ("c1-t409-alone", BoundaryVerdict::Unjudged, Some("no-junk-unstated")),
            ("c10-t211-owise-premise", BoundaryVerdict::Inside, None),
            (
                "c4951-ovlfix2-unstated-noway-general-outside-apart",
                BoundaryVerdict::Inside,
                None,
            ),
            (
                "c6310-survkill-t493-fn-anywhere-same-head",
                BoundaryVerdict::Unjudged,
                Some("evaluated-fact-unstated"),
            ),
        ];
        for (id, expected_verdict, expected_clause) in cases {
            let dir = root.join(id);
            let kore_path = dir.join(format!("{id}.kore"));
            if !kore_path.exists() {
                continue;
            }
            let source = std::fs::read_to_string(&kore_path).expect("control kore reads");
            let def = parse_definition(&source).expect("control kore parses");
            let report = kompile_boundary(&def, None);
            assert_eq!(
                report.verdict, expected_verdict,
                "verdict mismatch on {id}: {report:?}"
            );
            if let Some(clause_name) = expected_clause {
                assert!(
                    report
                        .unjudged
                        .iter()
                        .chain(&report.outside)
                        .any(|r| r.clause.name() == clause_name),
                    "expected clause {clause_name} on {id}: {report:?}"
                );
            }
            let start_path = dir.join("start.kore");
            if start_path.exists() {
                let start_src = std::fs::read_to_string(&start_path).expect("start.kore reads");
                let start_pat = parse_pattern(&start_src).expect("start.kore parses");
                assert!(
                    free_variables(&start_pat).is_empty(),
                    "expected ground start on {id}"
                );
            }
            let _ = stated_fact_axioms(&def, None);
        }
    }

    const SORT_S: &str = r#"`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList))"#;
    const CONSTANT_A: &str = r#"`kore'App`(#token("Lbla","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))"#;

    fn gate_answer(text: &str) -> AnswerTerm {
        kayo_check::parse_ground_answer(text).expect("ground answer")
    }

    #[test]
    fn kore_answer_shape_accepts_well_shaped_answers() {
        let well_shaped = [
            format!("done(`SetItem`({CONSTANT_A}))"),
            r#"nomodel(`SetItem`(#token("\"kk:t836-written-facts-no-denotation\"","String")))"#
                .to_owned(),
            r#"unsupported(#token("\"SPEC-X\"","String"))"#.to_owned(),
        ];
        for text in &well_shaped {
            assert_eq!(kore_answer_shape_violation(&gate_answer(text)), None, "{text}");
        }
    }

    #[test]
    fn kore_answer_shape_rejects_malformed_finals_a_wildcard_end_admits() {
        let wildcard = kayo_check::Ruling {
            ends: vec![kayo_check::RulingEnd {
                cells: std::collections::BTreeMap::from([(
                    "answer".to_owned(),
                    kayo_check::parse_ruling_pattern("done(_)").expect("done(_)"),
                )]),
                requires: None,
            }],
        };
        let malformed = [
            (format!("done({CONSTANT_A})"), "Set"),
            (format!("done(`SetItem`(`kore'Bottom`({SORT_S})))"), "final 0"),
        ];
        for (text, needle) in &malformed {
            let answer = gate_answer(text);
            assert!(
                kayo_check::answer_matches_ruling(&answer, &wildcard),
                "the P3 wildcard end admits {text}"
            );
            let violation = kore_answer_shape_violation(&answer).expect("shape violation");
            assert!(violation.contains(needle), "{text}: {violation}");
        }
        assert_eq!(KORE_ANSWER_SHAPE.name(), "kore-end-shape");
        assert!(KORE_ANSWER_SHAPE.violation(&gate_answer(&malformed[1].0)).is_some());
    }
}
