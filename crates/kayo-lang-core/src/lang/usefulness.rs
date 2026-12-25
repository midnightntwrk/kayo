#![forbid(unsafe_code)]
//! Maranget usefulness analysis for `match` exhaustiveness and arm redundancy.
//!
//! The same algorithm (and the same function names) is specified in
//! `semantics/kayo-lang/spec/check.kayo` so the Rust and self-hosted checkers agree.

use crate::lang::ast::{BitField, EnumDecl, Expr, FieldPat, Pat, Program};
use crate::lang::span::LangError;
use crate::lang::stage::StageMachine as CoreMachine;
use std::collections::{BTreeMap, BTreeSet};

/// Enum signatures: enum name to variant names in declaration order.
pub type EnumSigs = BTreeMap<String, Vec<String>>;

/// Normalised pattern: a wildcard, a constructor with positional arguments, or a record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MPat {
    /// Matches every value (variables, `_`, rest patterns).
    Wild,
    /// Constructor head with positional sub-patterns.
    Ctor(String, Vec<MPat>),
    /// Record head (struct name, `"{}"` for anonymous) with sorted named sub-patterns.
    Rec(String, Vec<(String, MPat)>),
}

/// Exhaustiveness and redundancy metadata for one `match`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchCoverage {
    /// Every value is matched by some unguarded arm.
    pub exhaustive: bool,
    /// First uncovered value shape when not exhaustive (for example `(Option::Some(_), false)`).
    pub witness: Option<String>,
    /// Indices of arms that can never be selected.
    pub redundant_arms: Vec<usize>,
    /// Indices of arms that may fail even when their shape matches (non-linear or `bits!`).
    pub guarded_arms: Vec<usize>,
    /// `!exhaustive || !guarded_arms.is_empty()`: a lowering needs a runtime fallback arm.
    pub needs_fallback: bool,
    /// The arms split into more than [`MAX_OR_ALTERNATIVES`] `|`-free rows, so the analysis
    /// stopped before expanding them and reports the match as not exhaustive.
    pub or_budget_exceeded: bool,
}

/// Largest number of `|`-free rows one `match` may split into before analysis fails closed.
///
/// Splitting nested or-patterns multiplies alternatives (`(a | b, c | d, ..)` grows as `2^n`),
/// so the count is computed without materialising any row and checked against this bound first.
pub const MAX_OR_ALTERNATIVES: usize = 4096;

/// Largest number of wildcard columns one `match` analysis may visit before it fails closed.
///
/// A wildcard column with a complete signature branches over every constructor,
/// so a matrix of `d` such columns visits up to `|C|^d` of them.
pub const MAX_USEFULNESS_STEPS: usize = 10_000;

#[derive(Debug, Clone)]
struct Row {
    pats: Vec<MPat>,
    guarded: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Head {
    Ctor(String),
    Rec(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Family {
    Bool,
    Option,
    Result,
    List,
    Single,
    Lit,
    Enum(String),
    Unknown,
}

const ANON_REC: &str = "{}";
const TUPLE: &str = "(,)";
const NIL: &str = "[]";
const CONS: &str = "::";

/// Analyse the arms of a `match` expression.
#[must_use]
pub fn analyze_match(arms: &[(Pat, Expr)], enums: &EnumSigs) -> MatchCoverage {
    let pats: Vec<&Pat> = arms.iter().map(|(p, _)| p).collect();
    analyze_pats(&pats, enums)
}

/// Analyse a list of arm patterns (shared by `match` expressions and `compose` `match` statements).
#[must_use]
pub fn analyze_pats(pats: &[&Pat], enums: &EnumSigs) -> MatchCoverage {
    analyze_typed_pats(pats, enums, None)
}

pub(crate) fn analyze_typed_pats(
    pats: &[&Pat],
    enums: &EnumSigs,
    subject: Option<&super::typed_ir::Ty>,
) -> MatchCoverage {
    use super::typed_ir::Ty;
    let domain = match subject {
        Some(Ty::Bool) => Some(Family::Bool),
        Some(Ty::List(_) | Ty::Trace(..)) => Some(Family::List),
        Some(Ty::Option(_)) => Some(Family::Option),
        Some(Ty::Result(..)) => Some(Family::Result),
        Some(Ty::Enum(n, _)) => Some(Family::Enum(n.clone())),
        _ => None,
    };
    let alternatives = pats.iter().fold(0_usize, |total, p| {
        total.saturating_add(or_alternatives(p, MAX_OR_ALTERNATIVES))
    });
    if alternatives > MAX_OR_ALTERNATIVES {
        return MatchCoverage {
            exhaustive: false,
            witness: Some(format!(
                "_ (or-patterns split into more than {MAX_OR_ALTERNATIVES} alternatives)"
            )),
            redundant_arms: Vec::new(),
            guarded_arms: (0..pats.len()).collect(),
            needs_fallback: true,
            or_budget_exceeded: true,
        };
    }
    let mut rows: Vec<Row> = Vec::new();
    let mut unguarded: Vec<Row> = Vec::new();
    let mut redundant_arms = Vec::new();
    let mut guarded_arms = Vec::new();
    let mut steps = 0;
    for (i, p) in pats.iter().enumerate() {
        let alts = expand_or(p);
        let mut arm_useful = false;
        let mut arm_guarded = false;
        for alt in &alts {
            let row = Row {
                pats: vec![normalize_pat(alt)],
                guarded: row_is_guarded(alt),
            };
            if match_useful(&unguarded, &row.pats, enums, &mut steps).is_some() {
                arm_useful = true;
            }
            arm_guarded |= row.guarded;
            if !row.guarded {
                unguarded.push(row.clone());
            }
            rows.push(row);
        }
        if !arm_useful {
            redundant_arms.push(i);
        }
        if arm_guarded {
            guarded_arms.push(i);
        }
    }
    let missing = match_in_domain(&rows, &[MPat::Wild], enums, domain.as_ref(), &mut steps);
    let exhaustive = missing.is_none();
    let witness = if steps > MAX_USEFULNESS_STEPS {
        Some(format!(
            "_ (coverage analysis exceeded {MAX_USEFULNESS_STEPS} steps)"
        ))
    } else {
        missing.and_then(|w| w.first().map(format_mpat))
    };
    let needs_fallback = !exhaustive || !guarded_arms.is_empty();
    MatchCoverage {
        exhaustive,
        witness,
        redundant_arms,
        guarded_arms,
        needs_fallback,
        or_budget_exceeded: false,
    }
}

fn capped_product(counts: impl Iterator<Item = usize>, limit: usize) -> usize {
    counts.fold(1, |acc, n| acc.saturating_mul(n).min(limit))
}

/// Number of `|`-free patterns [`expand_or`] produces for `p`, saturating at `cap + 1`.
///
/// Allocation-free, so an exponential split is detected before any alternative is built.
fn or_alternatives(p: &Pat, cap: usize) -> usize {
    let limit = cap.saturating_add(1);
    match p {
        Pat::Or(a, b, _) => or_alternatives(a, cap)
            .saturating_add(or_alternatives(b, cap))
            .min(limit),
        Pat::At(_, inner, _)
        | Pat::Some(inner, _)
        | Pat::Ok(inner, _)
        | Pat::Err(inner, _)
        | Pat::Neg(inner, _)
        | Pat::ListSingle(inner, _) => or_alternatives(inner, cap),
        Pat::Tuple(a, b, _, _)
        | Pat::ListCons {
            head: a, tail: b, ..
        } => capped_product([a, b].into_iter().map(|q| or_alternatives(q, cap)), limit),
        Pat::TupleList(ps, _) | Pat::Ctor { args: ps, .. } => {
            capped_product(ps.iter().map(|q| or_alternatives(q, cap)), limit)
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => capped_product(
            fields.iter().map(|fp| match fp {
                FieldPat::Named(_, q) => or_alternatives(q, cap),
                FieldPat::Shorthand(_) | FieldPat::Rest => 1,
            }),
            limit,
        ),
        Pat::Wild(_)
        | Pat::Int(_, _)
        | Pat::BigInt(_, _)
        | Pat::Float(_, _)
        | Pat::Bool(_, _)
        | Pat::Str(_, _)
        | Pat::Var(_, _)
        | Pat::None(_)
        | Pat::Bits(_, _)
        | Pat::ListEmpty(_) => 1,
    }
}

/// [`or_alternatives`] for the core patterns split by [`super::core_ir::expand_or`].
fn core_or_alternatives(p: &super::core_ir::Pat, cap: usize) -> usize {
    use super::core_ir::{FieldPat as F, Pat as P};
    let limit = cap.saturating_add(1);
    match p {
        P::Or(a, b) => core_or_alternatives(a, cap)
            .saturating_add(core_or_alternatives(b, cap))
            .min(limit),
        P::At(_, inner) | P::Some(inner) | P::Ok(inner) | P::Err(inner) | P::ListSingle(inner) => {
            core_or_alternatives(inner, cap)
        }
        P::Tuple(a, b) | P::ListCons { head: a, tail: b } => capped_product(
            [a, b].into_iter().map(|q| core_or_alternatives(q, cap)),
            limit,
        ),
        P::Ctor { args, .. } => {
            capped_product(args.iter().map(|q| core_or_alternatives(q, cap)), limit)
        }
        P::CtorStruct { fields, .. } | P::Struct { fields, .. } => capped_product(
            fields.iter().map(|fp| match fp {
                F::Named(_, q) => core_or_alternatives(q, cap),
                F::Shorthand(_) | F::Rest => 1,
            }),
            limit,
        ),
        P::Wild
        | P::Int(_)
        | P::BigZ(_)
        | P::U256(_)
        | P::Float(..)
        | P::Bool(_)
        | P::Str(_)
        | P::Bind(_)
        | P::EqVar(_)
        | P::None
        | P::Bits(_)
        | P::ListEmpty => 1,
    }
}

/// Split every `|` alternative (at any depth) into separate `|`-free patterns.
#[must_use]
pub fn expand_or(p: &Pat) -> Vec<Pat> {
    match p {
        Pat::Neg(..) | Pat::TupleList(..) => expand_or(&super::desugar::desugar_pat(p)),
        Pat::Or(a, b, _) => {
            let mut out = expand_or(a);
            out.extend(expand_or(b));
            out
        }
        Pat::At(x, inner, sp) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::At(x.clone(), Box::new(q), *sp))
            .collect(),
        Pat::Some(inner, sp) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::Some(Box::new(q), *sp))
            .collect(),
        Pat::Ok(inner, sp) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::Ok(Box::new(q), *sp))
            .collect(),
        Pat::Err(inner, sp) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::Err(Box::new(q), *sp))
            .collect(),
        Pat::ListSingle(inner, sp) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::ListSingle(Box::new(q), *sp))
            .collect(),
        Pat::Tuple(a, b, flat, sp) => {
            let bs = expand_or(b);
            expand_or(a)
                .into_iter()
                .flat_map(|a2| {
                    bs.iter().map(move |b2| {
                        Pat::Tuple(Box::new(a2.clone()), Box::new(b2.clone()), *flat, *sp)
                    })
                })
                .collect()
        }
        Pat::ListCons { head, tail, span } => {
            let ts = expand_or(tail);
            expand_or(head)
                .into_iter()
                .flat_map(|h2| {
                    ts.iter().map(move |t2| Pat::ListCons {
                        head: Box::new(h2.clone()),
                        tail: Box::new(t2.clone()),
                        span: *span,
                    })
                })
                .collect()
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            span,
        } => product(&args.iter().map(expand_or).collect::<Vec<_>>())
            .into_iter()
            .map(|args| Pat::Ctor {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                args,
                span: *span,
            })
            .collect(),
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => expand_field_pats(fields)
            .into_iter()
            .map(|fields| Pat::CtorStruct {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                fields,
                span: *span,
            })
            .collect(),
        Pat::Struct { name, fields, span } => expand_field_pats(fields)
            .into_iter()
            .map(|fields| Pat::Struct {
                name: name.clone(),
                fields,
                span: *span,
            })
            .collect(),
        Pat::Wild(_)
        | Pat::Int(_, _)
        | Pat::BigInt(_, _)
        | Pat::Float(_, _)
        | Pat::Bool(_, _)
        | Pat::Str(_, _)
        | Pat::Var(_, _)
        | Pat::None(_)
        | Pat::Bits(_, _)
        | Pat::ListEmpty(_) => vec![p.clone()],
    }
}

fn expand_field_pats(fields: &[FieldPat]) -> Vec<Vec<FieldPat>> {
    let parts: Vec<Vec<FieldPat>> = fields
        .iter()
        .map(|fp| match fp {
            FieldPat::Named(f, p) => expand_or(p)
                .into_iter()
                .map(|q| FieldPat::Named(f.clone(), q))
                .collect(),
            FieldPat::Shorthand(_) | FieldPat::Rest => vec![fp.clone()],
        })
        .collect();
    product(&parts)
}

fn product<T: Clone>(parts: &[Vec<T>]) -> Vec<Vec<T>> {
    let mut acc: Vec<Vec<T>> = vec![Vec::new()];
    for part in parts {
        let mut next = Vec::with_capacity(acc.len() * part.len());
        for prefix in &acc {
            for item in part {
                let mut v = prefix.clone();
                v.push(item.clone());
                next.push(v);
            }
        }
        acc = next;
    }
    acc
}

/// A `|`-free row may fail even when its shape matches: it repeats a binder (non-linear
/// equality), contains `bits!`, or still contains `|`.
#[must_use]
pub fn row_is_guarded(p: &Pat) -> bool {
    let mut binders = Vec::new();
    let mut opaque = false;
    if collect_binders(p, &mut binders, &mut opaque, &|_| Ok(())).is_err() {
        return true;
    }
    let distinct: BTreeSet<&String> = binders.iter().collect();
    opaque || distinct.len() != binders.len()
}

pub(crate) fn collect_binders(
    p: &Pat,
    out: &mut Vec<String>,
    opaque: &mut bool,
    visible: &dyn Fn(&Pat) -> Result<(), LangError>,
) -> Result<(), LangError> {
    match p {
        Pat::Var(x, _) => out.push(x.clone()),
        Pat::At(x, inner, _) => {
            out.push(x.clone());
            collect_binders(inner, out, opaque, visible)?;
        }
        Pat::Or(a, b, _) => {
            *opaque = true;
            collect_binders(a, out, opaque, visible)?;
            // Resolve uses from either arm so the pattern checker can
            // diagnose mismatched bindings and resource aliases at their source.
            collect_binders(b, out, opaque, visible)?;
        }
        Pat::Bits(bfs, _) => {
            *opaque = true;
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.push(name.clone());
                }
            }
        }
        Pat::Neg(inner, _)
        | Pat::Some(inner, _)
        | Pat::Ok(inner, _)
        | Pat::Err(inner, _)
        | Pat::ListSingle(inner, _) => {
            collect_binders(inner, out, opaque, visible)?;
        }
        Pat::TupleList(es, _) => {
            for e in es {
                collect_binders(e, out, opaque, visible)?;
            }
        }
        Pat::Tuple(a, b, _, _)
        | Pat::ListCons {
            head: a, tail: b, ..
        } => {
            collect_binders(a, out, opaque, visible)?;
            collect_binders(b, out, opaque, visible)?;
        }
        Pat::Ctor { args, .. } => {
            visible(p)?;
            for a in args {
                collect_binders(a, out, opaque, visible)?;
            }
        }
        Pat::CtorStruct { fields, span, .. } | Pat::Struct { fields, span, .. } => {
            visible(p)?;
            let mut seen = BTreeSet::new();
            for fp in fields {
                let (field, sub) = match fp {
                    FieldPat::Named(f, q) => (f, Some(q)),
                    FieldPat::Shorthand(f) => (f, None),
                    FieldPat::Rest => continue,
                };
                if !seen.insert(field) {
                    return Err(LangError::refusal(
                        "duplicate-pattern-field",
                        *span,
                        format!("repeated pattern field {field}"),
                    ));
                }
                if let Some(q) = sub {
                    collect_binders(q, out, opaque, visible)?;
                } else {
                    out.push(field.clone());
                }
            }
        }
        Pat::Wild(_)
        | Pat::Int(_, _)
        | Pat::BigInt(_, _)
        | Pat::Float(_, _)
        | Pat::Bool(_, _)
        | Pat::Str(_, _)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
    Ok(())
}

/// Normalise a `|`-free surface pattern into [`MPat`].
#[must_use]
pub fn normalize_pat(p: &Pat) -> MPat {
    match p {
        Pat::Neg(..) | Pat::TupleList(..) => normalize_pat(&super::desugar::desugar_pat(p)),
        Pat::Wild(_) | Pat::Var(_, _) | Pat::Bits(_, _) | Pat::Or(_, _, _) => MPat::Wild,
        Pat::At(_, inner, _) => normalize_pat(inner),
        Pat::Bool(b, _) => ctor0(if *b { "true" } else { "false" }),
        Pat::Int(n, _) => ctor0(&format!("#lit:i:{n}")),
        Pat::BigInt(u, _) => ctor0(&format!("#lit:i:{u}")),
        Pat::Float(f, _) => ctor0(&format!("#lit:f:{f}")),
        Pat::Str(s, _) => ctor0(&format!("#lit:s:{s}")),
        Pat::Some(inner, _) => MPat::Ctor("Option::Some".to_owned(), vec![normalize_pat(inner)]),
        Pat::None(_) => ctor0("Option::None"),
        Pat::Ok(inner, _) => MPat::Ctor("Result::Ok".to_owned(), vec![normalize_pat(inner)]),
        Pat::Err(inner, _) => MPat::Ctor("Result::Err".to_owned(), vec![normalize_pat(inner)]),
        Pat::Tuple(a, b, _, _) => {
            MPat::Ctor(TUPLE.to_owned(), vec![normalize_pat(a), normalize_pat(b)])
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => MPat::Ctor(
            format!("{enum_name}::{variant}"),
            args.iter().map(normalize_pat).collect(),
        ),
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => {
            let key = format!("{enum_name}::{variant}");
            MPat::Ctor(key.clone(), vec![MPat::Rec(key, normalize_fields(fields))])
        }
        Pat::Struct { name, fields, .. } => MPat::Rec(
            name.clone().unwrap_or_else(|| ANON_REC.to_owned()),
            normalize_fields(fields),
        ),
        Pat::ListEmpty(_) => ctor0(NIL),
        Pat::ListSingle(inner, _) => {
            MPat::Ctor(CONS.to_owned(), vec![normalize_pat(inner), ctor0(NIL)])
        }
        Pat::ListCons { head, tail, .. } => MPat::Ctor(
            CONS.to_owned(),
            vec![normalize_pat(head), normalize_pat(tail)],
        ),
    }
}

fn ctor0(name: &str) -> MPat {
    MPat::Ctor(name.to_owned(), Vec::new())
}

fn normalize_fields(fields: &[FieldPat]) -> Vec<(String, MPat)> {
    let mut out: BTreeMap<String, MPat> = BTreeMap::new();
    for fp in fields {
        match fp {
            FieldPat::Named(f, p) => {
                out.entry(f.clone()).or_insert_with(|| normalize_pat(p));
            }
            FieldPat::Shorthand(f) => {
                out.entry(f.clone()).or_insert(MPat::Wild);
            }
            FieldPat::Rest => {}
        }
    }
    out.into_iter().collect()
}

// A consumer can receive a mutated CoreProgram. Recompute coverage from the
// actual arms using the same pattern matrix as the surface checker.
#[doc(hidden)]
#[must_use]
pub fn core_needs_fallback(
    arms: &[(super::core_ir::Pat, super::core_ir::Expr)],
    enums: &EnumSigs,
) -> bool {
    let alternatives = arms.iter().fold(0_usize, |total, (pat, _)| {
        total.saturating_add(core_or_alternatives(pat, MAX_OR_ALTERNATIVES))
    });
    if alternatives > MAX_OR_ALTERNATIVES {
        return true;
    }
    let mut rows = Vec::new();
    for (pat, _) in arms {
        for alt in super::core_ir::expand_or(pat) {
            let Some(pat) = core_pattern(&alt) else {
                return true;
            };
            rows.push(Row {
                pats: vec![pat],
                guarded: false,
            });
        }
    }
    match_in_domain(&rows, &[MPat::Wild], enums, None, &mut 0).is_some()
}

// A row containing an equality or bit guard cannot by itself cover a constructor.
fn core_pattern(p: &super::core_ir::Pat) -> Option<MPat> {
    use super::core_ir::{FieldPat as F, Pat as P};
    fn fields(fs: &[F]) -> Option<Vec<(String, MPat)>> {
        let mut out = BTreeMap::new();
        for f in fs {
            match f {
                F::Named(n, p) => {
                    out.insert(n.clone(), core_pattern(p)?);
                }
                F::Shorthand(v) => {
                    out.insert(v.name_hint.clone(), MPat::Wild);
                }
                F::Rest => {}
            }
        }
        Some(out.into_iter().collect())
    }
    Some(match p {
        P::Wild | P::Bind(_) => MPat::Wild,
        P::EqVar(_) | P::Bits(_) | P::Or(..) => return None,
        P::At(_, p) => core_pattern(p)?,
        P::Bool(b) => ctor0(if *b { "true" } else { "false" }),
        P::Int(n) => ctor0(&format!("#lit:i:{n}")),
        P::BigZ(n) => ctor0(&format!("#lit:i:{n}")),
        P::U256(n) => ctor0(&format!("#lit:i:{}", n.to_dec_string())),
        P::Float(w, bits) => ctor0(&format!("#lit:f:{w:?}:{bits}")),
        P::Str(n) => ctor0(&format!("#lit:s:{n}")),
        P::Some(p) => MPat::Ctor("Option::Some".into(), vec![core_pattern(p)?]),
        P::None => ctor0("Option::None"),
        P::Ok(p) => MPat::Ctor("Result::Ok".into(), vec![core_pattern(p)?]),
        P::Err(p) => MPat::Ctor("Result::Err".into(), vec![core_pattern(p)?]),
        P::Tuple(a, b) => MPat::Ctor(TUPLE.into(), vec![core_pattern(a)?, core_pattern(b)?]),
        P::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => MPat::Ctor(
            format!("{enum_name}::{variant}"),
            args.iter().map(core_pattern).collect::<Option<_>>()?,
        ),
        P::CtorStruct {
            enum_name,
            variant,
            fields: fs,
            ..
        } => {
            let key = format!("{enum_name}::{variant}");
            MPat::Ctor(key.clone(), vec![MPat::Rec(key, fields(fs)?)])
        }
        P::Struct { name, fields: fs } => {
            MPat::Rec(name.clone().unwrap_or_else(|| ANON_REC.into()), fields(fs)?)
        }
        P::ListEmpty => ctor0(NIL),
        P::ListSingle(p) => MPat::Ctor(CONS.into(), vec![core_pattern(p)?, ctor0(NIL)]),
        P::ListCons { head, tail } => {
            MPat::Ctor(CONS.into(), vec![core_pattern(head)?, core_pattern(tail)?])
        }
    })
}

fn family(name: &str, enums: &EnumSigs) -> Family {
    match name {
        "true" | "false" => Family::Bool,
        "Option::Some" | "Option::None" => Family::Option,
        "Result::Ok" | "Result::Err" => Family::Result,
        NIL | CONS => Family::List,
        "()" | TUPLE => Family::Single,
        _ if name.starts_with("#lit:") => Family::Lit,
        _ => match name.split_once("::") {
            Some((en, _)) if enums.contains_key(en) => Family::Enum(en.to_owned()),
            _ => Family::Unknown,
        },
    }
}

fn family_ctors(fam: &Family, enums: &EnumSigs) -> Vec<String> {
    match fam {
        Family::Bool => vec!["true".to_owned(), "false".to_owned()],
        Family::Option => vec!["Option::Some".to_owned(), "Option::None".to_owned()],
        Family::Result => vec!["Result::Ok".to_owned(), "Result::Err".to_owned()],
        Family::List => vec![NIL.to_owned(), CONS.to_owned()],
        Family::Enum(en) => enums
            .get(en)
            .map(|vs| vs.iter().map(|v| format!("{en}::{v}")).collect())
            .unwrap_or_default(),
        Family::Single | Family::Lit | Family::Unknown => Vec::new(),
    }
}

fn heads(rows: &[Row]) -> Vec<Head> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for r in rows {
        let h = match r.pats.first() {
            Some(MPat::Ctor(c, _)) => Head::Ctor(c.clone()),
            Some(MPat::Rec(k, _)) => Head::Rec(k.clone()),
            Some(MPat::Wild) | None => continue,
        };
        if seen.insert(h.clone()) {
            out.push(h);
        }
    }
    if out.len() == 2 && out.iter().all(|h| matches!(h, Head::Rec(_))) {
        out.retain(|h| !matches!(h, Head::Rec(k) if k == ANON_REC));
    }
    out
}

/// A set of column heads is complete when every constructor of its type occurs among them.
fn sig_complete(hs: &[Head], enums: &EnumSigs, domain: Option<&Family>) -> bool {
    let Some(first) = hs.first() else {
        return false;
    };
    if matches!(first, Head::Rec(_)) {
        return hs.iter().all(|h| matches!(h, Head::Rec(_)));
    }
    let names: BTreeSet<&str> = hs
        .iter()
        .filter_map(|h| match h {
            Head::Ctor(c) => Some(c.as_str()),
            Head::Rec(_) => None,
        })
        .collect();
    if names.len() != hs.len() {
        return false;
    }
    let fams: Vec<Family> = names.iter().map(|c| family(c, enums)).collect();
    let fam = domain.unwrap_or(&fams[0]).clone();
    if fams.iter().any(|f| *f != fam) {
        return false;
    }
    match fam {
        Family::Single => true,
        Family::Lit | Family::Unknown => false,
        Family::Bool | Family::Option | Family::Result | Family::List | Family::Enum(_) => {
            family_ctors(&fam, enums)
                .iter()
                .all(|c| names.contains(c.as_str()))
        }
    }
}

fn ctor_arity(c: &str, rows: &[Row]) -> usize {
    rows.iter()
        .filter_map(|r| match r.pats.first() {
            Some(MPat::Ctor(c2, args)) if c2 == c => Some(args.len()),
            _ => None,
        })
        .max()
        .unwrap_or(0)
}

fn rec_compatible(row_key: &str, key: &str) -> bool {
    row_key == key || (row_key == ANON_REC && key != ANON_REC)
}

fn rec_fields(k: &str, rows: &[Row]) -> Vec<String> {
    let mut out = BTreeSet::new();
    for r in rows {
        if let Some(MPat::Rec(k2, fs)) = r.pats.first()
            && rec_compatible(k2, k)
        {
            out.extend(fs.iter().map(|(f, _)| f.clone()));
        }
    }
    out.into_iter().collect()
}

fn pad(args: &[MPat], arity: usize) -> Vec<MPat> {
    let mut v: Vec<MPat> = args.iter().take(arity).cloned().collect();
    v.resize(arity, MPat::Wild);
    v
}

fn fields_in(fs: &[(String, MPat)], names: &[String]) -> Vec<MPat> {
    names
        .iter()
        .map(|n| {
            fs.iter()
                .find(|(f, _)| f == n)
                .map_or(MPat::Wild, |(_, p)| p.clone())
        })
        .collect()
}

/// `S(c, P)`: keep rows headed by `c` (or a wildcard) and expose their arguments.
fn specialize_rows(rows: &[Row], head: &Head, arity: usize, fields: &[String]) -> Vec<Row> {
    rows.iter()
        .filter_map(|r| {
            let (first, rest) = r.pats.split_first()?;
            let mut pats = match (first, head) {
                (MPat::Wild, _) => vec![MPat::Wild; arity],
                (MPat::Ctor(c2, args), Head::Ctor(c)) if c2 == c => pad(args, arity),
                (MPat::Rec(k2, fs), Head::Rec(k)) if rec_compatible(k2, k) => fields_in(fs, fields),
                _ => return None,
            };
            pats.extend(rest.iter().cloned());
            Some(Row {
                pats,
                guarded: r.guarded,
            })
        })
        .collect()
}

/// `D(P)`: keep wildcard-headed rows and drop their first column.
fn default_rows(rows: &[Row]) -> Vec<Row> {
    rows.iter()
        .filter_map(|r| match r.pats.split_first() {
            Some((MPat::Wild, rest)) => Some(Row {
                pats: rest.to_vec(),
                guarded: r.guarded,
            }),
            _ => None,
        })
        .collect()
}

fn head_order(hs: &[Head], enums: &EnumSigs) -> Vec<Head> {
    let mut out = Vec::new();
    if let Some(Head::Ctor(c)) = hs.first() {
        for c2 in family_ctors(&family(c, enums), enums) {
            let h = Head::Ctor(c2);
            if hs.contains(&h) {
                out.push(h);
            }
        }
    }
    for h in hs {
        if !out.contains(h) {
            out.push(h.clone());
        }
    }
    out
}

fn missing_head(hs: &[Head], enums: &EnumSigs) -> MPat {
    let Some(Head::Ctor(c)) = hs.first() else {
        return MPat::Wild;
    };
    let fam = family(c, enums);
    for c2 in family_ctors(&fam, enums) {
        if !hs.contains(&Head::Ctor(c2.clone())) {
            let arity = match c2.as_str() {
                "Option::Some" | "Result::Ok" | "Result::Err" => 1,
                CONS => 2,
                _ => 0,
            };
            return MPat::Ctor(c2, vec![MPat::Wild; arity]);
        }
    }
    MPat::Wild
}

/// Maranget's usefulness: `Some(witness)` when some value matches `q` but no unguarded row of `rows`.
#[must_use]
fn match_useful(
    rows: &[Row],
    q: &[MPat],
    enums: &EnumSigs,
    steps: &mut usize,
) -> Option<Vec<MPat>> {
    match_in_domain(rows, q, enums, None, steps)
}

fn match_in_domain(
    rows: &[Row],
    q: &[MPat],
    enums: &EnumSigs,
    domain: Option<&Family>,
    steps: &mut usize,
) -> Option<Vec<MPat>> {
    if *steps > MAX_USEFULNESS_STEPS {
        return Some(q.to_vec());
    }
    let Some((q0, qs)) = q.split_first() else {
        return if rows.iter().any(|r| !r.guarded) {
            None
        } else {
            Some(Vec::new())
        };
    };
    match q0 {
        MPat::Ctor(c, args) => {
            let arity = ctor_arity(c, rows).max(args.len());
            let head = Head::Ctor(c.clone());
            let srows = specialize_rows(rows, &head, arity, &[]);
            let mut sq = pad(args, arity);
            sq.extend(qs.iter().cloned());
            match_useful(&srows, &sq, enums, steps).map(|w| rebuild(&head, arity, &[], w))
        }
        MPat::Rec(k, fs) => {
            let mut names = rec_fields(k, rows);
            for (f, _) in fs {
                if !names.contains(f) {
                    names.push(f.clone());
                }
            }
            names.sort();
            let head = Head::Rec(k.clone());
            let srows = specialize_rows(rows, &head, names.len(), &names);
            let mut sq = fields_in(fs, &names);
            sq.extend(qs.iter().cloned());
            match_useful(&srows, &sq, enums, steps).map(|w| rebuild(&head, names.len(), &names, w))
        }
        MPat::Wild => {
            *steps += 1;
            let hs = heads(rows);
            if sig_complete(&hs, enums, domain) {
                for head in head_order(&hs, enums) {
                    let (arity, names) = match &head {
                        Head::Ctor(c) => (ctor_arity(c, rows), Vec::new()),
                        Head::Rec(k) => {
                            let names = rec_fields(k, rows);
                            (names.len(), names)
                        }
                    };
                    let srows = specialize_rows(rows, &head, arity, &names);
                    let mut sq = vec![MPat::Wild; arity];
                    sq.extend(qs.iter().cloned());
                    if let Some(w) = match_useful(&srows, &sq, enums, steps) {
                        return Some(rebuild(&head, arity, &names, w));
                    }
                }
                None
            } else {
                let w = match_useful(&default_rows(rows), qs, enums, steps)?;
                let mut out = vec![missing_head(&hs, enums)];
                out.extend(w);
                Some(out)
            }
        }
    }
}

fn rebuild(head: &Head, arity: usize, names: &[String], mut w: Vec<MPat>) -> Vec<MPat> {
    let rest = w.split_off(arity.min(w.len()));
    let first = match head {
        Head::Ctor(c) => MPat::Ctor(c.clone(), w),
        Head::Rec(k) => MPat::Rec(k.clone(), names.iter().cloned().zip(w).collect()),
    };
    let mut out = vec![first];
    out.extend(rest);
    out
}

/// Render a witness pattern in surface syntax.
#[must_use]
pub fn format_mpat(p: &MPat) -> String {
    match p {
        MPat::Wild => "_".to_owned(),
        MPat::Ctor(c, args) if c == TUPLE => {
            let mut elems = Vec::new();
            let mut cur = p;
            while let MPat::Ctor(c2, a2) = cur
                && c2 == TUPLE
                && a2.len() == 2
            {
                elems.push(format_mpat(&a2[0]));
                cur = &a2[1];
            }
            if elems.is_empty() {
                return format!(
                    "({})",
                    args.iter().map(format_mpat).collect::<Vec<_>>().join(", ")
                );
            }
            elems.push(format_mpat(cur));
            format!("({})", elems.join(", "))
        }
        MPat::Ctor(c, _) if c == NIL => "[]".to_owned(),
        MPat::Ctor(c, _) if c == CONS => {
            let mut elems = Vec::new();
            let mut cur = p;
            while let MPat::Ctor(c2, a2) = cur
                && c2 == CONS
            {
                elems.push(a2.first().map_or_else(|| "_".to_owned(), format_mpat));
                cur = a2.get(1).unwrap_or(&MPat::Wild);
            }
            match cur {
                MPat::Ctor(c3, _) if c3 == NIL => format!("[{}]", elems.join(", ")),
                _ => format!("[{}, ..]", elems.join(", ")),
            }
        }
        MPat::Ctor(c, args) => {
            if let Some(n) = c.strip_prefix("#lit:i:") {
                return n.to_owned();
            }
            if let Some(s) = c.strip_prefix("#lit:s:") {
                return format!("{s:?}");
            }
            match args.as_slice() {
                [] => c.clone(),
                [MPat::Rec(k, fs)] if k == c => format_rec(c, fs),
                _ => format!(
                    "{c}({})",
                    args.iter().map(format_mpat).collect::<Vec<_>>().join(", ")
                ),
            }
        }
        MPat::Rec(k, fs) => format_rec(if k == ANON_REC { "" } else { k }, fs),
    }
}

fn format_rec(name: &str, fs: &[(String, MPat)]) -> String {
    let shown: Vec<String> = fs
        .iter()
        .filter(|(_, p)| *p != MPat::Wild)
        .map(|(f, p)| format!("{f}: {}", format_mpat(p)))
        .collect();
    let sep = if name.is_empty() { "" } else { " " };
    if shown.is_empty() {
        format!("{name}{sep}{{ .. }}")
    } else {
        format!("{name}{sep}{{ {}, .. }}", shown.join(", "))
    }
}

/// Build constructor signatures (variants in declaration order) from the final, post-`compose`
/// enum list, plus the `states { .. }` of every stateful machine (matched as `M::State`).
#[must_use]
pub(crate) fn stage_sigs(enums: &[EnumDecl], machines: &[CoreMachine]) -> EnumSigs {
    let mut sigs: EnumSigs = enums
        .iter()
        .map(|e| {
            (
                e.name.clone(),
                e.variants.iter().map(|v| v.name.clone()).collect(),
            )
        })
        .collect();
    for m in machines.iter().filter(|m| !m.states.is_empty()) {
        sigs.entry(m.name.clone())
            .or_insert_with(|| m.states.iter().map(|v| v.name.clone()).collect());
    }
    sigs
}

/// Constructor families available in a sealed program.
#[must_use]
pub fn enum_sigs(
    enums: &[super::core_ir::EnumDecl],
    machines: &[super::core_ir::CoreMachine],
) -> EnumSigs {
    let mut sigs: EnumSigs = enums
        .iter()
        .map(|e| {
            (
                e.name.clone(),
                e.variants.iter().map(|v| v.name.clone()).collect(),
            )
        })
        .collect();
    for m in machines.iter().filter(|m| !m.states.is_empty()) {
        sigs.entry(m.name.clone())
            .or_insert_with(|| m.states.iter().map(|v| v.name.clone()).collect());
    }
    sigs
}

/// Refuse `non-exhaustive-match` for the first non-exhaustive `match` anywhere in the program:
/// constants, `fn` bodies, `requires` and `decreases`, machine rules, `compose` steps, laws,
/// queries and tests.
///
/// # Errors
///
/// Returns a refusal for private references, invalid patterns or incomplete coverage.
pub fn check_program_matches(program: &Program, enums: &EnumSigs) -> Result<(), LangError> {
    let mut desugared = super::desugar::desugar_program(program)?;
    super::const_index::resolve_const_indices(&mut desugared)?;
    super::typecheck::check(&desugared)?.check_coverage(enums)
}

#[cfg(test)]
mod tests {
    use super::{EnumSigs, MatchCoverage, analyze_match};
    use crate::lang::ast::{Expr, TopItem};
    use crate::lang::parser::parse_program;

    fn coverage(src: &str) -> MatchCoverage {
        let prog = parse_program(src).expect("parse");
        let mut sigs = EnumSigs::new();
        let mut found = None;
        for item in &prog.items {
            match item {
                crate::lang::ast::TopItem::Enum(e) => {
                    sigs.insert(
                        e.name.clone(),
                        e.variants.iter().map(|v| v.name.clone()).collect(),
                    );
                }
                crate::lang::ast::TopItem::Fn(f) => {
                    if let Expr::Match { arms, .. } = &f.body {
                        found = Some(arms.clone());
                    }
                }
                TopItem::Struct(_)
                | TopItem::Effect(_)
                | TopItem::Import { .. }
                | TopItem::Const { .. }
                | TopItem::Machine(_)
                | TopItem::Law(_)
                | TopItem::Mapping(_)
                | TopItem::Grammar(_)
                | TopItem::Query(_)
                | TopItem::TapesGroup { .. }
                | TopItem::TokensGroup { .. }
                | TopItem::Abi(_)
                | TopItem::LawGroup(_)
                | TopItem::UseLawGroup(_)
                | TopItem::Relation(_)
                | TopItem::Refinement(_) => {}
            }
        }
        analyze_match(&found.expect("fn with match body"), &sigs)
    }

    #[test]
    fn witnesses_for_the_five_corpus_shapes() {
        let cases = [
            (
                "enum Color { Red, Green, Blue } fn f(c: Color) -> U8 { match c { Color::Red => 1, Color::Green => 2 } }",
                Some("Color::Blue"),
            ),
            (
                "enum Op { Push(U8), Pop } fn f(o: Op) -> U8 { match o { Op::Push(0) => 1, Op::Pop => 2 } }",
                Some("Op::Push(_)"),
            ),
            (
                "fn f(o: Option<U8>, b: Bool) -> U8 { match (o, b) { (Option::Some(x), true) => x, (Option::None, _) => 0 } }",
                Some("(Option::Some(_), false)"),
            ),
            (
                "fn f(p: (U8, U8)) -> Bool { match p { (x, x) => true } }",
                Some("(_, _)"),
            ),
            (
                "enum Color { Red, Green, Blue } fn f(c: Color) -> U8 { match c { Color::Red => 1, Color::Green => 2, Color::Purple => 3 } }",
                Some("Color::Blue"),
            ),
            (
                "fn f(b: Bool) -> U8 { match b { true => 1 } }",
                Some("false"),
            ),
            (
                "fn f(n: U8) -> U8 { match n { 0 => 1, 1 => 2 } }",
                Some("_"),
            ),
            (
                "fn f(xs: List<U8>) -> U8 { match xs { [] => 0, [h] => h } }",
                Some("[_, _, ..]"),
            ),
            (
                "fn f(r: Result<U8, U8>) -> U8 { match r { Result::Ok(v) | Result::Err(v) => v } }",
                None,
            ),
            (
                "enum Op { Push(U8), Pop, Dup(U8, U8) } fn f(o: Op) -> U8 { match o { Op::Push(0) | Op::Pop => 0, Op::Push(n) => n, Op::Dup(_, m) => m } }",
                None,
            ),
            (
                "fn f(t: (Bool, Bool)) -> U8 { match t { (true, true) => 3, (true, false) => 2, (false, true) => 1, (false, false) => 0 } }",
                None,
            ),
            (
                "fn f(xs: List<U8>) -> U8 { match xs { [] => 0, [h] => h, [h, _, ..] => h + 1 } }",
                None,
            ),
            (
                "struct P { x: U8, y: U8 } fn f(p: P) -> U8 { match p { P { x: 0, .. } => 0, P { x, y } => x + y } }",
                None,
            ),
            (
                "fn f(p: (U8, U8)) -> Bool { match p { (x, x) => true, _ => false } }",
                None,
            ),
            ("fn f(b: U8, a: U8) -> U8 { match b { a => a } }", None),
            (
                "enum S { A { x: U8 }, B } fn f(s: S) -> U8 { match s { S::A { x } => x, S::B => 0 } }",
                None,
            ),
            (
                "enum S { A { x: U8 }, B } fn f(s: S) -> U8 { match s { S::A { x: 0 } => 0, S::B => 0 } }",
                Some("S::A { .. }"),
            ),
        ];
        for (src, want) in cases {
            let cov = coverage(src);
            assert_eq!(cov.witness.as_deref(), want, "{src}");
            assert_eq!(cov.exhaustive, want.is_none(), "{src}");
        }
    }

    /// One arm `(true | false, ..)` over a `width`-tuple of `Bool`: `2^width` alternatives.
    fn bool_tuple_match(width: usize) -> String {
        let tys = vec!["Bool"; width].join(", ");
        let pats = vec!["true | false"; width].join(", ");
        format!("fn f(t: ({tys})) -> U8 {{ match t {{ ({pats}) => 0 }} }}")
    }

    #[test]
    fn or_pattern_splits_beyond_the_budget_fail_closed() {
        for width in [13, 80] {
            let cov = coverage(&bool_tuple_match(width));
            assert!(cov.or_budget_exceeded, "width {width}");
            assert!(!cov.exhaustive && cov.needs_fallback, "width {width}");
            assert_eq!(cov.guarded_arms, vec![0]);
        }
    }

    #[test]
    fn or_pattern_splits_within_the_budget_are_analysed() {
        let cov = coverage(&bool_tuple_match(8));
        assert!(!cov.or_budget_exceeded);
        assert!(cov.exhaustive);
        assert!(cov.redundant_arms.is_empty());
        assert!(!cov.needs_fallback);
    }

    #[test]
    fn or_alternative_counts_match_the_expansion() {
        let prog = parse_program(&bool_tuple_match(5)).expect("parse");
        let TopItem::Fn(f) = &prog.items[0] else {
            panic!("expected a fn");
        };
        let Expr::Match { arms, .. } = &f.body else {
            panic!("expected a match body");
        };
        let pat = &arms[0].0;
        assert_eq!(super::or_alternatives(pat, super::MAX_OR_ALTERNATIVES), 32);
        assert_eq!(super::expand_or(pat).len(), 32);
        assert_eq!(super::or_alternatives(pat, 7), 8);
    }

    fn core_arm(
        pat: crate::lang::core_ir::Pat,
    ) -> (crate::lang::core_ir::Pat, crate::lang::core_ir::Expr) {
        use crate::lang::core_ir::{CoreTy, Expr};
        (pat, Expr::Unit(CoreTy::Unit))
    }

    fn core_tuple(elems: Vec<crate::lang::core_ir::Pat>) -> crate::lang::core_ir::Pat {
        use crate::lang::core_ir::Pat;
        elems
            .into_iter()
            .rev()
            .reduce(|tail, head| Pat::Tuple(Box::new(head), Box::new(tail)))
            .expect("non-empty tuple")
    }

    fn core_bool_split(width: usize) -> crate::lang::core_ir::Pat {
        use crate::lang::core_ir::Pat;
        core_tuple(vec![
            Pat::Or(
                Box::new(Pat::Bool(true)),
                Box::new(Pat::Bool(false))
            );
            width
        ])
    }

    #[test]
    fn core_or_pattern_splits_beyond_the_budget_need_a_fallback() {
        let sigs = EnumSigs::new();
        for width in [13, 80] {
            assert!(
                super::core_needs_fallback(&[core_arm(core_bool_split(width))], &sigs),
                "width {width}"
            );
        }
        assert!(!super::core_needs_fallback(
            &[core_arm(core_bool_split(8))],
            &sigs
        ));
    }

    /// For each column, one arm per variant of `E` with wildcards elsewhere.
    fn diagonal_enum_match(width: usize) -> String {
        let tys = vec!["E"; width].join(", ");
        let mut arms = Vec::new();
        for col in 0..width {
            for variant in ["A", "B", "C"] {
                let mut pats = vec!["_".to_owned(); width];
                pats[col] = format!("E::{variant}");
                arms.push(format!("({}) => 0", pats.join(", ")));
            }
        }
        format!(
            "enum E {{ A, B, C }} fn f(t: ({tys})) -> U8 {{ match t {{ {} }} }}",
            arms.join(", ")
        )
    }

    #[test]
    fn wide_matrices_beyond_the_step_budget_fail_closed() {
        let cov = coverage(&diagonal_enum_match(24));
        assert!(!cov.exhaustive && cov.needs_fallback);
        assert!(cov.witness.is_some_and(|w| w.contains("exceeded")));
        assert!(cov.redundant_arms.iter().all(|arm| *arm >= 3));
    }

    #[test]
    fn wide_matrices_within_the_step_budget_are_analysed() {
        let cov = coverage(&diagonal_enum_match(5));
        assert!(cov.exhaustive);
        assert_eq!(cov.redundant_arms, (3..15).collect::<Vec<_>>());
    }

    #[test]
    fn wide_core_matrices_beyond_the_step_budget_need_a_fallback() {
        use crate::lang::core_ir::Pat;
        let diagonal = |width: usize| {
            let mut arms = Vec::new();
            for col in 0..width {
                for value in [true, false] {
                    let mut pats = vec![Pat::Wild; width];
                    pats[col] = Pat::Bool(value);
                    arms.push(core_arm(core_tuple(pats)));
                }
            }
            arms
        };
        let sigs = EnumSigs::new();
        assert!(super::core_needs_fallback(&diagonal(32), &sigs));
        assert!(!super::core_needs_fallback(&diagonal(5), &sigs));
    }

    #[test]
    fn redundant_and_guarded_arms_are_reported() {
        let cov = coverage(
            "enum Color { Red, Green, Blue } fn f(c: Color) -> U8 { match c { Color::Red => 1, _ => 2, Color::Blue => 3 } }",
        );
        assert!(cov.exhaustive);
        assert_eq!(cov.redundant_arms, vec![2]);
        assert!(!cov.needs_fallback);

        let cov = coverage("fn f(p: (U8, U8)) -> Bool { match p { (x, x) => true, _ => false } }");
        assert_eq!(cov.guarded_arms, vec![0]);
        assert!(cov.redundant_arms.is_empty());
        assert!(cov.needs_fallback);
    }
}
