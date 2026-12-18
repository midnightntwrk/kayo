#![forbid(unsafe_code)]
//! Maranget usefulness analysis for `match` exhaustiveness and arm redundancy.
//!
//! The same algorithm (and the same function names) is specified in
//! `semantics/kayo-lang/spec/check.kayo` so the Rust and self-hosted checkers agree.

use crate::lang::ast::DeclNamespace as Ns;
use crate::lang::ast::{
    BinOp, BitField, EnumDecl, Expr, FieldDecl, FieldPat, HookBind,
    LawBody, MachineItem, Param, Pat, Program, QueryClause, RuleDecl, StateExpr, StatePat,
    TapeDecl, TopItem, TypeExpr, VariantDecl, VariantKind, WhereClause,
};
use crate::lang::core_ir::CoreMachine;
use crate::lang::span::{LangError, Span};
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
}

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
    let mut rows: Vec<Row> = Vec::new();
    let mut redundant_arms = Vec::new();
    let mut guarded_arms = Vec::new();
    for (i, p) in pats.iter().enumerate() {
        let alts = expand_or(p);
        let mut arm_useful = false;
        let mut arm_guarded = false;
        for alt in &alts {
            let row = Row {
                pats: vec![normalize_pat(alt)],
                guarded: row_is_guarded(alt),
            };
            let prior: Vec<Row> = rows.iter().filter(|r| !r.guarded).cloned().collect();
            if match_useful(&prior, &row.pats, enums).is_some() {
                arm_useful = true;
            }
            arm_guarded |= row.guarded;
            rows.push(row);
        }
        if !arm_useful {
            redundant_arms.push(i);
        }
        if arm_guarded {
            guarded_arms.push(i);
        }
    }
    let missing = match_useful(&rows, &[MPat::Wild], enums);
    let exhaustive = missing.is_none();
    let witness = missing.and_then(|w| w.first().map(format_mpat));
    let needs_fallback = !exhaustive || !guarded_arms.is_empty();
    MatchCoverage {
        exhaustive,
        witness,
        redundant_arms,
        guarded_arms,
        needs_fallback,
    }
}

/// Split every `|` alternative (at any depth) into separate `|`-free patterns.
#[must_use]
pub fn expand_or(p: &Pat) -> Vec<Pat> {
    match p {
        Pat::Or(a, b, _) => {
            let mut out = expand_or(a);
            out.extend(expand_or(b));
            out
        }
        Pat::At(x, inner, sp) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::At(x.clone(), Box::new(q), *sp))
            .collect(),
        Pat::Some(inner, sp) => expand_or(inner).into_iter().map(|q| Pat::Some(Box::new(q), *sp)).collect(),
        Pat::Ok(inner, sp) => expand_or(inner).into_iter().map(|q| Pat::Ok(Box::new(q), *sp)).collect(),
        Pat::Err(inner, sp) => expand_or(inner).into_iter().map(|q| Pat::Err(Box::new(q), *sp)).collect(),
        Pat::ListSingle(inner, sp) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::ListSingle(Box::new(q), *sp))
            .collect(),
        Pat::Tuple(a, b, sp) => {
            let bs = expand_or(b);
            expand_or(a)
                .into_iter()
                .flat_map(|a2| {
                    bs.iter()
                        .map(move |b2| Pat::Tuple(Box::new(a2.clone()), Box::new(b2.clone()), *sp))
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

fn collect_binders(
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
        Pat::Or(a, b, span) => {
            *opaque = true;
            let start = out.len();
            collect_binders(a, out, opaque, visible)?;
            let mut other = Vec::new();
            collect_binders(b, &mut other, opaque, visible)?;
            if out[start..].iter().collect::<BTreeSet<_>>() != other.iter().collect() {
                return Err(LangError::refusal(
                    "or-pat-binder-mismatch",
                    *span,
                    "both alternatives must bind the same names",
                ));
            }
        }
        Pat::Bits(bfs, _) => {
            *opaque = true;
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.push(name.clone());
                }
            }
        }
        Pat::Some(inner, _)
        | Pat::Ok(inner, _)
        | Pat::Err(inner, _)
        | Pat::ListSingle(inner, _) => {
            collect_binders(inner, out, opaque, visible)?;
        }
        Pat::Tuple(a, b, _)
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
        Pat::Wild(_) | Pat::Var(_, _) | Pat::Bits(_, _) | Pat::Or(_, _, _) => MPat::Wild,
        Pat::At(_, inner, _) => normalize_pat(inner),
        Pat::Bool(b, _) => ctor0(if *b { "true" } else { "false" }),
        Pat::Int(n, _) => ctor0(&format!("#lit:i:{n}")),
        Pat::BigInt(u, _) => ctor0(&format!("#lit:i:{}", u.to_dec_string())),
        Pat::Str(s, _) => ctor0(&format!("#lit:s:{s}")),
        Pat::Some(inner, _) => MPat::Ctor("Option::Some".to_owned(), vec![normalize_pat(inner)]),
        Pat::None(_) => ctor0("Option::None"),
        Pat::Ok(inner, _) => MPat::Ctor("Result::Ok".to_owned(), vec![normalize_pat(inner)]),
        Pat::Err(inner, _) => MPat::Ctor("Result::Err".to_owned(), vec![normalize_pat(inner)]),
        Pat::Tuple(a, b, _) => MPat::Ctor(TUPLE.to_owned(), vec![normalize_pat(a), normalize_pat(b)]),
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
        Pat::ListSingle(inner, _) => MPat::Ctor(CONS.to_owned(), vec![normalize_pat(inner), ctor0(NIL)]),
        Pat::ListCons { head, tail, .. } => {
            MPat::Ctor(CONS.to_owned(), vec![normalize_pat(head), normalize_pat(tail)])
        }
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
fn sig_complete(hs: &[Head], enums: &EnumSigs) -> bool {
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
    let fam = fams[0].clone();
    if fams.iter().any(|f| *f != fam) {
        return false;
    }
    match fam {
        Family::Single => true,
        Family::Lit | Family::Unknown => false,
        Family::Bool | Family::Option | Family::Result | Family::List | Family::Enum(_) => {
            family_ctors(&fam, enums).iter().all(|c| names.contains(c.as_str()))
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
fn match_useful(rows: &[Row], q: &[MPat], enums: &EnumSigs) -> Option<Vec<MPat>> {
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
            match_useful(&srows, &sq, enums).map(|w| rebuild(&head, arity, &[], w))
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
            match_useful(&srows, &sq, enums).map(|w| rebuild(&head, names.len(), &names, w))
        }
        MPat::Wild => {
            let hs = heads(rows);
            if sig_complete(&hs, enums) {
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
                    if let Some(w) = match_useful(&srows, &sq, enums) {
                        return Some(rebuild(&head, arity, &names, w));
                    }
                }
                None
            } else {
                let w = match_useful(&default_rows(rows), qs, enums)?;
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
                return format!("({})", args.iter().map(format_mpat).collect::<Vec<_>>().join(", "));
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
                _ => format!("{c}({})", args.iter().map(format_mpat).collect::<Vec<_>>().join(", ")),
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
pub fn enum_sigs(enums: &[EnumDecl], machines: &[CoreMachine]) -> EnumSigs {
    let mut sigs: EnumSigs = enums
        .iter()
        .map(|e| (e.name.clone(), e.variants.iter().map(|v| v.name.clone()).collect()))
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
    let private = super::private_items(program);
    let decls = PatternDecls::new(program);
    let context = |module| MatchCx {
        in_compose: false,
        enums,
        private: &private,
        decls: &decls,
        types: BTreeMap::new(),
        module,
        locals: BTreeSet::new(),
    };
    for item in &program.items {
        let mut cx = context(
            super::decl_key(item)
                .and_then(|(ns, n)| program.decl_modules.get(ns, &n).map(String::as_str)),
        );
        cx.item(item)?;
    }
    let cx = context(program.modules.last().map(|m| m.id.as_str()));
    for t in &program.tests {
        cx.binds(&t.hook_binds)?;
        cx.expr(&t.body)?;
    }
    Ok(())
}

#[derive(Default)]
pub(crate) struct PatternDecls<'a> {
    pub(crate) records: BTreeMap<&'a str, &'a [FieldDecl]>,
    pub(crate) variants: BTreeMap<&'a str, &'a [VariantDecl]>,
    params: BTreeMap<&'a str, &'a [String]>,
    functions: BTreeMap<&'a str, &'a super::ast::FnDecl>,
    returns: BTreeMap<String, TypeExpr>,
    events: BTreeMap<&'a str, &'a TypeExpr>,
    queries: BTreeMap<&'a str, &'a TypeExpr>,
    constants: BTreeMap<&'a str, &'a TypeExpr>,
    methods: BTreeMap<(&'a str, &'a str), TypeExpr>,
    tapes: BTreeMap<(&'a str, &'a str), &'a TypeExpr>,
    groups: BTreeMap<&'a str, &'a [TapeDecl]>,
}

pub(crate) fn unknown_type() -> TypeExpr {
    TypeExpr::Named(String::new(), vec![])
}

// An empty list, None, Ok or Err leaves component types for another branch to fill.
fn unify_types(a: TypeExpr, b: TypeExpr) -> TypeExpr {
    let merge = |a: Box<TypeExpr>, b: Box<TypeExpr>| Box::new(unify_types(*a, *b));
    match (a, b) {
        (TypeExpr::Named(n, _), b) | (b, TypeExpr::Named(n, _)) if n.is_empty() => b,
        (TypeExpr::Pool(a), TypeExpr::Pool(b)) => TypeExpr::Pool(merge(a, b)),
        (TypeExpr::Trace(a), TypeExpr::Trace(b)) => TypeExpr::Trace(merge(a, b)),
        (TypeExpr::Option(a), TypeExpr::Option(b)) => TypeExpr::Option(merge(a, b)),
        (TypeExpr::List(a), TypeExpr::List(b)) => TypeExpr::List(merge(a, b)),
        (TypeExpr::Set(a), TypeExpr::Set(b)) => TypeExpr::Set(merge(a, b)),
        (TypeExpr::Map(a, b), TypeExpr::Map(c, d)) => TypeExpr::Map(merge(a, c), merge(b, d)),
        (TypeExpr::Named(n, xs), TypeExpr::Named(m, ys)) if n == m && xs.len() == ys.len() => {
            TypeExpr::Named(
                n,
                xs.into_iter()
                    .zip(ys)
                    .map(|(x, y)| unify_types(x, y))
                    .collect(),
            )
        }
        (TypeExpr::Result(a, b), TypeExpr::Result(c, d)) => {
            TypeExpr::Result(merge(a, c), merge(b, d))
        }
        (TypeExpr::Tuple(a, b, more), TypeExpr::Tuple(c, d, other)) if more == other => {
            TypeExpr::Tuple(merge(a, c), merge(b, d), more)
        }
        (a, b) if a == b => a,
        (TypeExpr::Int, t) | (t, TypeExpr::Int)
            if matches!(
                t,
                TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::I64
                    | TypeExpr::U256
            ) =>
        {
            t
        }
        _ => TypeExpr::Named("#conflict".into(), vec![]),
    }
}

// Infer the constructor's type arguments by pairing declared payloads with actual
// argument types. A parameter can occur inside another data type or container.
fn infer_argument(name: &str, formal: &TypeExpr, actual: &TypeExpr) -> Option<TypeExpr> {
    use TypeExpr::{List, Map, Named, Option as Opt, Pool, Result as Res, Set, Trace, Tuple};
    match (formal, actual) {
        (Named(n, ts), t) if n == name && ts.is_empty() => Some(t.clone()),
        (Named(n, ts), Named(m, us)) if n == m => ts
            .iter()
            .zip(us)
            .filter_map(|(a, b)| infer_argument(name, a, b))
            .reduce(unify_types),
        (List(x), List(y))
        | (Opt(x), Opt(y))
        | (Set(x), Set(y))
        | (Pool(x), Pool(y))
        | (Trace(x), Trace(y)) => infer_argument(name, x, y),
        (Res(a, b), Res(x, y)) | (Map(a, b), Map(x, y)) | (Tuple(a, b, ..), Tuple(x, y, ..)) => {
            [infer_argument(name, a, x), infer_argument(name, b, y)]
                .into_iter()
                .flatten()
                .reduce(unify_types)
        }
        _ => None,
    }
}

fn substitute(t: &mut TypeExpr, params: &[String], args: &[TypeExpr]) {
    match t {
        TypeExpr::Named(n, ts) => {
            if ts.is_empty()
                && let Some(i) = params.iter().position(|p| p == n)
            {
                *t = args.get(i).cloned().unwrap_or_else(unknown_type);
            } else {
                for ty in ts {
                    substitute(ty, params, args);
                }
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => substitute(x, params, args),
        TypeExpr::Result(x, y) | TypeExpr::Map(x, y) | TypeExpr::Tuple(x, y, ..) => {
            substitute(x, params, args);
            substitute(y, params, args);
        }
        _ => {}
    }
}

impl<'a> PatternDecls<'a> {
    pub(crate) fn new(program: &'a Program) -> Self {
        let mut this = Self::default();
        this.returns.insert(
            "span_of".to_owned(),
            TypeExpr::Named("Span".to_owned(), vec![]),
        );
        for item in &program.items {
            match item {
                TopItem::Struct(s) => {
                    this.params.insert(&s.name, &s.type_params);
                    this.records.insert(&s.name, &s.fields);
                }
                TopItem::Enum(e) => {
                    this.params.insert(&e.name, &e.type_params);
                    this.variants.insert(&e.name, &e.variants);
                }
                TopItem::Fn(f) => {
                    this.functions.insert(&f.name, f);
                }
                TopItem::Query(q) => {
                    this.queries.insert(&q.name, &q.ret_ty);
                }
                TopItem::Const { name, ty, .. } => {
                    this.constants.insert(name, ty);
                }
                TopItem::TapesGroup { name, decls, .. } => {
                    this.groups.insert(name, decls);
                }
                TopItem::Mapping(m) => {
                    this.returns.insert(
                        format!("{}_decode", m.name),
                        TypeExpr::Option(Box::new(m.dst_ty.clone())),
                    );
                    this.returns
                        .insert(format!("{}_encode", m.name), m.src_ty.clone());
                }
                TopItem::Grammar(g) => {
                    let ast_ty = TypeExpr::Named(g.ast_ty.clone(), vec![]);
                    for suffix in ["parse", "parse_str", "parse_bytes"] {
                        this.returns.insert(
                            format!("{}_{suffix}", g.name),
                            TypeExpr::Option(Box::new(ast_ty.clone())),
                        );
                    }
                    this.returns.insert(
                        format!("{}_parse_cst", g.name),
                        TypeExpr::Option(Box::new(TypeExpr::Named(
                            "Cst".to_owned(),
                            vec![ast_ty],
                        ))),
                    );
                    let unparse_ty = if g.source == "Bytes" {
                        TypeExpr::Bytes
                    } else {
                        TypeExpr::Str
                    };
                    this.returns.insert(format!("{}_unparse", g.name), unparse_ty);
                    this.returns
                        .insert(format!("{}_unparse_bytes", g.name), TypeExpr::Bytes);
                    this.returns
                        .insert(format!("{}_unparse_cst", g.name), TypeExpr::Str);
                }
                TopItem::Machine(m) => {
                    this.inherit(&m.name, m.refines.as_ref());
                    if let Some(t) = &m.emits {
                        this.events.insert(&m.name, t);
                    }
                    for item in &m.items {
                        match item {
                            MachineItem::States(vs, _) => {
                                this.variants.insert(&m.name, vs);
                            }
                            MachineItem::Rule(r) => {
                                let m_ty = TypeExpr::Named(m.name.clone(), Vec::new());
                                let base_ty = match &r.ret_ty {
                                    Some(rt) if !matches!(rt, TypeExpr::Unit) => {
                                        TypeExpr::pair(Box::new(m_ty), Box::new(rt.clone()))
                                    }
                                    _ => m_ty,
                                };
                                this.methods.insert(
                                    (&m.name, &r.name),
                                    if super::compose::rule_is_guarded(r) {
                                        TypeExpr::Option(Box::new(base_ty))
                                    } else {
                                        base_ty
                                    },
                                );
                            }
                            MachineItem::Tapes(ts, _) => this.add_tapes(&m.name, ts),
                            MachineItem::RemoveRule(..) => {}
                        }
                    }
                    this.methods
                        .entry((&m.name, "run"))
                        .or_insert_with(|| TypeExpr::Named(m.name.clone(), Vec::new()));
                }
                _ => {}
            }
        }
        this
    }

    fn inherit(&mut self, name: &'a str, refines: Option<&(String, String)>) {
        let Some((base, _)) = refines else { return };
        if let Some(&t) = self.events.get(base.as_str()) {
            self.events.insert(name, t);
        }
        if let Some(&states) = self.variants.get(base.as_str()) {
            self.variants.insert(name, states);
        }
        let tapes = self
            .tapes
            .iter()
            .filter(|((owner, _), _)| owner == base)
            .map(|((_, field), &t)| ((name, *field), t))
            .collect::<Vec<_>>();
        self.tapes.extend(tapes);
        let methods = self
            .methods
            .iter()
            .filter(|((owner, _), _)| owner == base)
            .map(|((_, method), t)| ((name, *method), t.clone()))
            .collect::<Vec<_>>();
        self.methods.extend(methods);
    }

    fn add_tapes(&mut self, owner: &'a str, ts: &'a [TapeDecl]) {
        let mut pending = vec![ts];
        let mut seen = BTreeSet::new();
        while let Some(fields) = pending.pop() {
            for t in fields {
                match t {
                    TapeDecl::Field { name, ty, .. } => {
                        self.tapes.insert((owner, name), ty);
                    }
                    TapeDecl::Spread { group, .. } => {
                        if seen.insert(group) && let Some(&fields) = self.groups.get(group.as_str()) {
                            pending.push(fields);
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn variant(&self, name: &str, v: &str) -> Option<&VariantKind> {
        self.variants
            .get(name)?
            .iter()
            .find(|d| d.name == v)
            .map(|d| &d.kind)
    }

    pub(crate) fn member_type(&self, owner: Option<&TypeExpr>, member: &TypeExpr) -> TypeExpr {
        let mut t = member.clone();
        if let Some(TypeExpr::Named(n, args)) = owner
            && let Some(params) = self.params.get(n.as_str())
            && !params.is_empty()
        {
            substitute(&mut t, params, args);
        }
        t
    }

    fn constructed(&self, name: &str, e: &Expr, locals: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        let Some(params) = self.params.get(name).filter(|ps| !ps.is_empty()) else {
            return TypeExpr::Named(name.to_owned(), vec![]);
        };
        let mut pairs = Vec::new();
        match e {
            Expr::QualCall {
                op,
                args: Some(args),
                ..
            } => {
                if let Some(VariantKind::Tuple(ts)) = self.variant(name, op) {
                    pairs.extend(ts.iter().zip(args));
                }
            }
            Expr::StructLit { fields, .. } | Expr::CtorStruct { fields, .. } => {
                let ds = if let Expr::CtorStruct { variant, .. } = e {
                    match self.variant(name, variant) {
                        Some(VariantKind::Struct(ds)) => ds.as_slice(),
                        _ => &[],
                    }
                } else {
                    self.records.get(name).copied().unwrap_or_default()
                };
                for (n, v) in fields {
                    if let Some(d) = ds.iter().find(|d| d.name == *n) {
                        pairs.push((&d.ty, v));
                    }
                }
            }
            _ => {}
        }
        let args = self.type_arguments(params, pairs, locals);
        TypeExpr::Named(name.to_owned(), args)
    }

    fn type_arguments(
        &self,
        params: &[String],
        pairs: Vec<(&TypeExpr, &Expr)>,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Vec<TypeExpr> {
        let actual: Vec<_> = pairs
            .into_iter()
            .filter_map(|(t, v)| self.infer(v, locals).map(|a| (t, a)))
            .collect();
        params
            .iter()
            .map(|p| {
                actual
                    .iter()
                    .filter_map(|(t, a)| infer_argument(p, t, a))
                    .reduce(unify_types)
                    .unwrap_or_else(unknown_type)
            })
            .collect()
    }

    pub(crate) fn bind(
        &self,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        locals: &mut BTreeMap<String, TypeExpr>,
    ) {
        super::compose::collect_pat_binders(pat, ty, self, &mut |name, _, t, _| {
            if let Some(n) = name {
                locals.insert(n.to_owned(), t.cloned().unwrap_or_else(unknown_type));
            }
        });
    }

    pub(crate) fn element_type(&self, xs: &Expr, locals: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        match self.infer(xs, locals) {
            Some(
                TypeExpr::List(t)
                | TypeExpr::Set(t)
                | TypeExpr::Option(t)
                | TypeExpr::Result(t, _)
                | TypeExpr::Pool(t),
            ) => *t,
            Some(TypeExpr::Trace(t)) => TypeExpr::Named("#step".into(), vec![*t]),
            _ => unknown_type(),
        }
    }

    pub(crate) fn callback_types(
        &self,
        op: &str,
        args: &[Expr],
        index: usize,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Vec<TypeExpr> {
        let Some(xs) = args.first() else {
            return vec![];
        };
        let elem = self.element_type(xs, locals);
        if let Some(TypeExpr::Map(k, v)) = self.infer(xs, locals) {
            return vec![*k, *v];
        }
        match op {
            "sort_by" => vec![elem.clone(), elem],
            "map_step" => vec![TypeExpr::U64, elem],
            "fold" | "reduce_by_key" if index >= 2 && index < args.len() => {
                let value = match elem {
                    TypeExpr::Tuple(_, v, _) if op == "reduce_by_key" && args.len() == 3 => *v,
                    t => t,
                };
                let mut acc = self
                    .infer(&args[index - 1], locals)
                    .unwrap_or_else(unknown_type);
                if let Expr::Lambda { params, body, .. } = &args[index] {
                    for _ in 0..2 {
                        let mut scope = locals.clone();
                        for (p, t) in params.iter().zip([&acc, &value]) {
                            self.bind(p, Some(t), &mut scope);
                        }
                        if let Some(out) = self.infer(body, &scope) {
                            acc = unify_types(acc, out);
                        }
                    }
                }
                vec![acc, value]
            }
            _ => vec![elem],
        }
    }

    #[expect(clippy::too_many_lines, reason = "infers return types across stdlib collection operations")]
    fn collection_call(
        &self,
        ns: &str,
        op: &str,
        args: &[Expr],
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        use TypeExpr::{List, Map, Option as Opt, Pool, Result as Res, Set};
        let arg = |i: usize| {
            args.get(i)
                .and_then(|e| self.infer(e, locals))
                .unwrap_or_else(unknown_type)
        };
        let lambda = |i: usize, types: &[TypeExpr]| {
            let Expr::Lambda { params, body, .. } = args.get(i)? else {
                return None;
            };
            let mut inner = locals.clone();
            for (p, t) in params.iter().zip(types) {
                self.bind(p, Some(t), &mut inner);
            }
            self.infer(body, &inner)
        };
        let list = |t| List(Box::new(t));
        let base = arg(0);
        let elem = match &base {
            List(t) | Set(t) | Opt(t) | Res(t, _) => t.as_ref().clone(),
            _ => unknown_type(),
        };
        let (key, value) = match &base {
            Map(k, v) => (k.as_ref().clone(), v.as_ref().clone()),
            Pool(v) => (TypeExpr::U64, v.as_ref().clone()),
            _ => (unknown_type(), unknown_type()),
        };
        Some(match (ns, op) {
            (
                _,
                "contains" | "is_empty" | "all" | "any" | "is_some" | "is_none" | "is_ok"
                | "is_err",
            ) => TypeExpr::Bool,
            ("List", "empty") => list(unknown_type()),
            ("List", "first" | "head" | "last" | "get" | "find") => Opt(Box::new(elem)),
            ("List", "get_or") => unify_types(elem, arg(2)),
            ("List", "concat") | ("Set", "union") => unify_types(base, arg(1)),
            ("List", "push") => list(unify_types(elem, arg(1))),
            ("List", "set") => list(unify_types(elem, arg(2))),
            (
                "List",
                "pop" | "tail" | "reverse" | "take" | "drop" | "slice" | "filter" | "sort_by",
            )
            | ("Set", "remove" | "difference" | "intersection")
            | ("Map", "remove" | "retain") => base,
            ("List", "map") => list(lambda(1, &[elem])?),
            ("List", "filter_map") => {
                let Opt(t) = lambda(1, &[elem])? else {
                    return None;
                };
                List(t)
            }
            ("List", "fold") => self
                .callback_types(op, args, 2, locals)
                .into_iter()
                .next()?,
            ("List", "flat_map") | ("Option", "and_then") => lambda(1, &[elem])?,
            ("Result", "and_then") => {
                let Res(_, err) = base else { return None };
                unify_types(Res(Box::new(unknown_type()), err), lambda(1, &[elem])?)
            }
            ("Option" | "Result", "unwrap_or" | "get_or") => unify_types(elem, arg(1)),
            ("Option" | "Result", "unwrap") => elem,
            ("Option", "map") => Opt(Box::new(lambda(1, &[elem])?)),
            ("Result", "map") => {
                let Res(_, err) = base else { return None };
                Res(Box::new(lambda(1, &[elem])?), err)
            }
            ("Map", "empty") => Map(Box::new(unknown_type()), Box::new(unknown_type())),
            ("Map", "insert") => Map(
                Box::new(unify_types(key, arg(1))),
                Box::new(unify_types(value, arg(2))),
            ),
            ("Map", "get" | "get_mut") => Opt(Box::new(value)),
            ("Map", "get_or") => unify_types(value, arg(2)),
            ("Map" | "Pool", "entries") => list(TypeExpr::pair(Box::new(key), Box::new(value))),
            ("Map" | "Pool", "map_step") => {
                let raw_out = lambda(1, &[key.clone(), value])?;
                let out_elem = match raw_out {
                    TypeExpr::Tuple(_, r, false) => *r,
                    _ => TypeExpr::Unit,
                };
                TypeExpr::pair(
                    Box::new(arg(0)),
                    Box::new(list(TypeExpr::pair(Box::new(key), Box::new(out_elem)))),
                )
            }
            ("Map", "keys") => list(key),
            ("Map", "values") => list(value),
            ("Map", "reduce_by_key") => {
                let (key, init) = if args.len() == 4 {
                    (lambda(1, &[elem])?, arg(2))
                } else {
                    let TypeExpr::Tuple(k, ..) = elem else {
                        return None;
                    };
                    (*k, arg(1))
                };
                Map(Box::new(key), Box::new(init))
            }
            ("Set", "empty") => Set(Box::new(unknown_type())),
            ("Set", "insert") => Set(Box::new(unify_types(elem, arg(1)))),
            ("Set", "to_list") => list(elem),
            ("Pool", "spawn" | "remove") => arg(0),
            _ => return None,
        })
    }

    #[expect(
        clippy::too_many_lines,
        reason = "infer surface expression types before lowering"
    )]
    pub(crate) fn infer(&self, e: &Expr, locals: &BTreeMap<String, TypeExpr>) -> Option<TypeExpr> {
        let infer = |e| self.infer(e, locals);
        let component = |e| Box::new(infer(e).unwrap_or_else(unknown_type));
        let scoped = |p: &Pat, t: Option<&TypeExpr>, body: &Expr| {
            let mut scope = locals.clone();
            self.bind(p, t, &mut scope);
            self.infer(body, &scope)
        };
        match e {
            Expr::Var(n, _) => locals
                .get(n)
                .or_else(|| self.constants.get(n.as_str()).copied())
                .cloned(),
            Expr::Int(..) => Some(TypeExpr::Int),
            Expr::BigInt(..) => Some(TypeExpr::U256),
            Expr::Bool(..) | Expr::IsPat { .. } | Expr::Forall { .. } | Expr::Exists { .. } => {
                Some(TypeExpr::Bool)
            }
            Expr::Str(..) => Some(TypeExpr::Str),
            Expr::Unit(_) | Expr::Discard(..) | Expr::Assert { rest: None, .. } => {
                Some(TypeExpr::Unit)
            }
            Expr::Tuple(a, b, sp) => {
                // Only the synthetic tail of a flat tuple shares its closing parenthesis.
                let more = matches!(b.as_ref(), Expr::Tuple(_, _, end) if end.end == sp.end);
                Some(TypeExpr::Tuple(component(a), component(b), more))
            }
            Expr::Some(x, _) => Some(TypeExpr::Option(component(x))),
            Expr::None(_) => Some(TypeExpr::Option(Box::new(unknown_type()))),
            Expr::Ok(x, _) => Some(TypeExpr::Result(component(x), Box::new(unknown_type()))),
            Expr::Err(x, _) => Some(TypeExpr::Result(Box::new(unknown_type()), component(x))),
            Expr::List(xs, _) => Some(TypeExpr::List(Box::new(
                xs.iter()
                    .filter_map(infer)
                    .reduce(unify_types)
                    .unwrap_or_else(unknown_type),
            ))),
            Expr::ListCons { head, tail, .. } => Some(unify_types(
                TypeExpr::List(component(head)),
                *component(tail),
            )),
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                ..
            } => {
                let mut scope = locals.clone();
                scope.insert(elem_var.clone(), self.element_type(list, locals));
                let mut acc = infer(init).unwrap_or_else(unknown_type);
                for _ in 0..2 {
                    scope.insert(acc_var.clone(), acc.clone());
                    if let Some(out) = self.infer(body, &scope) {
                        acc = unify_types(acc, out);
                    }
                }
                Some(acc)
            }
            Expr::StructLit { name, .. }
            | Expr::CtorStruct {
                enum_name: name, ..
            } => Some(self.constructed(name, e, locals)),
            Expr::QualCall { ns, .. } if self.variants.contains_key(ns.as_str()) => {
                Some(self.constructed(ns, e, locals))
            }
            Expr::QualCall { ns, op, args, .. } => {
                if op == "len" {
                    return Some(TypeExpr::U64);
                }
                if matches!(
                    ns.as_str(),
                    "List" | "Option" | "Result" | "Map" | "Set" | "Pool"
                ) {
                    return self.collection_call(
                        ns,
                        op,
                        args.as_deref().unwrap_or_default(),
                        locals,
                    );
                }
                match (ns.as_str(), op.as_str()) {
                    ("Str" | "Bytes", "contains" | "starts_with" | "ends_with") => {
                        return Some(TypeExpr::Bool);
                    }
                    ("Str", "strip_suffix" | "strip_prefix") => {
                        return Some(TypeExpr::Option(Box::new(TypeExpr::Str)));
                    }
                    ("Str" | "Bytes", "get" | "byte_at") => {
                        return Some(TypeExpr::Option(Box::new(TypeExpr::U8)));
                    }
                    ("Str" | "Bytes", "get_or") => return Some(TypeExpr::U8),
                    ("Str", "concat" | "slice" | "from_bytes") => return Some(TypeExpr::Str),
                    ("Bytes", "to_u256_be") => return Some(TypeExpr::U256),
                    (
                        "Bytes",
                        "from_u256_be" | "from_u8" | "zeros" | "concat" | "slice" | "empty"
                        | "push",
                    ) => return Some(TypeExpr::Bytes),
                    _ => {}
                }
                let width = if ns == "Int" {
                    TypeExpr::Int
                } else {
                    super::backend::native::types::width_ns_type(ns)?
                };
                Some(match op.as_str() {
                    "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
                    | "checked_rem" | "from_hex" => TypeExpr::Option(Box::new(width)),
                    "to_u8" => TypeExpr::U8,
                    "to_u32" => TypeExpr::U32,
                    "to_u64" => TypeExpr::U64,
                    "to_int" => TypeExpr::Int,
                    "to_i64" => TypeExpr::I64,
                    "to_u256" => TypeExpr::U256,
                    "to_str" | "to_hex" => TypeExpr::Str,
                    _ => width,
                })
            }
            Expr::Call { callee, args, .. } => {
                let Some(f) = self.functions.get(callee.as_str()) else {
                    return self
                        .queries
                        .get(callee.as_str())
                        .copied()
                        .or_else(|| self.returns.get(callee))
                        .cloned();
                };
                let mut ret = f.ret_ty.clone();
                if !f.type_params.is_empty() {
                    let pairs = f.params.iter().map(|p| &p.ty).zip(args).collect();
                    let types = self.type_arguments(&f.type_params, pairs, locals);
                    substitute(&mut ret, &f.type_params, &types);
                }
                Some(ret)
            }
            Expr::MachineInit { machine, .. } | Expr::MachineRun { machine, .. } => Some(
                TypeExpr::Trace(Box::new(TypeExpr::Named(machine.clone(), vec![]))),
            ),
            Expr::HandleEffect {
                expr: handled_expr,
                handlers,
                ..
            } => {
                let base_ty = infer(handled_expr)?;
                let (is_opt, inner_ty) = match base_ty {
                    TypeExpr::Option(t) => (true, *t),
                    other => (false, other),
                };
                let mut elems = match inner_ty {
                    TypeExpr::Tuple(a, b, false) => {
                        let mut v = vec![*a];
                        for (_, h) in handlers {
                            v.push(infer(h).unwrap_or_else(unknown_type));
                        }
                        v.push(*b);
                        v
                    }
                    single => {
                        let mut v = vec![single];
                        for (_, h) in handlers {
                            v.push(infer(h).unwrap_or_else(unknown_type));
                        }
                        v
                    }
                };
                let mut acc = elems.pop()?;
                for (i, prev) in elems.into_iter().rev().enumerate() {
                    acc = TypeExpr::Tuple(Box::new(prev), Box::new(acc), i != 0);
                }
                Some(if is_opt {
                    TypeExpr::Option(Box::new(acc))
                } else {
                    acc
                })
            }
            Expr::MethodCall { base, method, .. } => match infer(base)? {
                TypeExpr::Trace(elem) => {
                    if let TypeExpr::Named(n, _) = elem.as_ref()
                        && let Some(ret) = self
                            .methods
                            .get(&(n.strip_suffix("__Inst").unwrap_or(n), method.as_str()))
                    {
                        Some(ret.clone())
                    } else {
                        Some(TypeExpr::Trace(elem))
                    }
                }
                TypeExpr::Named(n, _) => self
                    .methods
                    .get(&(n.strip_suffix("__Inst").unwrap_or(&n), method.as_str()))
                    .cloned(),
                _ => None,
            },
            Expr::Field { base, field, .. } => match infer(base)? {
                ty @ TypeExpr::Tuple(..) if field.parse::<usize>().is_ok() => {
                    let idx = field.parse::<usize>().ok()?;
                    ty.tuple_elem_path(idx).map(|(t, _)| t.clone())
                }
                TypeExpr::List(x) if matches!(field.as_str(), "first" | "last") => Some(*x),
                TypeExpr::Trace(x) if matches!(field.as_str(), "first" | "last") => {
                    Some(TypeExpr::Named("#step".into(), vec![*x]))
                }
                TypeExpr::Named(n, args) if n == "#step" && field == "event" => {
                    let TypeExpr::Named(m, _) = args.first()? else {
                        return None;
                    };
                    Some(TypeExpr::Option(Box::new(
                        self.events
                            .get(m.as_str())
                            .copied()
                            .cloned()
                            .unwrap_or_else(unknown_type),
                    )))
                }
                TypeExpr::Named(n, args) if n == "#step" && field == "tapes" => {
                    Some(TypeExpr::Named("#tapes".into(), args))
                }
                TypeExpr::Named(n, args) if n == "#tapes" => {
                    let TypeExpr::Named(m, _) = args.first()? else {
                        return None;
                    };
                    self.tapes
                        .get(&(m.as_str(), field.as_str()))
                        .copied()
                        .cloned()
                }
                TypeExpr::Named(n, args) if n == "Cst" && field == "ast" => {
                    args.first().cloned()
                }
                TypeExpr::Named(n, _) if n == "Cst" && field == "span" => {
                    Some(TypeExpr::Named("Span".into(), vec![]))
                }
                TypeExpr::Named(n, _) if n == "Cst" && field == "text" => Some(TypeExpr::Str),
                TypeExpr::Named(n, _)
                    if n == "Span" && matches!(field.as_str(), "start" | "end" | "line" | "col") =>
                {
                    Some(TypeExpr::Int)
                }
                ref owner @ TypeExpr::Named(ref n, _) => self
                    .records
                    .get(n.as_str())?
                    .iter()
                    .find(|f| f.name == *field)
                    .map(|f| self.member_type(Some(owner), &f.ty)),
                _ => None,
            },
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => scoped(pat, ty.as_deref().or(infer(value).as_ref()), body),
            Expr::If {
                then_br, else_br, ..
            } => [then_br, else_br]
                .into_iter()
                .filter_map(|e| infer(e))
                .reduce(unify_types),
            Expr::Match {
                scrutinee, arms, ..
            } => {
                let t = infer(scrutinee);
                arms.iter()
                    .filter_map(|(p, b)| scoped(p, t.as_ref(), b))
                    .reduce(unify_types)
            }
            Expr::Assert { rest, .. } => rest.as_deref().and_then(infer),
            Expr::Unary { expr, .. } => infer(expr),
            Expr::Binary {
                op:
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::Implies,
                ..
            } => Some(TypeExpr::Bool),
            Expr::Binary {
                op: BinOp::Shl | BinOp::Shr,
                lhs,
                ..
            } => infer(lhs),
            Expr::Binary { lhs, rhs, .. } => match infer(lhs) {
                Some(TypeExpr::Int) | None => infer(rhs).or_else(|| infer(lhs)),
                t => t,
            },
            Expr::Try(x, _) => match infer(x)? {
                TypeExpr::Option(t) | TypeExpr::Result(t, _) => Some(*t),
                _ => None,
            },
            _ => None,
        }
    }
}

#[derive(Clone)]
struct MatchCx<'a> {
    in_compose: bool,
    decls: &'a PatternDecls<'a>,
    types: BTreeMap<String, TypeExpr>,
    enums: &'a EnumSigs,
    module: Option<&'a str>,
    private: &'a BTreeMap<super::DeclKey, &'a str>,
    locals: BTreeSet<String>,
}

impl MatchCx<'_> {
    fn machine_header(
        &mut self,
        hooks: &[String],
        refines: Option<&(String, String)>,
        emits: Option<&TypeExpr>,
        span: Span,
    ) -> Result<(), LangError> {
        for h in hooks {
            self.visible(h, span, &[Ns::Hook])?;
        }
        if let Some((base, proj)) = refines {
            self.visible(base, span, &[Ns::Machine])?;
            self.visible(proj, span, &[Ns::Fn])?;
            for ((owner, name), ty) in &self.decls.tapes {
                if owner == base {
                    self.locals.insert((*name).to_owned());
                    self.types.insert((*name).to_owned(), (*ty).clone());
                }
            }
        }
        if let Some(t) = emits {
            self.ty(t, span)?;
        }
        Ok(())
    }

    fn grammar(&self, items: &[super::ast::GrammarItemDecl]) -> Result<(), LangError> {
        use super::ast::{GrammarItemDecl, GrammarRhs};
        for item in items {
            match item {
                GrammarItemDecl::InlineToken(t) => {
                    if let Some(ty) = &t.ty {
                        self.ty(ty, t.span)?;
                    }
                }
                GrammarItemDecl::NonTermBlock {
                    ast_ty,
                    items,
                    span,
                    ..
                } => {
                    self.visible(ast_ty, *span, &[Ns::Type])?;
                    self.grammar(items)?;
                }
                GrammarItemDecl::Rule {
                    rhs: GrammarRhs::Ctor { enum_name, .. } | GrammarRhs::UnitCtor { enum_name, .. },
                    span,
                    ..
                } => self.visible(enum_name, *span, &[Ns::Type, Ns::Machine])?,
                GrammarItemDecl::Precedence { .. } | GrammarItemDecl::Rule { .. } => {}
            }
        }
        Ok(())
    }

    fn item(&mut self, item: &TopItem) -> Result<(), LangError> {
        match item {
            TopItem::Const {
                value, ty, span, ..
            } => {
                self.ty(ty, *span)?;
                self.expr(value)?;
            }
            TopItem::Struct(s) => {
                for f in &s.fields {
                    self.ty(&f.ty, f.span)?;
                }
            }
            TopItem::Enum(e) => self.variants(&e.variants)?,
            TopItem::Mapping(m) => {
                self.ty(&m.src_ty, m.span)?;
                self.ty(&m.dst_ty, m.span)?;
                for arm in &m.arms {
                    self.pattern(&arm.lhs)?;
                    self.pattern(&arm.rhs)?;
                }
            }
            TopItem::Fn(f) => {
                self.params(&f.params)?;
                self.ty(&f.ret_ty, f.span)?;
                self.opt(f.requires.as_ref())?;
                self.opt(f.decreases.as_ref())?;
                self.expr(&f.body)?;
            }
            TopItem::Machine(m) => {
                self.machine_header(&m.hooks, m.refines.as_ref(), m.emits.as_ref(), m.span)?;
                for item in &m.items {
                    if let MachineItem::Tapes(ts, _) = item {
                        self.tapes(ts)?;
                    }
                }
                for mi in &m.items {
                    match mi {
                        MachineItem::Rule(r) => self.clone().rule(r)?,
                        MachineItem::States(vs, _) => self.variants(vs)?,
                        MachineItem::Tapes(..) | MachineItem::RemoveRule(..) => {}
                    }
                }
            }
            TopItem::Law(l) => self.law(l)?,
            TopItem::Query(q) => {
                self.params(&q.params)?;
                self.ty(&q.ret_ty, q.span)?;
                self.expr(&q.body)?;
            }
            TopItem::TapesGroup { decls, .. } => self.tapes(decls)?,
            TopItem::Grammar(g) => {
                if !matches!(g.source.as_str(), "Str" | "Bytes") {
                    self.visible(&g.source, g.span, &[Ns::Tokens, Ns::Machine])?;
                }
                self.visible(&g.ast_ty, g.span, &[Ns::Type])?;
                self.grammar(&g.items)?;
            }
            TopItem::Effect(h) => {
                for f in &h.fns {
                    self.params(&f.params)?;
                    self.ty(&f.ret_ty, f.span)?;
                }
            }
            TopItem::TokensGroup { entries, .. } => {
                for entry in entries {
                    match entry {
                        super::ast::TokenGroupEntry::Spread { group, span } => {
                            self.visible(group, *span, &[Ns::Tokens])?;
                        }
                        super::ast::TokenGroupEntry::Token(t) => {
                            if let Some(ty) = &t.ty {
                                self.ty(ty, t.span)?;
                            }
                        }
                    }
                }
            }
            TopItem::Import { .. } => {}
        }
        Ok(())
    }

    fn law(&mut self, l: &super::ast::LawDecl) -> Result<(), LangError> {
        match &l.body {
            LawBody::ForallVal { params, body } => {
                self.params(params)?;
                self.expr(body)?;
            }
            LawBody::Expr(e) => self.expr(e)?,
            LawBody::Steps {
                machine,
                body,
                s1,
                s2,
                ..
            } => {
                self.visible(machine, l.span, &[Ns::Machine])?;
                self.locals.extend([s1.clone(), s2.clone()]);
                self.expr(body)?;
            }
            LawBody::Runs {
                machine,
                body,
                first,
                mid,
                last,
                ..
            } => {
                self.visible(machine, l.span, &[Ns::Machine])?;
                self.locals.extend([first.clone(), last.clone()]);
                self.locals.extend(mid.iter().cloned());
                self.expr(body)?;
            }
        }
        Ok(())
    }

    fn visible(&self, name: &str, span: Span, spaces: &[Ns]) -> Result<(), LangError> {
        if let Some(owner) = spaces
            .iter()
            .filter_map(|ns| self.private.get(&(*ns, name.to_owned())).copied())
            .find(|owner| {
                self.module != Some(*owner)
                    && (spaces != [Ns::Const] || !self.locals.contains(name))
            })
        {
            return Err(LangError::refusal(
                "private-import",
                span,
                format!("item {name} is private in module {owner}"),
            ));
        }
        Ok(())
    }

    fn ty(&self, ty: &TypeExpr, span: Span) -> Result<(), LangError> {
        match ty {
            TypeExpr::Trace(t) => {
                if let TypeExpr::Named(n, _) = t.as_ref() {
                    self.visible(n, span, &[Ns::Machine])
                } else {
                    self.ty(t, span)
                }
            }
            TypeExpr::Named(n, args) => {
                self.visible(
                    n,
                    span,
                    if self.decls.records.contains_key(n.as_str())
                        || self.decls.params.contains_key(n.as_str())
                    {
                        &[Ns::Type]
                    } else {
                        &[Ns::Machine]
                    },
                )?;
                args.iter().try_for_each(|a| self.ty(a, span))
            }
            TypeExpr::List(t) | TypeExpr::Option(t) | TypeExpr::Pool(t) | TypeExpr::Set(t) => {
                self.ty(t, span)
            }
            TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) | TypeExpr::Map(a, b) => {
                self.ty(a, span)?;
                self.ty(b, span)
            }
            _ => Ok(()),
        }
    }

    fn variants(&self, variants: &[VariantDecl]) -> Result<(), LangError> {
        for v in variants {
            match &v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(ts) => {
                    for t in ts {
                        self.ty(t, v.span)?;
                    }
                }
                VariantKind::Struct(fs) => {
                    for f in fs {
                        self.ty(&f.ty, f.span)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn tapes(&mut self, tapes: &[TapeDecl]) -> Result<(), LangError> {
        for t in tapes {
            if let TapeDecl::Spread { group, span } = t {
                self.visible(group, *span, &[Ns::Tapes])?;
                if let Some(ts) = self.decls.groups.get(group.as_str()) {
                    for f in *ts {
                        if let TapeDecl::Field { name, ty, .. } = f {
                            self.locals.insert(name.clone());
                            self.types.insert(name.clone(), ty.clone());
                        }
                    }
                }
            }
            if let TapeDecl::Field { name, ty, span, .. } = t {
                self.ty(ty, *span)?;
                self.locals.insert(name.clone());
                self.types.insert(name.clone(), ty.clone());
            }
        }
        Ok(())
    }

    fn params(&mut self, params: &[Param]) -> Result<(), LangError> {
        for p in params {
            self.ty(&p.ty, p.span)?;
            self.locals.insert(p.name.clone());
            self.types.insert(p.name.clone(), p.ty.clone());
        }
        Ok(())
    }

    fn inferred(&self, e: &Expr) -> Option<TypeExpr> {
        self.decls.infer(e, &self.types)
    }

    fn fields(
        &self,
        fields: &[FieldPat],
        declared: &[FieldDecl],
        owner: Option<&TypeExpr>,
        span: Span,
    ) -> Result<(), LangError> {
        for f in fields {
            let (FieldPat::Named(n, _) | FieldPat::Shorthand(n)) = f else {
                continue;
            };
            let Some(d) = declared.iter().find(|d| d.name == *n) else {
                return Err(LangError::refusal(
                    "unknown-struct-field",
                    span,
                    format!("unknown field `{n}`"),
                ));
            };
            if let FieldPat::Named(_, sub) = f {
                self.shape(sub, Some(&self.decls.member_type(owner, &d.ty)))?;
            }
        }
        Ok(())
    }

    fn constructor(
        &self,
        pat: &Pat,
        enum_name: &str,
        variant: &str,
        span: &Span,
        wrong_type: bool,
        owner: Option<&TypeExpr>,
    ) -> Result<(), LangError> {
        let invalid = || {
            LangError::refusal(
                "invalid-ctor-pattern",
                *span,
                format!("invalid pattern for `{enum_name}::{variant}`"),
            )
        };
        if wrong_type {
            return Err(invalid());
        }
        let kind = self.decls.variant(enum_name, variant).ok_or_else(invalid)?;
        match (pat, kind) {
            (Pat::CtorStruct { fields, .. }, VariantKind::Struct(fs)) => {
                self.fields(fields, fs, owner, *span)?;
            }
            (Pat::Ctor { args, .. }, VariantKind::Unit | VariantKind::Tuple(_)) => {
                let types = match kind {
                    VariantKind::Tuple(ts) => ts.as_slice(),
                    _ => &[],
                };
                if args.len() != types.len() {
                    return Err(LangError::refusal(
                        "ctor-arity-mismatch",
                        *span,
                        format!("`{enum_name}::{variant}` expects {} arguments", types.len()),
                    ));
                }
                for (p, t) in args.iter().zip(types) {
                    self.shape(p, Some(&self.decls.member_type(owner, t)))?;
                }
            }
            _ => return Err(invalid()),
        }
        Ok(())
    }

    fn record_shape(
        &self,
        name: Option<&str>,
        fields: &[FieldPat],
        span: Span,
        known: Option<&str>,
        concrete: bool,
        owner: Option<&TypeExpr>,
    ) -> Result<(), LangError> {
        if concrete && known.is_none() {
            return Err(LangError::refusal(
                "unknown-struct-pattern",
                span,
                "expected a record",
            ));
        }
        if let Some(n) = name.or(known) {
            let Some(fs) = self
                .decls
                .records
                .get(n)
                .filter(|_| !concrete || known == Some(n))
            else {
                return Err(LangError::refusal(
                    "unknown-struct-pattern",
                    span,
                    format!("invalid record pattern `{n}`"),
                ));
            };
            self.fields(fields, fs, owner, span)?;
        }
        Ok(())
    }

    fn tuple_shape(
        &self,
        a: &Pat,
        b: &Pat,
        span: Span,
        ty: Option<&TypeExpr>,
        concrete: bool,
    ) -> Result<(), LangError> {
        let mismatch = || {
            LangError::refusal(
                "tuple-arity-mismatch",
                span,
                "tuple pattern and scrutinee have different arities",
            )
        };
        if let Some(TypeExpr::Tuple(x, y, more)) = ty {
            if matches!(b, Pat::Tuple(_, _, end) if end.end == span.end) != *more {
                return Err(mismatch());
            }
            self.shape(a, Some(x))?;
            self.shape(b, Some(y))?;
        } else if concrete {
            return Err(mismatch());
        }
        Ok(())
    }

    fn check_head(pat: &Pat, ty: &TypeExpr) -> Result<(), LangError> {
        let (span, expected) = match pat {
            Pat::Bool(_, sp) if !matches!(ty, TypeExpr::Bool) => (*sp, "Bool"),
            Pat::Str(_, sp) if !matches!(ty, TypeExpr::Str) => (*sp, "Str"),
            Pat::Int(_, sp) | Pat::BigInt(_, sp)
                if !matches!(
                    ty,
                    TypeExpr::Int
                        | TypeExpr::U8
                        | TypeExpr::U16
                        | TypeExpr::U32
                        | TypeExpr::U64
                        | TypeExpr::I64
                        | TypeExpr::U256
                ) =>
            {
                (*sp, "integer")
            }
            Pat::Some(_, sp) | Pat::None(sp) if !matches!(ty, TypeExpr::Option(_)) => {
                (*sp, "Option")
            }
            Pat::Ok(_, sp) | Pat::Err(_, sp) if !matches!(ty, TypeExpr::Result(..)) => {
                (*sp, "Result")
            }
            Pat::ListSingle(_, sp) | Pat::ListEmpty(sp) | Pat::ListCons { span: sp, .. }
                if !matches!(ty, TypeExpr::List(_) | TypeExpr::Trace(_)) =>
            {
                (*sp, "List")
            }
            _ => return Ok(()),
        };
        Err(LangError::refusal(
            "invalid-ctor-pattern",
            span,
            format!("expected {expected}"),
        ))
    }

    fn shape(&self, pat: &Pat, ty: Option<&TypeExpr>) -> Result<(), LangError> {
        let known = match ty {
            Some(TypeExpr::Named(n, _)) if n == "#conflict" => Some(n.as_str()),
            Some(TypeExpr::Named(n, _))
                if self.decls.records.contains_key(n.as_str())
                    || self.decls.variants.contains_key(n.as_str()) =>
            {
                Some(n.as_str())
            }
            _ => None,
        };
        let concrete = known.is_some() || ty.is_some_and(|t| !matches!(t, TypeExpr::Named(..)));
        if concrete && let Some(t) = ty {
            Self::check_head(pat, t)?;
        }
        match pat {
            Pat::Tuple(a, b, sp) => self.tuple_shape(a, b, *sp, ty, concrete)?,
            Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
                let inner = match (pat, ty) {
                    (Pat::Some(..), Some(TypeExpr::Option(t)))
                    | (Pat::Ok(..), Some(TypeExpr::Result(t, _)))
                    | (Pat::Err(..), Some(TypeExpr::Result(_, t)))
                    | (Pat::ListSingle(..), Some(TypeExpr::List(t))) => Some(t.as_ref()),
                    _ => None,
                };
                self.shape(p, inner)?;
            }
            Pat::ListCons { head, tail, .. } => {
                let inner = if let Some(TypeExpr::List(t)) = ty {
                    Some(t.as_ref())
                } else {
                    None
                };
                self.shape(head, inner)?;
                self.shape(tail, ty)?;
            }
            Pat::Ctor {
                enum_name,
                variant,
                span,
                ..
            }
            | Pat::CtorStruct {
                enum_name,
                variant,
                span,
                ..
            } => {
                self.constructor(
                    pat,
                    enum_name,
                    variant,
                    span,
                    concrete && known != Some(enum_name.as_str()),
                    ty,
                )?;
            }
            Pat::Struct { name, fields, span } => {
                self.record_shape(name.as_deref(), fields, *span, known, concrete, ty)?;
            }
            Pat::At(_, p, _) => self.shape(p, ty)?,
            Pat::Or(a, b, _) => {
                self.shape(a, ty)?;
                self.shape(b, ty)?;
            }
            Pat::Int(..)
            | Pat::BigInt(..)
            | Pat::Bool(..)
            | Pat::Str(..)
            | Pat::Wild(_)
            | Pat::Var(..)
            | Pat::None(_)
            | Pat::ListEmpty(_)
            | Pat::Bits(..) => {}
        }
        Ok(())
    }

    fn pattern(&self, pat: &Pat) -> Result<Vec<String>, LangError> {
        let mut names = Vec::new();
        collect_binders(pat, &mut names, &mut false, &|p| {
            match p {
                Pat::Ctor {
                    enum_name, span, ..
                }
                | Pat::CtorStruct {
                    enum_name, span, ..
                }
                | Pat::Struct {
                    name: Some(enum_name),
                    span,
                    ..
                } => self.visible(enum_name, *span, &[Ns::Type, Ns::Machine])?,
                _ => {}
            }
            self.shape(p, None)
        })?;
        Ok(names)
    }

    fn bind(&mut self, pat: &Pat) -> Result<(), LangError> {
        self.bind_typed(pat, None)
    }

    fn bind_typed(&mut self, pat: &Pat, ty: Option<&TypeExpr>) -> Result<(), LangError> {
        self.locals.extend(self.pattern(pat)?);
        self.shape(pat, ty)?;
        self.decls.bind(pat, ty, &mut self.types);
        Ok(())
    }

    fn state_pat(&mut self, p: &StatePat, span: Span) -> Result<(), LangError> {
        match p {
            StatePat::Unit(_) => Ok(()),
            StatePat::Tuple(_, ps) => ps.iter().try_for_each(|pat| self.bind(pat)),
            StatePat::Struct(_, fields) => self.bind(&Pat::Struct {
                name: None,
                fields: fields.clone(),
                span,
            }),
        }
    }

    fn call_args(&self, op: &str, args: &[Expr]) -> Result<(), LangError> {
        for (i, arg) in args.iter().enumerate() {
            if let Expr::Lambda { params, body, .. } = arg {
                let types = self.decls.callback_types(op, args, i, &self.types);
                let mut scope = self.clone();
                for (j, p) in params.iter().enumerate() {
                    scope.bind_typed(p, types.get(j))?;
                }
                scope.expr(body)?;
            } else {
                self.expr(arg)?;
            }
        }
        Ok(())
    }

    fn arms(&self, pats: &[&Pat], span: Span, scrutinee: &Expr) -> Result<(), LangError> {
        let ty = self.inferred(scrutinee);
        for p in pats {
            self.pattern(p)?;
            if ty.is_some() {
                self.shape(p, ty.as_ref())?;
            }
        }
        let mut coverage = ty.unwrap_or_else(unknown_type);
        substitute(
            &mut coverage,
            &[String::new()],
            &[TypeExpr::Named("#conflict".into(), vec![])],
        );
        let rows = pats
            .iter()
            .copied()
            .filter(|p| self.shape(p, Some(&coverage)).is_ok())
            .collect::<Vec<_>>();
        let cov = analyze_pats(&rows, self.enums);
        if cov.exhaustive {
            return Ok(());
        }
        Err(LangError::refusal(
            "non-exhaustive-match",
            span,
            format!(
                "non-exhaustive `match`: pattern `{}` is not covered",
                cov.witness.unwrap_or_else(|| "_".to_owned())
            ),
        ))
    }

    fn opt(&self, e: Option<&Expr>) -> Result<(), LangError> {
        e.map_or(Ok(()), |e| self.expr(e))
    }

    fn all<'e>(&self, es: impl IntoIterator<Item = &'e Expr>) -> Result<(), LangError> {
        es.into_iter().try_for_each(|e| self.expr(e))
    }

    fn binds(&self, hbs: &[HookBind]) -> Result<(), LangError> {
        for hb in hbs {
            self.visible(&hb.hook, hb.span, &[Ns::Hook])?;
            self.all(&hb.args)?;
            self.expr(&hb.result)?;
        }
        Ok(())
    }

    fn state_expr(&self, se: &StateExpr) -> Result<(), LangError> {
        match se {
            StateExpr::Unit(_) => Ok(()),
            StateExpr::Tuple(_, es) => self.all(es),
            StateExpr::Struct(_, fs) => self.all(fs.iter().map(|(_, e)| e)),
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.expr(cond)?;
                self.state_expr(then_st)?;
                self.state_expr(else_st)
            }
            StateExpr::Match { scrutinee, arms } => {
                self.expr(scrutinee)?;
                let pats: Vec<&Pat> = arms.iter().map(|(p, _)| p).collect();
                self.arms(&pats, scrutinee.span(), scrutinee)?;
                for (p, st) in arms {
                    let mut arm = self.clone();
                    arm.bind_typed(p, self.inferred(scrutinee).as_ref())?;
                    arm.state_expr(st)?;
                }
                Ok(())
            }
        }
    }

    fn rule(&mut self, r: &RuleDecl) -> Result<(), LangError> {
        if let Some(ty) = &r.ret_ty {
            self.ty(ty, r.span)?;
        }
        for (name, ty) in r.input.iter().chain(&r.extra_inputs) {
            self.ty(ty, r.span)?;
            self.locals.insert(name.clone());
            self.types.insert(name.clone(), ty.clone());
        }
        if let Some(st) = &r.state_trans {
            self.state_pat(&st.from, st.span)?;
        }
        for d in &r.diffs {
            self.bind_typed(&d.pat, self.types.get(&d.tape).cloned().as_ref())?;
        }
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Let(p, e, _) => {
                    self.expr(e)?;
                    self.bind_typed(p, self.inferred(e).as_ref())?;
                }
                WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => {
                    self.expr(e)?;
                }
            }
        }
        for d in &r.diffs {
            self.opt(d.after.as_ref())?;
        }
        self.opt(r.ret_expr.as_ref())?;
        if let Some(st) = &r.state_trans {
            self.state_expr(&st.to)?;
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive traversal over every `Expr` variant without a wildcard arm"
    )]
    fn expr(&self, e: &Expr) -> Result<(), LangError> {
        match e {
            Expr::Match {
                scrutinee,
                arms,
                span,
            } => {
                self.expr(scrutinee)?;
                let pats: Vec<&Pat> = arms.iter().map(|(p, _)| p).collect();
                self.arms(&pats, *span, scrutinee)?;
                for (p, b) in arms {
                    let mut arm = self.clone();
                    arm.bind_typed(p, self.inferred(scrutinee).as_ref())?;
                    arm.expr(b)?;
                }
                Ok(())
            }
            Expr::Tuple(a, b, _)
            | Expr::Binary { lhs: a, rhs: b, .. }
            | Expr::ListCons {
                head: a, tail: b, ..
            } => {
                self.expr(a)?;
                self.expr(b)
            }
            Expr::Let {
                pat,
                ty,
                value,
                body,
                span,
            } => {
                if let Some(ty) = ty {
                    self.ty(ty, *span)?;
                }
                self.expr(value)?;
                let mut sub = self.clone();
                sub.bind_typed(pat, ty.as_deref().or(self.inferred(value).as_ref()))?;
                sub.expr(body)
            }
            Expr::IsPat { pat, expr, .. } => {
                self.pattern(pat)?;
                self.shape(pat, self.inferred(expr).as_ref())?;
                self.expr(expr)
            }
            Expr::Lambda { params, body, .. } => {
                let mut sub = self.clone();
                for p in params {
                    sub.bind(p)?;
                }
                sub.expr(body)
            }
            Expr::ListFold {
                list: a,
                init: b,
                body,
                acc_var,
                elem_var,
                ..
            } => {
                let mut sub = self.clone();
                sub.locals.extend([acc_var.clone(), elem_var.clone()]);
                sub.types.insert(
                    acc_var.clone(),
                    self.inferred(e).unwrap_or_else(unknown_type),
                );
                sub.types
                    .insert(elem_var.clone(), self.decls.element_type(a, &self.types));
                sub.expr(body)?;
                self.expr(a)?;
                self.expr(b)
            }
            Expr::Forall {
                var,
                list_id,
                pred,
                span,
            }
            | Expr::Exists {
                var,
                list_id,
                pred,
                span,
            } => {
                self.visible(list_id, *span, &[Ns::Const])?;
                let mut sub = self.clone();
                sub.locals.insert(var.clone());
                sub.expr(pred)
            }
            Expr::Some(a, _)
            | Expr::Ok(a, _)
            | Expr::Err(a, _)
            | Expr::Field { base: a, .. }
            | Expr::Try(a, _)
            | Expr::Unary { expr: a, .. }
            | Expr::Discard(a, _) => self.expr(a),
            Expr::If {
                cond: a,
                then_br: b,
                else_br: c,
                ..
            } => {
                self.expr(a)?;
                self.expr(b)?;
                self.expr(c)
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
                self.expr(trace)?;
                let mut sub = self.clone();
                sub.locals.extend([s1.clone(), mid.clone(), s2.clone()]);
                for c in clauses {
                    match c {
                        QueryClause::Requires(e, _) => sub.expr(e)?,
                        QueryClause::RequiresForall {
                            var,
                            list_id,
                            pred,
                            span,
                        } => {
                            sub.visible(list_id, *span, &[Ns::Const])?;
                            let mut inner = sub.clone();
                            inner.locals.insert(var.clone());
                            inner.expr(pred)?;
                        }
                        QueryClause::Let(p, e, _) => {
                            sub.expr(e)?;
                            sub.bind_typed(p, sub.inferred(e).as_ref())?;
                        }
                    }
                }
                sub.expr(then_br)?;
                self.expr(else_br)
            }
            Expr::MachineInit {
                fields,
                hook_binds,
                machine,
                span,
            } => {
                self.visible(machine, *span, &[Ns::Machine])?;
                self.all(fields.iter().map(|(_, v)| v))?;
                self.binds(hook_binds)
            }
            Expr::MachineRun {
                fields,
                handle_arms,
                hook_binds,
                machine,
                span,
            } => {
                self.visible(machine, *span, &[Ns::Machine])?;
                self.all(fields.iter().map(|(_, v)| v))?;
                for h in handle_arms {
                    let mut sub = self.clone();
                    sub.state_pat(&h.state_pat, h.span)?;
                    sub.expr(&h.arg)?;
                }
                self.binds(hook_binds)
            }
            Expr::QualCall { ns, op, args, span } => {
                self.visible(ns, *span, &[Ns::Type, Ns::Hook, Ns::Machine])?;
                self.call_args(op, args.as_deref().unwrap_or_default())
            }
            Expr::Call { callee, args, span } => {
                if self.in_compose && self.decls.queries.contains_key(callee.as_str()) {
                    return Err(LangError::refusal(
                        "query-in-where",
                        *span,
                        format!("cannot call query `{callee}` in compose"),
                    ));
                }
                let spaces: &[Ns] = if self.decls.functions.contains_key(callee.as_str()) {
                    &[Ns::Fn]
                } else if self.decls.queries.contains_key(callee.as_str()) {
                    &[Ns::Query]
                } else {
                    &[Ns::Fn, Ns::Law]
                };
                self.visible(callee, *span, spaces)?;
                self.all(args)
            }
            Expr::MethodCall { base, args, .. } => {
                self.expr(base)?;
                self.all(args)
            }
            Expr::HandleEffect {
                expr: inner,
                handlers,
                ..
            } => {
                self.expr(inner)?;
                for (_, h) in handlers {
                    self.expr(h)?;
                }
                Ok(())
            }
            Expr::CtorStruct {
                enum_name,
                fields,
                span,
                ..
            } => {
                self.visible(enum_name, *span, &[Ns::Type, Ns::Machine])?;
                self.all(fields.iter().map(|(_, v)| v))
            }
            Expr::StructLit {
                name,
                base,
                fields,
                span,
            } => {
                self.visible(name, *span, &[Ns::Type])?;
                self.opt(base.as_deref())?;
                self.all(fields.iter().map(|(_, v)| v))
            }
            Expr::List(es, _) => self.all(es),
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond)?;
                self.opt(rest.as_deref())
            }
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::BigInt(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::None(_) => Ok(()),
            Expr::Var(name, span) => self.visible(name, *span, &[Ns::Const]),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{EnumSigs, MatchCoverage, analyze_match};
    use crate::lang::ast::Expr;
    use crate::lang::parser::parse_program;

    fn coverage(src: &str) -> MatchCoverage {
        let prog = parse_program(src).expect("parse");
        let mut sigs = EnumSigs::new();
        let mut found = None;
        for item in &prog.items {
            match item {
                crate::lang::ast::TopItem::Enum(e) => {
                    sigs.insert(e.name.clone(), e.variants.iter().map(|v| v.name.clone()).collect());
                }
                crate::lang::ast::TopItem::Fn(f) => {
                    if let Expr::Match { arms, .. } = &f.body {
                        found = Some(arms.clone());
                    }
                }
                _ => {}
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
            ("fn f(p: (U8, U8)) -> Bool { match p { (x, x) => true } }", Some("(_, _)")),
            (
                "enum Color { Red, Green, Blue } fn f(c: Color) -> U8 { match c { Color::Red => 1, Color::Green => 2, Color::Purple => 3 } }",
                Some("Color::Blue"),
            ),
            ("fn f(b: Bool) -> U8 { match b { true => 1 } }", Some("false")),
            ("fn f(n: U8) -> U8 { match n { 0 => 1, 1 => 2 } }", Some("_")),
            ("fn f(xs: List<U8>) -> U8 { match xs { [] => 0, [h] => h } }", Some("[_, _, ..]")),
            (
                "fn f(r: Result<U8, U8>) -> U8 { match r { Result::Ok(v) | Result::Err(v) => v } }",
                None,
            ),
            (
                "enum Op { Push(U8), Pop, Dup(U8, U8) } fn f(o: Op) -> U8 { match o { Op::Push(0) | Op::Pop => 0, Op::Push(n) => n, Op::Dup(_, m) => m } }",
                None,
            ),
            ("fn f(t: (Bool, Bool)) -> U8 { match t { (true, true) => 3, (true, false) => 2, (false, true) => 1, (false, false) => 0 } }", None),
            ("fn f(xs: List<U8>) -> U8 { match xs { [] => 0, [h] => h, [h, _, ..] => h + 1 } }", None),
            ("struct P { x: U8, y: U8 } fn f(p: P) -> U8 { match p { P { x: 0, .. } => 0, P { x, y } => x + y } }", None),
            ("fn f(p: (U8, U8)) -> Bool { match p { (x, x) => true, _ => false } }", None),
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
