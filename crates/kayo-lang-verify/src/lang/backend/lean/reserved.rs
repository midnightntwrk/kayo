#![forbid(unsafe_code)]
//! Refusal of user binders whose spelling the emitted Lean already uses.
//!
//! The emitted code binds temporaries such as `__k_a_0` and names Lean and Kayo prelude
//! declarations unqualified. A user binder with one of those spellings would capture, or be
//! captured by, the emitted name, so the definition would elaborate to another function.

use crate::lang::core_ir::{
    BitField, CoreGenericParam, CoreProgram, Expr, FieldPat, LawBody, LawDecl, Param, Pat,
    QueryClause, RuleDecl, StatePat, WhereClause, for_each_child,
};
use crate::lang::span::LangError;

/// Lean declarations that the emitted code names unqualified.
const LEAN_NAMES: &[&str] = &[
    "Array",
    "BitVec",
    "Bool",
    "ByteArray",
    "Char",
    "Empty",
    "Except",
    "Fin",
    "Float",
    "IO",
    "Id",
    "Int",
    "List",
    "Nat",
    "Option",
    "Ordering",
    "Std",
    "String",
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "Unit",
    "bind",
    "compare",
    "decide",
    "ite",
    "pure",
    "rfl",
];

/// Local binders that the emitted code introduces with a fixed spelling.
const EMITTED_LOCALS: &[&str] = &[
    "__c", "__dec", "__f", "__g", "__h", "__k", "__lt", "__ok", "__out", "__prev", "__r", "__raw",
    "__req", "__st", "__v", "__wf", "__why",
];

/// Whether the emitted code generates the spelling `name`.
///
/// The front end synthesizes binders `__{stem}_{n}`, `__bits` and `__inst` that avoid the user
/// spellings in scope, and the rule lowering chooses a `__kayo_arg_` prefix that no binder of the
/// rule has, so those spellings are not reserved.
fn emitted(name: &str) -> bool {
    let numbered_wf = name
        .strip_prefix("__wf")
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
    name.starts_with("__k_")
        || (name.starts_with("__kayo") && !name.starts_with("__kayo_arg"))
        || EMITTED_LOCALS.contains(&name)
        || numbered_wf
}

/// Why the emitted Lean reserves the spelling `name`, if it does.
fn reserved(name: &str) -> Option<&'static str> {
    let prelude = name.starts_with("Kayo")
        || name
            .strip_prefix("kayo")
            .and_then(|rest| rest.chars().next())
            .is_some_and(char::is_uppercase);
    if emitted(name) {
        Some("is a spelling of generated Lean names")
    } else if prelude {
        Some("has the prefix of the Kayo Lean prelude")
    } else if LEAN_NAMES.contains(&name) {
        Some("is a Lean name that the emitted code uses")
    } else {
        None
    }
}

/// First reserved binder or variable reference of one declaration.
#[derive(Default)]
struct Scan {
    hit: Option<(String, &'static str)>,
    /// Depth of enclosing `match` arms whose pattern binds `"rfl"`, which `expr.rs`
    /// alpha-renames via `LEAN_PATTERN_NAMES` so it never shadows Lean's `rfl`. A read of `"rfl"`
    /// in such an arm is the renamed binder.
    pat_rfl_depth: usize,
    /// Set in the pattern of a `match` arm, the only binder that `expr.rs` renames.
    in_arm_pat: bool,
}

fn pat_binds_rfl(pat: &Pat) -> bool {
    match pat {
        Pat::Bind(v) => v.as_str() == "rfl",
        Pat::At(v, p) => v.as_str() == "rfl" || pat_binds_rfl(p),
        Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
            pat_binds_rfl(a) || pat_binds_rfl(b)
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => pat_binds_rfl(p),
        Pat::Ctor { args, .. } => args.iter().any(pat_binds_rfl),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => fields.iter().any(|f| {
            match f {
                FieldPat::Named(_, p) => pat_binds_rfl(p),
                FieldPat::Shorthand(v) => v.as_str() == "rfl",
                FieldPat::Rest => false,
            }
        }),
        Pat::Bits(bits) => bits
            .iter()
            .any(|b| matches!(b, BitField::Var { name, .. } if name.as_str() == "rfl")),
        Pat::EqVar(_)
        | Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(..)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => false,
    }
}

impl Scan {
    /// A binder, or a name that no enclosing pattern can bind.
    fn name(&mut self, name: &str) {
        if name == "rfl" && self.in_arm_pat {
            return;
        }
        if self.hit.is_none()
            && let Some(why) = reserved(name)
        {
            self.hit = Some((name.to_owned(), why));
        }
    }

    /// A reference to a variable in scope.
    fn read(&mut self, name: &str) {
        if name != "rfl" || self.pat_rfl_depth == 0 {
            self.name(name);
        }
    }

    fn generics(&mut self, params: &[CoreGenericParam]) {
        for p in params {
            self.name(p.name());
        }
    }

    fn params(&mut self, params: &[Param]) {
        for p in params {
            self.name(&p.name);
        }
    }

    fn fields(&mut self, fields: &[FieldPat]) {
        for field in fields {
            match field {
                FieldPat::Named(_, p) => self.pat(p),
                FieldPat::Shorthand(v) => self.name(v),
                FieldPat::Rest => {}
            }
        }
    }

    fn pat(&mut self, pat: &Pat) {
        match pat {
            Pat::Bind(v) => self.name(v),
            Pat::EqVar(v) => self.read(v),
            Pat::At(v, p) => {
                self.name(v);
                self.pat(p);
            }
            Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
                self.pat(a);
                self.pat(b);
            }
            Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => self.pat(p),
            Pat::Ctor { args, .. } => {
                for p in args {
                    self.pat(p);
                }
            }
            Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => self.fields(fields),
            Pat::Bits(bits) => {
                for bit in bits {
                    if let BitField::Var { name, .. } = bit {
                        self.name(name);
                    }
                }
            }
            Pat::Wild
            | Pat::Int(_)
            | Pat::BigZ(_)
            | Pat::U256(_)
            | Pat::Float(..)
            | Pat::Bool(_)
            | Pat::Str(_)
            | Pat::None
            | Pat::ListEmpty => {}
        }
    }

    fn state_pat(&mut self, pat: &StatePat) {
        match pat {
            StatePat::Unit(_) => {}
            StatePat::Tuple(_, pats) => {
                for p in pats {
                    self.pat(p);
                }
            }
            StatePat::Struct(_, fields) => self.fields(fields),
        }
    }

    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Var(v, _) => self.read(v),
            Expr::ConstParam { name, .. } => self.name(name),
            Expr::Quantifier { var, list_id, .. } => {
                self.name(var);
                self.read(list_id);
            }
            Expr::ListFold {
                acc_var, elem_var, ..
            } => {
                self.name(acc_var);
                self.name(elem_var);
            }
            Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => self.pat(pat),
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for (pat, body) in arms {
                    let binds = usize::from(pat_binds_rfl(pat));
                    self.in_arm_pat = true;
                    self.pat(pat);
                    self.in_arm_pat = false;
                    self.pat_rfl_depth += binds;
                    self.expr(body);
                    self.pat_rfl_depth -= binds;
                }
                return;
            }
            Expr::TemporalMatch {
                s1,
                mid,
                s2,
                clauses,
                ..
            } => {
                for v in [s1, mid, s2] {
                    self.name(v);
                }
                for clause in clauses {
                    match clause {
                        QueryClause::Requires(_) => {}
                        QueryClause::RequiresForall { var, list_id, .. } => {
                            self.name(var);
                            self.read(list_id);
                        }
                        QueryClause::Let(pat, _) => self.pat(pat),
                    }
                }
            }
            Expr::MachineRun { handle_arms, .. } => {
                for arm in handle_arms {
                    self.state_pat(&arm.state_pat);
                }
            }
            _ => {}
        }
        for_each_child(e, &mut |child| self.expr(child));
    }

    fn rule(&mut self, rule: &RuleDecl) {
        for name in rule.inputs.keys() {
            self.name(name);
        }
        for (name, _) in rule.input.iter().chain(&rule.extra_inputs) {
            self.name(name);
        }
        if let Some(trans) = &rule.state_trans {
            self.state_pat(&trans.from);
        }
        for diff in &rule.diffs {
            self.pat(&diff.pat);
        }
        for clause in &rule.where_clauses {
            if let WhereClause::Let(pat, _) = clause {
                self.pat(pat);
            }
        }
        rule.for_each_expr(|e| self.expr(e));
    }

    fn law(&mut self, law: &LawDecl) {
        for name in law.inputs.keys() {
            self.name(name);
        }
        match &law.body {
            LawBody::Expr(body) => self.expr(body),
            LawBody::ForallVal { params, body } => {
                self.params(params);
                self.expr(body);
            }
            LawBody::Steps { s1, s2, body, .. } => {
                self.name(s1);
                self.name(s2);
                self.expr(body);
            }
            LawBody::Runs {
                first,
                mid,
                last,
                body,
                ..
            } => {
                for name in [Some(first), mid.as_ref(), Some(last)].into_iter().flatten() {
                    self.name(name);
                }
                self.expr(body);
            }
        }
    }

    /// Refusal of the reserved name found in the declaration `owner`, if one was found.
    fn finish(&mut self, owner: impl FnOnce() -> String) -> Result<(), LangError> {
        let Some((name, why)) = self.hit.take() else {
            return Ok(());
        };
        Err(LangError::Backend {
            backend: "lean",
            detail: format!(
                "reserved-identifier: `{name}` in {} {why}, so Lean does not lower it; rename it",
                owner()
            ),
        })
    }
}

/// Refuses a program that binds or reads a variable or generic parameter whose spelling the
/// emitted Lean reserves.
///
/// # Errors
/// Returns [`LangError::Backend`] naming the first such identifier and its declaration.
pub(super) fn refuse_reserved_binders(core: &CoreProgram) -> Result<(), LangError> {
    let mut scan = Scan::default();
    for s in &core.structs {
        scan.generics(&s.generic_params);
        scan.finish(|| format!("struct `{}`", s.name))?;
    }
    for e in &core.enums {
        scan.generics(&e.generic_params);
        scan.finish(|| format!("enum `{}`", e.name))?;
    }
    for iface in core.hooks.iter().chain(&core.abis) {
        scan.generics(&iface.generic_params);
        for f in &iface.fns {
            scan.params(&f.params);
        }
        for r in &iface.rules {
            scan.params(&r.params);
        }
        for law in &iface.laws {
            scan.law(law);
        }
        scan.finish(|| format!("interface `{}`", iface.name))?;
    }
    for f in core.fns.iter().filter(|f| !super::is_synthesized_tool_fn(f)) {
        scan.generics(&f.generic_params);
        scan.params(&f.params);
        for e in f.requires.iter().chain(&f.decreases) {
            scan.expr(e);
        }
        scan.expr(&f.body);
        scan.finish(|| format!("fn `{}`", f.name))?;
    }
    for m in &core.machines {
        scan.generics(&m.generic_params);
        for rule in &m.rules {
            scan.rule(rule);
            scan.finish(|| format!("rule `{}` of machine `{}`", rule.name, m.name))?;
        }
    }
    let laws = core
        .laws
        .iter()
        .chain(core.law_groups.iter().flat_map(|g| &g.laws));
    for law in laws {
        scan.law(law);
        scan.finish(|| format!("law `{}`", law.name))?;
    }
    for r in &core.refinements {
        scan.generics(&r.generic_params);
        scan.finish(|| format!("refinement `{}`", r.name))?;
    }
    for q in &core.queries {
        scan.params(&q.params);
        scan.expr(&q.body);
        scan.finish(|| format!("query `{}`", q.name))?;
    }
    for mapping in &core.mappings {
        for arm in &mapping.arms {
            scan.pat(&arm.lhs);
            scan.pat(&arm.rhs);
        }
        scan.finish(|| format!("mapping `{}`", mapping.name))?;
    }
    for t in &core.tests {
        scan.expr(&t.body);
        scan.finish(|| format!("test `{}`", t.name))?;
    }
    core.for_each_expr(|e| scan.expr(e));
    scan.finish(|| "an expression".to_owned())
}

#[cfg(test)]
mod tests {
    use super::refuse_reserved_binders;

    /// The refusal of `source`, if it has a reserved binder.
    fn refusal(source: &str) -> Option<String> {
        let core = crate::lang::elaborate_spec(source).expect("elaborates");
        refuse_reserved_binders(&core).err().map(|e| e.to_string())
    }

    #[test]
    fn an_arm_binds_rfl_and_its_body_only_reads_it() {
        let arm = |body: &str| {
            format!(
                "fn f(x: Option<U8>, xs: List<U8>) -> U8 {{ match x {{ Option::Some(rfl) => {body}, Option::None => 0 }} }}\n"
            )
        };
        for body in [
            "rfl",
            "rfl + 1",
            "{ let y = rfl; y }",
            "List::fold(xs, rfl, |a, e| a + rfl)",
            "match x { Option::Some(rfl) => rfl, Option::None => rfl }",
        ] {
            assert_eq!(refusal(&arm(body)), None, "{body}");
        }
        for body in [
            "{ let rfl = 1; rfl }",
            "{ let rfl = 1; 2 }",
            "{ let (rfl, y) = (1, 2); y }",
            "List::fold(xs, 0, |rfl, e| e)",
            "List::fold(xs, 0, |a, rfl| a)",
            "match x { Option::Some(y) => { let rfl = y; rfl }, Option::None => rfl }",
        ] {
            let detail = refusal(&arm(body)).unwrap_or_else(|| panic!("{body} is accepted"));
            assert!(detail.contains("reserved-identifier: `rfl` in fn `f` "), "{body}: {detail}");
        }
        let after = "fn f(x: Option<U8>, rfl: U8) -> U8 { match x { Option::Some(y) => y, Option::None => rfl } }\n";
        assert!(refusal(after).is_some());
        let quantified = "query q(xs: List<U8>, x: Option<U8>) -> Bool { match x { Option::Some(rfl) => (forall rfl in xs . rfl == 1), Option::None => true } }\n";
        assert!(refusal(quantified).is_some());
    }
}
