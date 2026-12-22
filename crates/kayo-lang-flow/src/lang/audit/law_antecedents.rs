#![forbid(unsafe_code)]
//! World-2 implication-law non-vacuity (`law_antecedent::<law_name>`) evaluation and 4-bucket
//! accounting across all Z3 verdict states (`proved`, `refuted`, `unknown`, `tool-error`,
//! `--no-prove`, or unavailable Z3).

use std::collections::BTreeSet;

/// Structured evaluation of World-2 implication-law antecedent obligations
/// (`law_antecedent::<law_name>`) across all Z3 states (`proved`, `refuted`, `unknown`,
/// `tool-error`, `--no-prove`, or `!z3_available`).
#[derive(Default)]
pub(super) struct LawAntecedentEval {
    /// All structurally eligible implication laws (independent of Z3 availability/verdict).
    pub(super) eligible: BTreeSet<String>,
    /// Eligible laws whose antecedent dynamic target(s) were hit by a `Holds` corpus case.
    pub(super) hits: BTreeSet<String>,
    /// Eligible laws Z3 verified as `proved` (non-vacuous).
    pub(super) proved: BTreeSet<String>,
    /// Eligible laws Z3 refuted (already failed by soundness).
    pub(super) refuted: BTreeSet<String>,
}

impl LawAntecedentEval {
    pub(super) fn active_obligations(&self) -> impl Iterator<Item = &String> {
        self.eligible.iter()
    }

    pub(super) fn active_hits(&self) -> impl Iterator<Item = &String> {
        self.proved.iter().filter(|id| self.hits.contains(*id))
    }

    /// Returns every eligible, unwaived implication law whose antecedent satisfiability Z3 did
    /// not verify (`!proved && !refuted`), regardless of dynamic `hits` (since `fn_hits` alone
    /// cannot witness joint antecedent satisfiability).
    pub(super) fn unverified_for_strict(&self, waived: &BTreeSet<String>) -> Vec<String> {
        self.eligible
            .iter()
            .filter(|id| {
                !waived.contains(*id) && !self.proved.contains(*id) && !self.refuted.contains(*id)
            })
            .cloned()
            .collect()
    }

    /// `Q1` non-vacuity evidence: the Z3 law verdicts, every unverified antecedent obligation
    /// ([`Self::unverified_for_strict`]), and the committed-rule execution witnesses of `rich`.
    pub(super) fn to_non_vacuity_evidence(
        &self,
        waived: &BTreeSet<String>,
        z3_laws: &[super::ProofLawRow],
        rich: &crate::lang::coverage::RichCaseCoverage,
    ) -> kayo_lang_verify::lang::funnel_v2::NonVacuityEvidence {
        use crate::lang::ide::{LawProofEntry, LawProofStatus};
        let z3_laws = z3_laws
            .iter()
            .map(|row| LawProofEntry {
                name: row.law_name.clone(),
                status: match row.status.as_str() {
                    "proved" => LawProofStatus::Proved,
                    "refuted" => LawProofStatus::Refuted,
                    "tool-error" => LawProofStatus::ToolError,
                    _ => LawProofStatus::Unknown,
                },
                detail: (!row.detail.is_empty()).then(|| row.detail.clone()),
            })
            .collect();
        kayo_lang_verify::lang::funnel_v2::NonVacuityEvidence {
            z3_laws,
            unverified_antecedents: self.unverified_for_strict(waived),
            rule_fired: rich.rule_fired.clone(),
        }
    }
}

/// Evaluates World-2 implication-law non-vacuity (`law_antecedent::<law_name>`) obligations:
/// structurally eligible implication laws (`==>`) with World-1 dynamic targets, crossed against
/// Z3 proof verdicts and dynamic corpus hits.
#[expect(
    clippy::too_many_lines,
    reason = "peels implication antecedents across Let/Implies/And/If and filters to World-1 coverage targets"
)]
pub(super) fn evaluate_law_antecedent_obligations(
    core: &crate::lang::core_ir::CoreProgram,
    rich: &crate::lang::coverage::RichCaseCoverage,
    z3_laws: &[super::ProofLawRow],
    z3_checked: bool,
) -> LawAntecedentEval {
    use crate::lang::ast::BinOp;
    use crate::lang::core_ir::{CalleeTarget, Expr, LawBody};

    fn collect_antecedents<'a>(
        e: &'a Expr,
        let_vals: &mut Vec<&'a Expr>,
        out: &mut Vec<&'a Expr>,
    ) -> bool {
        match e {
            Expr::Let { value, body, .. } => {
                if collect_antecedents(body, let_vals, out) {
                    let_vals.push(value);
                    true
                } else {
                    false
                }
            }
            Expr::Binary {
                op: BinOp::Implies,
                lhs,
                rhs,
                ..
            } => {
                out.push(lhs);
                let _ = collect_antecedents(rhs, let_vals, out);
                true
            }
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => {
                let saved_let = let_vals.len();
                let saved_out = out.len();
                let left_guarded = collect_antecedents(lhs, let_vals, out);
                let right_guarded = collect_antecedents(rhs, let_vals, out);
                if left_guarded && right_guarded {
                    true
                } else {
                    let_vals.truncate(saved_let);
                    out.truncate(saved_out);
                    false
                }
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                let saved_let = let_vals.len();
                let saved_out = out.len();
                let then_guarded = collect_antecedents(then_br, let_vals, out);
                let else_guarded = collect_antecedents(else_br, let_vals, out);
                if then_guarded && else_guarded {
                    let_vals.push(cond);
                    true
                } else {
                    let_vals.truncate(saved_let);
                    out.truncate(saved_out);
                    false
                }
            }
            _ => false,
        }
    }

    fn collect_fn_calls(e: &Expr, cov_fns: &BTreeSet<&str>, out: &mut BTreeSet<String>) {
        match e {
            Expr::Call {
                target: CalleeTarget::Fn(_),
                callee,
                ..
            } => {
                if cov_fns.contains(callee.as_str()) {
                    out.insert(callee.clone());
                }
            }
            Expr::Call {
                target: CalleeTarget::Mapping { mapping, dir },
                ..
            } => {
                let name = format!("{mapping}{}", dir.suffix());
                if cov_fns.contains(name.as_str()) {
                    out.insert(name);
                }
            }
            _ => {}
        }
        crate::lang::core_ir::for_each_child(e, &mut |child| collect_fn_calls(child, cov_fns, out));
    }

    let cov_fns: BTreeSet<&str> = core
        .fns
        .iter()
        .filter(|f| f.origin != crate::lang::core_ir::FnOrigin::Synthesized)
        .map(|f| f.name.as_str())
        .collect();

    let mut out = LawAntecedentEval::default();
    for law in &core.laws {
        let body_expr = match &law.body {
            LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } | LawBody::Steps { body: e, .. } => {
                e
            }
            LawBody::Runs { .. } => continue,
        };
        let mut let_vals = Vec::new();
        let mut ants = Vec::new();
        collect_antecedents(body_expr, &mut let_vals, &mut ants);
        if ants.is_empty() {
            continue;
        }
        let mut fns = BTreeSet::new();
        for a in ants.iter().chain(&let_vals) {
            collect_fn_calls(a, &cov_fns, &mut fns);
        }
        if matches!(&law.body, LawBody::Expr(_) | LawBody::ForallVal { .. }) && fns.is_empty() {
            continue;
        }

        let oid = format!("law_antecedent::{}", law.name);
        out.eligible.insert(oid.clone());

        if z3_checked
            && let Some(z3_row) = z3_laws.iter().find(|r| r.law_name == law.name)
        {
            match z3_row.status.as_str() {
                "proved" => {
                    out.proved.insert(oid.clone());
                }
                "refuted" => {
                    out.refuted.insert(oid.clone());
                }
                _ => {}
            }
        }

        let covered = match &law.body {
            LawBody::Expr(_) | LawBody::ForallVal { .. } => fns
                .iter()
                .all(|fname| rich.fn_hits.get(fname).copied().unwrap_or(0) > 0),
            // `LawBody::Steps` antecedents are state-pair predicates (`s1.tapes.x > ...`);
            // firing an arbitrary rule of `machine` does not prove the antecedent was ever true.
            LawBody::Steps { .. } | LawBody::Runs { .. } => false,
        };
        if covered {
            out.hits.insert(oid);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps_law_antecedent_not_auto_credited_from_rule_fired() {
        let src = r"
machine M {
    tapes { x: Int }
    rule inc { x: v => v + 1, }
}
law big_step: forall [s1, s2] in M::steps . { (s1.tapes.x > 1000000) ==> (s2.tapes.x > 1000000) };
";
        let core = kayo_lang_eval::lang::elaborate_spec(src).expect("elaborate");
        let mut rich = kayo_lang_eval::lang::coverage::RichCaseCoverage::default();
        rich.rule_fired.insert("M::inc".to_owned(), 1);
        let eval = evaluate_law_antecedent_obligations(&core, &rich, &[], false);
        assert!(
            eval.eligible.contains("law_antecedent::big_step")
                && !eval.hits.contains("law_antecedent::big_step"),
            "LawBody::Steps implication must stay eligible and NOT auto-credit from rule_fired: eligible={:?}, hits={:?}",
            eval.eligible,
            eval.hits
        );
    }
}
