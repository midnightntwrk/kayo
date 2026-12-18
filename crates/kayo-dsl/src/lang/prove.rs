#![forbid(unsafe_code)]
//! Live Z3 SMT verification for `kayo-lang` specifications (`kayo dsl prove`).
//!
//! Discharges three classes of proof obligations against live `z3 -in -smt2`:
//! 1. **Pure equational `law`s** (`forall x: T, ... . P(x)`): proves universal validity (`unsat`
//!    on `¬P`) or returns a concrete Z3 counterexample model (`sat`).
//! 2. **1-step inductive machine laws** (`forall [s1, s2] in M::steps. P(s1, s2)`): verifies
//!    every rule transition of machine `M` (including tape patterns, automatic framing of
//!    untouched tapes, and `where` `requires`/`let` clauses), reporting `Proved` when all rules
//!    preserve `P` or `Refuted` naming the exact violating rule and counterexample state.
//! 3. **Rule guard disjointness & static checked-arithmetic bounds**: discharges syntactically
//!    unresolved overlapping rule pairs (`guard_a ∧ guard_b` `unsat`) and checks fixed-width
//!    checked arithmetic and divisor sites under rule/function `requires` preconditions.

use super::core_ir::CoreProgram;
use super::smt_ir::Law;
use super::span::LangError;
use serde::Serialize;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

/// Verdict for a single `law` obligation discharged by Z3.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LawProofStatus {
    /// Negation of the law is `unsat` — universally valid.
    Proved,
    /// Negation of the law is `sat` — concrete counterexample found.
    Refuted,
    /// Z3 returned `unknown` or the law uses constructs outside the SMT fragment.
    Unknown,
}

/// Proof result for one `law` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LawProofEntry {
    /// Law identifier.
    pub name: String,
    /// Prover status.
    pub status: LawProofStatus,
    /// Concrete counterexample or diagnostic note.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Z3 verdict for a syntactically unresolved pair of rules in the same machine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OverlapZ3Status {
    /// `guard_a ∧ guard_b` is `unsat` — Z3 proved the two rules are disjoint.
    Disjoint,
    /// `guard_a ∧ guard_b` is `sat` — concrete state where both rules can fire.
    Overlapping,
    /// Guards use constructs outside the SMT fragment or Z3 returned `unknown`.
    Unknown,
}

/// Z3 overlap-disjointness result for one rule pair.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OverlapProofEntry {
    /// Machine name.
    pub machine: String,
    /// First rule name.
    pub rule_a: String,
    /// Second rule name.
    pub rule_b: String,
    /// Disjointness verdict.
    pub status: OverlapZ3Status,
    /// Witness state or diagnostic note.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Advisory warning when Z3 finds a reachable overflow/underflow for a checked fixed-width op.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BoundsWarning {
    /// Location (`Machine::rule` or `fn name`).
    pub location: String,
    /// Human-readable operation description (e.g. `U64::Add`).
    pub op: String,
    /// Concrete Z3 counterexample model triggering overflow/underflow.
    pub counterexample: String,
}

/// Summary report from [`prove_core_laws_with_z3`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ProveReport {
    /// Total `law` declarations inspected.
    pub total: usize,
    /// Number of laws proved (`unsat` negation).
    pub proved: usize,
    /// Number of laws refuted with a concrete counterexample.
    pub refuted: usize,
    /// Number of laws outside the SMT fragment or `unknown`.
    pub unknown: usize,
    /// Per-law results.
    pub laws: Vec<LawProofEntry>,
    /// Z3 guard-disjointness checks for syntactically unresolved rule pairs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub overlaps: Vec<OverlapProofEntry>,
    /// Number of checked fixed-width arithmetic sites proven overflow-free by Z3.
    #[serde(default)]
    pub bounds_safe: usize,
    /// Checked fixed-width arithmetic sites where Z3 found a reachable overflow/underflow.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bounds_warnings: Vec<BoundsWarning>,
}

impl ProveReport {
    /// Returns `true` when zero laws were refuted.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.refuted == 0
    }

    /// Number of syntactically unresolved rule pairs proven disjoint by Z3.
    #[must_use]
    pub fn overlaps_proven_disjoint(&self) -> usize {
        self.overlaps
            .iter()
            .filter(|o| o.status == OverlapZ3Status::Disjoint)
            .count()
    }

    /// Render a concise human-readable proof summary.
    #[must_use]
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "dsl prove (Z3): {} laws ({} proved, {} refuted, {} unknown) | {} overlaps ({} z3-disjoint) | bounds ({} safe, {} possible-overflow)",
            self.total,
            self.proved,
            self.refuted,
            self.unknown,
            self.overlaps.len(),
            self.overlaps_proven_disjoint(),
            self.bounds_safe,
            self.bounds_warnings.len(),
        );
        for l in &self.laws {
            match &l.detail {
                Some(d) => {
                    let _ = writeln!(out, "  [law {:?}] {}: {d}", l.status, l.name);
                }
                None => {
                    let _ = writeln!(out, "  [law {:?}] {}", l.status, l.name);
                }
            }
        }
        for o in &self.overlaps {
            match &o.detail {
                Some(d) => {
                    let _ = writeln!(
                        out,
                        "  [overlap {:?}] {}: {} <-> {}: {d}",
                        o.status, o.machine, o.rule_a, o.rule_b
                    );
                }
                None => {
                    let _ = writeln!(
                        out,
                        "  [overlap {:?}] {}: {} <-> {}",
                        o.status, o.machine, o.rule_a, o.rule_b
                    );
                }
            }
        }
        for w in &self.bounds_warnings {
            let _ = writeln!(
                out,
                "  [bounds warn] {} ({}): {}",
                w.location, w.op, w.counterexample
            );
        }
        out
    }
}

/// Returns `true` when the `z3` solver binary is available on `PATH`.
#[must_use]
pub fn z3_available() -> bool {
    Command::new("z3")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Discharge every `law`, syntactically unresolved rule overlap, and checked-arithmetic
/// bounds obligation in `core` using live `z3`.
///
/// # Errors
///
/// Returns [`LangError`] if `z3` is not installed or fails to execute.
pub fn prove_core_laws_with_z3(core: &CoreProgram) -> Result<ProveReport, LangError> {
    if core.semantic_digest != core.smt.digest || core.compute_world1_digest() != core.smt.digest {
        return Err(LangError::Backend {
            backend: "z3-prove",
            detail: "unsealed program changed after type checking".into(),
        });
    }
    let mut report = ProveReport {
        total: core.smt.laws.len(),
        proved: 0,
        refuted: 0,
        unknown: 0,
        laws: vec![],
        overlaps: vec![],
        bounds_safe: 0,
        bounds_warnings: vec![],
    };
    for law in &core.smt.laws {
        let entry = discharge(law)?;
        match entry.status {
            LawProofStatus::Proved => report.proved += 1,
            LawProofStatus::Refuted => report.refuted += 1,
            LawProofStatus::Unknown => report.unknown += 1,
        }
        report.laws.push(entry);
    }
    for pair in &core.smt.pairs {
        let (status, detail) = if let Some(query) = &pair.query {
            match run_z3(&query.script())? {
                Z3Outcome::Unsat => (
                    OverlapZ3Status::Disjoint,
                    "Z3 proved guards mutually unsatisfiable".into(),
                ),
                Z3Outcome::Sat(_) if pair.abstracted => (
                    OverlapZ3Status::Unknown,
                    "inconclusive pure-function UF model".into(),
                ),
                Z3Outcome::Sat(model) => (
                    OverlapZ3Status::Overlapping,
                    format!("overlap witness: {model}"),
                ),
                Z3Outcome::Unknown(msg) => (OverlapZ3Status::Unknown, msg),
            }
        } else {
            (OverlapZ3Status::Unknown, "rule outside SMT fragment".into())
        };
        report.overlaps.push(OverlapProofEntry {
            machine: pair.machine.clone(),
            rule_a: pair.a.clone(),
            rule_b: pair.b.clone(),
            status,
            detail: Some(detail),
        });
    }
    for (location, query) in &core.smt.bounds {
        for (op, smt) in query.bounds() {
            match run_z3(&smt)? {
                Z3Outcome::Unsat => report.bounds_safe += 1,
                Z3Outcome::Sat(counterexample) => report.bounds_warnings.push(BoundsWarning {
                    location: location.clone(),
                    op,
                    counterexample,
                }),
                Z3Outcome::Unknown(_) => {}
            }
        }
    }
    Ok(report)
}

fn discharge(law: &Law) -> Result<LawProofEntry, LangError> {
    let entry = |status, detail| {
        Ok(LawProofEntry {
            name: law.name.clone(),
            status,
            detail,
        })
    };
    let Some(cases) = &law.cases else {
        return entry(
            LawProofStatus::Unknown,
            Some("outside typed SMT fragment".into()),
        );
    };
    for (name, query) in cases {
        if let Some(check) = query.intermediate_safety()
            && !matches!(run_z3(&check)?, Z3Outcome::Unsat)
        {
            return entry(
                LawProofStatus::Unknown,
                Some(format!("{name} may refuse before writing its result")),
            );
        }
        match run_z3(&query.script())? {
            Z3Outcome::Unsat => {}
            Z3Outcome::Sat(model) => {
                return entry(
                    LawProofStatus::Refuted,
                    Some(format!("{name} counterexample: {model}")),
                );
            }
            Z3Outcome::Unknown(msg) => return entry(LawProofStatus::Unknown, Some(msg)),
        }
    }
    entry(LawProofStatus::Proved, None)
}

enum Z3Outcome {
    Unsat,
    Sat(String),
    Unknown(String),
}

fn run_z3(smt: &str) -> Result<Z3Outcome, LangError> {
    let mut child = Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| LangError::Backend {
            backend: "z3-prove",
            detail: format!("failed to spawn `z3`: {e}"),
        })?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(format!("{smt}(check-sat)\n(get-model)\n").as_bytes())
            .map_err(|e| LangError::Backend {
                backend: "z3-prove",
                detail: e.to_string(),
            })?;
    }
    let output = child.wait_with_output().map_err(|e| LangError::Backend {
        backend: "z3-prove",
        detail: e.to_string(),
    })?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let first_line = stdout.lines().next().unwrap_or("").trim();
    match first_line {
        "unsat" => Ok(Z3Outcome::Unsat),
        "sat" => {
            let model: String = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
            Ok(Z3Outcome::Sat(model.trim().to_owned()))
        }
        other => Ok(Z3Outcome::Unknown(other.to_owned())),
    }
}

#[cfg(test)]
mod tests {
    use super::{LawProofStatus, prove_core_laws_with_z3, z3_available};
    use crate::lang::elaborate_spec;

    fn law_status(src: &str) -> LawProofStatus {
        let core = elaborate_spec(src).expect("elaborate law fixture");
        let report = prove_core_laws_with_z3(&core).expect("run z3");
        report.laws[0].status.clone()
    }

    #[test]
    fn division_and_remainder_are_checked_euclidean() {
        if !z3_available() {
            return;
        }
        assert_eq!(
            law_status("law rem_nonneg: forall n: Int . n % 256 >= 0;"),
            LawProofStatus::Proved,
            "Euclidean remainder is always non-negative for non-zero divisor"
        );
        assert_eq!(
            law_status(
                "law rem_trunc_sign: forall n: Int . (n < 0) ==> (Int::trunc_rem(n, 2) <= 0);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_euclid_neg: forall n: Int . (n < 0 && n >= 0 - 4) ==> (n / 4 == 0 - 1);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_trunc: forall n: Int . (n < 0 && n > 0 - 4) ==> (Int::trunc_div(n, 4) == 0);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_rem: forall a: Int, b: Int . (b != 0) ==> ((b * (a / b)) + (a % b) == a);"
            ),
            LawProofStatus::Proved,
            "Euclidean reconstruction holds for every nonzero divisor"
        );
        assert_eq!(
            law_status(
                "law div_rem_safe: forall a: Int, b: Int . (b > 0 && a >= 0) ==> ((b * (a / b)) + (a % b) == a);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_rem_signed: forall a: Int, b: Int . (a >= 0 - 1000 && a <= 1000 && b != 0 && b >= 0 - 1000 && b <= 1000) ==> ((b * (a / b)) + (a % b) == a && (a % b) >= 0);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status("law div_zero_refuted: forall a: Int . (a / 0 == 0);"),
            LawProofStatus::Refuted,
            "division by zero is undefined/refused"
        );
        assert_eq!(
            law_status("law rem_zero_refuted: forall a: Int . (a % 0 == a);"),
            LawProofStatus::Refuted,
            "remainder by zero is undefined/refused"
        );
        assert_eq!(
            law_status(
                "law euclidean_product_unbounded: forall a: Int, b: Int . (b > 0) ==> ((b * (a / b)) + (a % b) == a);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law trunc_reconstruct: forall a: Int, b: Int . (b > 0) ==> ((b * Int::trunc_div(a,b)) + Int::trunc_rem(a,b) == a);"
            ),
            LawProofStatus::Proved
        );
        let core = elaborate_spec(
            "fn bad_div(a: U8, b: U8) -> U8 { a / b }\n\
             fn guarded_div(a: U8, b: U8) -> U8 { if b == 0 { 0 } else { a / b } }\n\
             fn req_div(a: U64, b: U64) -> U64 requires b > 0 { a / b }\n\
             fn bad_i64_div(a: I64, b: I64) -> I64 requires b != 0 { a / b }",
        )
        .expect("elaborate bounds fixtures");
        let report = prove_core_laws_with_z3(&core).expect("run z3 bounds");
        let warned: Vec<&str> = report
            .bounds_warnings
            .iter()
            .map(|w| w.location.as_str())
            .collect();
        assert!(warned.contains(&"fn bad_div"), "warned={warned:?}");
        assert!(warned.contains(&"fn bad_i64_div"), "warned={warned:?}");
        assert!(!warned.contains(&"fn guarded_div"), "warned={warned:?}");
        assert!(!warned.contains(&"fn req_div"), "warned={warned:?}");
    }
}
