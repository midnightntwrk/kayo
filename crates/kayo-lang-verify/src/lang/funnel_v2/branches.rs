//! Branch universe of a Z3-profile [`CoreProgram::slice`] and the Stage 5 `kayo-fuzz`
//! handoff of uncovered branches with their path conditions.
//!
//! Every branch ID is the canonical [`ObligationId`](crate::lang::coverage::ObligationId) string
//! that [`branch_records`] assigns.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use super::smt::{Encoder, SatAnswer, check_sat, query_digest};
use crate::lang::core_ir::{CoreProgram, CoreTy, DeclKey, Pat};
pub use crate::lang::coverage::{BranchKind, BranchRecord, PathFact};
use crate::lang::coverage::{RichCaseCoverage, branch_records};
use crate::lang::slice::SliceProfile;

const DEAD_BRANCH_CONTEXT: &str = "kayo/v2/Q4DeadBranchQuery/1";

/// Every branch of a slice, sorted by ID.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct BranchUniverse {
    /// Slice roots (`"<namespace>:<name>"`), empty for the whole program.
    pub roots: Vec<String>,
    /// Semantic digest of the sliced program.
    pub digest: String,
    /// Branches.
    pub branches: Vec<BranchRecord>,
}

fn root_label(k: &DeclKey) -> String {
    format!("{:?}:{}", k.0, k.1)
}

/// Unified branch universe of `core` sliced to `roots` under [`SliceProfile::Z3`]
/// (the whole program when `roots` is empty).
#[must_use]
pub fn branch_universe(core: &CoreProgram, roots: &[DeclKey]) -> BranchUniverse {
    let sliced;
    let program = if roots.is_empty() {
        core
    } else {
        sliced = core.slice(roots, SliceProfile::Z3);
        &sliced
    };
    BranchUniverse {
        roots: roots.iter().map(root_label).collect(),
        digest: program.semantic_digest.clone(),
        branches: branch_records(program),
    }
}

/// Branch IDs of `universe` witnessed by `rich`.
#[must_use]
pub fn hits_from_rich_coverage(
    universe: &BranchUniverse,
    rich: &RichCaseCoverage,
) -> BTreeSet<String> {
    let hits = rich.hit_branch_ids();
    universe
        .branches
        .iter()
        .filter(|b| hits.contains(&b.id))
        .map(|b| b.id.clone())
        .collect()
}

/// Explicit `trust-ledger.toml` waiver of one branch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Waiver {
    /// Waived branch ID.
    pub branch: String,
    /// Accountable owner.
    pub owner: String,
    /// Expiry date (`YYYY-MM-DD`, inclusive).
    pub expiry: String,
    /// Justification.
    pub reason: String,
}

/// Whether `s` is a valid proleptic Gregorian `YYYY-MM-DD` date.
#[must_use]
pub fn iso_date(s: &str) -> bool {
    let b = s.as_bytes();
    if !(b.len() == 10
        && b[4] == b'-'
        && b[7] == b'-'
        && b.iter()
            .enumerate()
            .all(|(i, c)| i == 4 || i == 7 || c.is_ascii_digit()))
    {
        return false;
    }
    let num = |r: std::ops::Range<usize>| s[r].parse::<u32>().ok();
    let (Some(year), Some(month), Some(day)) = (num(0..4), num(5..7), num(8..10)) else {
        return false;
    };
    let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return false,
    };
    year >= 1970 && (1..=days).contains(&day)
}

/// Z3 evidence that a branch of a [`BranchUniverse`] is unreachable.
///
/// Its fields are crate-private: outside this crate only [`verify_dead_branch_with_z3`] mints
/// one, and no holder can edit it. [`classify_branches`] still re-derives the query, rejects
/// any proof whose digests do not match, and re-solves the query, crediting the branch only
/// when `z3` answers `unsat` again.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DeadBranchProof {
    pub(crate) branch: String,
    pub(crate) query_digest: String,
    pub(crate) slice_digest: String,
    pub(crate) z3_unsat_verified: bool,
}

impl DeadBranchProof {
    /// Branch the proof is about.
    #[must_use]
    pub fn branch(&self) -> &str {
        &self.branch
    }

    /// BLAKE3 digest of the path-condition `check-sat` query.
    #[must_use]
    pub fn query_digest(&self) -> &str {
        &self.query_digest
    }

    /// Semantic digest of the sliced program the branch belongs to.
    #[must_use]
    pub fn slice_digest(&self) -> &str {
        &self.slice_digest
    }

    /// Whether `z3` answered `unsat` to the query when the proof was minted.
    #[must_use]
    pub const fn z3_unsat_verified(&self) -> bool {
        self.z3_unsat_verified
    }

    #[cfg(test)]
    pub(crate) fn forged(
        branch: &str,
        query_digest: &str,
        slice_digest: &str,
        verified: bool,
    ) -> Self {
        Self {
            branch: branch.to_owned(),
            query_digest: query_digest.to_owned(),
            slice_digest: slice_digest.to_owned(),
            z3_unsat_verified: verified,
        }
    }
}

fn encode_facts(enc: &mut Encoder, facts: &[PathFact]) {
    for fact in facts {
        match fact {
            PathFact::Holds(e, polarity) => {
                if let Some(t) = enc.expr(e) {
                    enc.assert(if *polarity { t } else { format!("(not {t})") });
                }
            }
            PathFact::Binds(Pat::Bind(v), e) => {
                if let Some(t) = enc.expr(e) {
                    enc.bind_var(v.id, t);
                }
            }
            PathFact::Matches(scrutinee, pat) => {
                let lit = match pat {
                    Pat::Int(n) => Some(super::smt::smt_int(*n)),
                    Pat::Bool(b) => Some(b.to_string()),
                    _ => None,
                };
                if let (Some(lit), true) =
                    (lit, matches!(scrutinee.ty(), CoreTy::Int(_) | CoreTy::Bool))
                    && let Some(t) = enc.expr(scrutinee)
                {
                    enc.assert(format!("(= {t} {lit})"));
                }
            }
            PathFact::Binds(..) => {}
            PathFact::Rejects(guards) => {
                let terms: Option<Vec<String>> = guards.iter().map(|g| enc.expr(g)).collect();
                if let Some(terms) = terms {
                    enc.assert(format!("(not (and {}))", terms.join(" ")));
                }
            }
        }
    }
}

/// The path-condition query of `branch`: `unsat` proves the branch unreachable.
#[must_use]
pub fn dead_branch_query(branch: &BranchRecord) -> String {
    let mut enc = Encoder::default();
    encode_facts(&mut enc, &branch.facts);
    format!("; kayo Q4 dead-branch {}\n{}", branch.id, enc.script())
}

/// Proves `branch` of the universe of `core` sliced to `roots` unreachable with `z3`.
///
/// # Errors
///
/// Returns why no proof was produced: an unknown branch, a satisfiable or undecided path
/// condition, or an unavailable solver.
pub fn verify_dead_branch_with_z3(
    core: &CoreProgram,
    roots: &[DeclKey],
    branch: &str,
) -> Result<DeadBranchProof, String> {
    let universe = branch_universe(core, roots);
    let record = universe
        .branches
        .iter()
        .find(|b| b.id == branch)
        .ok_or_else(|| format!("branch `{branch}` is not in the universe"))?;
    let query = dead_branch_query(record);
    match check_sat(&query)? {
        SatAnswer::Unsat => Ok(DeadBranchProof {
            branch: branch.to_owned(),
            query_digest: query_digest(DEAD_BRANCH_CONTEXT, &query),
            slice_digest: universe.digest.clone(),
            z3_unsat_verified: true,
        }),
        SatAnswer::Sat => Err(format!(
            "branch `{branch}` is reachable: its path condition is satisfiable"
        )),
        SatAnswer::Unknown => Err(format!(
            "z3 could not decide the path condition of `{branch}`"
        )),
    }
}

fn dead_proof_matches(
    universe: &BranchUniverse,
    b: &BranchRecord,
    proof: &DeadBranchProof,
) -> bool {
    if !(proof.z3_unsat_verified && proof.branch == b.id && proof.slice_digest == universe.digest) {
        return false;
    }
    let query = dead_branch_query(b);
    proof.query_digest == query_digest(DEAD_BRANCH_CONTEXT, &query)
        && matches!(check_sat(&query), Ok(SatAnswer::Unsat))
}

/// Classification of one branch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BranchClass {
    /// Witnessed by a corpus case or fuzz input.
    Covered,
    /// Proved unreachable by Z3.
    Z3ProvenDead {
        /// Digest of the `unsat` path-condition query.
        proof: String,
    },
    /// Waived in `trust-ledger.toml`.
    ExplicitlyWaived {
        /// Accountable owner.
        owner: String,
        /// Expiry date.
        expiry: String,
    },
    /// None of the above.
    Uncovered,
}

/// One Stage 5 fuzzer handoff entry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FuzzHandoffEntry {
    /// Uncovered branch ID.
    pub branch: String,
    /// Owning declaration.
    pub owner: String,
    /// Kind.
    pub kind: BranchKind,
    /// Path condition for the Z3 uncovered-branch query.
    pub path_condition: Vec<String>,
    /// Why the branch is still open (e.g. an expired waiver).
    pub note: Option<String>,
}

/// Stage 5 `kayo-fuzz` handoff of uncovered branches (`KayoPlausible` guard dictionary →
/// `CmpLog` + choice tape → Z3 path-condition solving).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stage5Handoff {
    /// Format tag.
    pub format: String,
    /// Semantic digest of the sliced program the IDs belong to.
    pub digest: String,
    /// Uncovered branches.
    pub entries: Vec<FuzzHandoffEntry>,
}

/// Format tag of [`Stage5Handoff`].
pub const STAGE5_HANDOFF_FORMAT: &str = "kayo/v2/Stage5Handoff/1";

/// Coverage-floor classification of a [`BranchUniverse`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct CoverageFloorReport {
    /// Every branch with its class.
    pub rows: Vec<(BranchRecord, BranchClass)>,
    /// Waivers naming branches outside the universe.
    pub stale_waivers: Vec<String>,
    /// Stage 5 handoff of every uncovered branch.
    pub handoff: Stage5Handoff,
}

impl CoverageFloorReport {
    /// Uncovered branch IDs.
    #[must_use]
    pub fn uncovered(&self) -> Vec<&str> {
        self.rows
            .iter()
            .filter(|(_, c)| *c == BranchClass::Uncovered)
            .map(|(b, _)| b.id.as_str())
            .collect()
    }

    /// Counts per class (`covered`, `dead`, `waived`, `uncovered`).
    #[must_use]
    pub fn counts(&self) -> (usize, usize, usize, usize) {
        self.rows
            .iter()
            .fold((0, 0, 0, 0), |(c, d, w, u), (_, class)| match class {
                BranchClass::Covered => (c + 1, d, w, u),
                BranchClass::Z3ProvenDead { .. } => (c, d + 1, w, u),
                BranchClass::ExplicitlyWaived { .. } => (c, d, w + 1, u),
                BranchClass::Uncovered => (c, d, w, u + 1),
            })
    }
}

/// Classifies every branch as covered, Z3-proven dead, explicitly waived (valid owner and an
/// unexpired `YYYY-MM-DD` expiry on or after `today`), or uncovered, and exports the
/// uncovered ones as a [`Stage5Handoff`].
#[must_use]
pub fn classify_branches(
    universe: &BranchUniverse,
    hits: &BTreeSet<String>,
    z3_dead: &BTreeMap<String, DeadBranchProof>,
    waivers: &[Waiver],
    today: &str,
) -> CoverageFloorReport {
    let today_valid = iso_date(today);
    let by_branch: BTreeMap<&str, &Waiver> =
        waivers.iter().map(|w| (w.branch.as_str(), w)).collect();
    let ids: BTreeSet<&str> = universe.branches.iter().map(|b| b.id.as_str()).collect();
    let mut report = CoverageFloorReport {
        stale_waivers: waivers
            .iter()
            .filter(|w| !ids.contains(w.branch.as_str()))
            .map(|w| w.branch.clone())
            .collect(),
        handoff: Stage5Handoff {
            format: STAGE5_HANDOFF_FORMAT.to_owned(),
            digest: universe.digest.clone(),
            entries: Vec::new(),
        },
        ..CoverageFloorReport::default()
    };
    for b in &universe.branches {
        let mut note = None;
        let proof = z3_dead.get(&b.id);
        let class = if hits.contains(&b.id) {
            BranchClass::Covered
        } else if let Some(proof) = proof.filter(|p| dead_proof_matches(universe, b, p)) {
            BranchClass::Z3ProvenDead {
                proof: proof.query_digest.clone(),
            }
        } else if let Some(w) = by_branch.get(b.id.as_str()) {
            if w.owner.trim().is_empty() || !iso_date(&w.expiry) || !today_valid {
                note = Some(format!(
                    "waiver lacks a valid owner/expiry (owner `{}`, expiry `{}`)",
                    w.owner, w.expiry
                ));
                BranchClass::Uncovered
            } else if w.expiry.as_str() < today {
                note = Some(format!("waiver by `{}` expired on {}", w.owner, w.expiry));
                BranchClass::Uncovered
            } else {
                BranchClass::ExplicitlyWaived {
                    owner: w.owner.clone(),
                    expiry: w.expiry.clone(),
                }
            }
        } else {
            if proof.is_some() {
                note = Some("unverified or forged Z3 dead-branch proof".to_owned());
            }
            BranchClass::Uncovered
        };
        if class == BranchClass::Uncovered {
            report.handoff.entries.push(FuzzHandoffEntry {
                branch: b.id.clone(),
                owner: b.owner.clone(),
                kind: b.kind,
                path_condition: b.path_condition.clone(),
                note,
            });
        }
        report.rows.push((b.clone(), class));
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::coverage::{CoverageSchema, ObligationId};

    const SPEC: &str = r"
fn pick(a: Option<U8>, b: U8) -> U8 {
    match a {
        Option::Some(x) => if (x > b) { x / b } else { x },
        Option::None => 0,
    }
}
pub machine Gas {
    tapes { gas: U64 }
    rule burn(n: U64) {
        gas: g => g / n,
    } where {
        requires n < 5;
        requires g >= 7;
    }
    rule never() {
        gas: g => g,
    } where {
        requires g >= 0;
    }
}
";

    fn universe() -> (CoreProgram, BranchUniverse) {
        let core = crate::lang::elaborate_spec(SPEC).expect("elaborate");
        let universe = branch_universe(&core, &[]);
        (core, universe)
    }

    #[test]
    fn universe_ids_are_the_coverage_schema_ids() {
        let (core, universe) = universe();
        let schema = CoverageSchema::from_program(&core);
        let of_kind = |kinds: &[BranchKind]| -> BTreeSet<&str> {
            universe
                .branches
                .iter()
                .filter(|b| kinds.contains(&b.kind))
                .map(|b| b.id.as_str())
                .collect()
        };
        assert_eq!(
            of_kind(&[BranchKind::RuleFire]),
            schema.rules.iter().map(|r| r.obligation_id.as_str()).collect()
        );
        assert_eq!(
            of_kind(&[BranchKind::IfThen, BranchKind::IfElse, BranchKind::MatchArm]),
            schema.branches.iter().map(|b| b.obligation_id.as_str()).collect()
        );
        assert_eq!(of_kind(&[BranchKind::PrimOk]).len(), 2);
        assert_eq!(of_kind(&[BranchKind::PrimTrap]).len(), 2);
        for b in &universe.branches {
            assert_eq!(
                ObligationId::parse(&b.id).map(|id| id.to_string()).as_ref(),
                Some(&b.id)
            );
        }
    }

    #[test]
    fn serialized_records_keep_their_facts() {
        let (_, universe) = universe();
        let json = serde_json::to_value(&universe).expect("serialize");
        let rows = json["branches"].as_array().expect("branches");
        assert_eq!(rows.len(), universe.branches.len());
        for (row, b) in rows.iter().zip(&universe.branches) {
            assert_eq!(row["facts"].as_array().map(Vec::len), Some(b.facts.len()));
        }
        assert!(
            universe
                .branches
                .iter()
                .filter(|b| matches!(b.kind, BranchKind::RuleFire | BranchKind::RuleReject))
                .all(|b| !b.facts.is_empty())
        );
    }

    #[test]
    fn primitive_outcomes_are_credited_by_canonical_id() {
        let (_, universe) = universe();
        let ok = "prim::rule::Gas::burn#0::div::ok";
        let trap = "prim::rule::Gas::burn#0::div::trap";
        let rich = RichCaseCoverage {
            branch_hits: BTreeMap::from([(ok.to_owned(), 1), ("prim::stale".to_owned(), 1)]),
            ..RichCaseCoverage::default()
        };
        let hits = hits_from_rich_coverage(&universe, &rich);
        assert_eq!(hits, BTreeSet::from([ok.to_owned()]));
        let floor = classify_branches(&universe, &hits, &BTreeMap::new(), &[], "2026-12-23");
        assert!(!floor.uncovered().contains(&ok));
        assert!(floor.uncovered().contains(&trap));
    }

    #[test]
    fn reject_facts_prove_only_unreachable_rejects_dead() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        let (core, _) = universe();
        assert!(verify_dead_branch_with_z3(&core, &[], "rule::Gas::never::reject").is_ok());
        assert!(verify_dead_branch_with_z3(&core, &[], "rule::Gas::burn::reject").is_err());
    }
}
