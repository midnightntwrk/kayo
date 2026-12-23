//! Unified branch IDs over a Z3-profile [`CoreProgram::slice`] and the Stage 5 `kayo-fuzz`
//! handoff of uncovered branches with their path conditions.
//!
//! Branch IDs:
//! - `fn_if::<fn>#<site>::then|else` and `fn_arm::<fn>#<site>::<idx>_<label>`: the
//!   [`CoverageSchema`] obligation IDs, so [`RichCaseCoverage::branch_hits`] maps directly;
//! - `if::<owner>#<k>::then|else` and `arm::<owner>#<k>::<idx>` for `if` / `match` sites that
//!   no coverage schema tracks (rule bodies), credited only by fuzz hits, Z3, or waivers;
//! - `rule::<M>::<r>::fire` and, for guarded rules, `rule::<M>::<r>::reject`;
//! - `prim::<owner>#<k>::<op>::ok|trap` for every guarded partial primitive (`/`, `%`, `<<`, `>>`).

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use super::smt::{Encoder, SatAnswer, check_sat, query_digest};
use crate::lang::ast::BinOp;
use crate::lang::core_ir::{
    BinaryMode, CoreProgram, CoreTy, DeclKey, Expr, Pat, WhereClause, for_each_child,
};
use crate::lang::coverage::{CoverageSchema, RichCaseCoverage, extract_guard_atoms};
use crate::lang::slice::SliceProfile;

const DEAD_BRANCH_CONTEXT: &str = "kayo/v2/Q4DeadBranchQuery/1";

/// Expression-level fact on the path to a branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathFact {
    /// The condition evaluated to the given polarity.
    Holds(Expr, bool),
    /// The pattern was bound to the value.
    Binds(Pat, Expr),
    /// The scrutinee matched the pattern.
    Matches(Expr, Pat),
}

/// Kind of a unified branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BranchKind {
    /// `if` then-branch.
    IfThen,
    /// `if` else-branch.
    IfElse,
    /// `match` arm.
    MatchArm,
    /// A rule commits.
    RuleFire,
    /// A rule matches but a `requires` guard rejects it.
    RuleReject,
    /// A guarded primitive's precondition holds.
    PrimOk,
    /// A guarded primitive's precondition fails (`fail` / `undef`).
    PrimTrap,
}

/// One branch with the path condition leading to it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchRecord {
    /// Unified branch ID.
    pub id: String,
    /// Owning declaration (`fn::<name>` or `rule::<M>::<r>`).
    pub owner: String,
    /// Kind.
    pub kind: BranchKind,
    /// Conjunction of guard literals (Kayo syntax) on the path to this branch.
    pub path_condition: Vec<String>,
    /// Expression-level facts on the path, in evaluation order.
    #[serde(skip)]
    pub facts: Vec<PathFact>,
}

/// Every branch of a slice, sorted by ID.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchUniverse {
    /// Slice roots (`"<namespace>:<name>"`), empty for the whole program.
    pub roots: Vec<String>,
    /// Semantic digest of the sliced program.
    pub digest: String,
    /// Branches.
    pub branches: Vec<BranchRecord>,
}

struct Walker<'a> {
    schema: &'a CoverageSchema,
    owner: String,
    prim_index: usize,
    site_index: usize,
    facts: Vec<PathFact>,
    out: Vec<BranchRecord>,
}

fn atoms(e: &Expr) -> String {
    let a = extract_guard_atoms(e);
    if a.is_empty() {
        "<expr>".to_owned()
    } else {
        a.join(" && ")
    }
}

fn pat_label(p: &Pat) -> String {
    match p {
        Pat::Wild => "_".to_owned(),
        Pat::Bind(v) => v.name_hint.clone(),
        Pat::Bool(b) => b.to_string(),
        Pat::Int(n) => n.to_string(),
        Pat::None => "None".to_owned(),
        Pat::Some(_) => "Some(..)".to_owned(),
        Pat::Ok(_) => "Ok(..)".to_owned(),
        Pat::Err(_) => "Err(..)".to_owned(),
        Pat::Ctor { variant, .. } | Pat::CtorStruct { variant, .. } => variant.clone(),
        Pat::ListEmpty => "[]".to_owned(),
        _ => "<pattern>".to_owned(),
    }
}

const fn prim_name(op: BinOp) -> Option<(&'static str, &'static str)> {
    match op {
        BinOp::Div => Some(("div", "divisor == 0 || signed overflow")),
        BinOp::Rem => Some(("rem", "divisor == 0 || signed overflow")),
        BinOp::Shl => Some(("shl", "shift >= width")),
        BinOp::Shr => Some(("shr", "shift >= width")),
        _ => None,
    }
}

impl Walker<'_> {
    fn push(&mut self, id: String, kind: BranchKind, path: &[String]) {
        self.out.push(BranchRecord {
            id,
            owner: self.owner.clone(),
            kind,
            path_condition: path.to_vec(),
            facts: self.facts.clone(),
        });
    }

    fn expr(&mut self, e: &Expr, path: &mut Vec<String>) {
        match e {
            Expr::Let {
                pat, value, body, ..
            } => {
                self.expr(value, path);
                self.facts
                    .push(PathFact::Binds(pat.clone(), (**value).clone()));
                self.expr(body, path);
                self.facts.pop();
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                self.expr(cond, path);
                let c = atoms(cond);
                let ids = if e.cov_site().index().is_some() {
                    self.schema.if_site(e.cov_site()).map(|(t, f)| {
                        (
                            self.schema.branches[t as usize].obligation_id.clone(),
                            self.schema.branches[f as usize].obligation_id.clone(),
                        )
                    })
                } else {
                    let base = format!("if::{}#{}", self.owner, self.site_index);
                    self.site_index += 1;
                    Some((format!("{base}::then"), format!("{base}::else")))
                };
                path.push(c.clone());
                self.facts.push(PathFact::Holds((**cond).clone(), true));
                if let Some((t, _)) = &ids {
                    self.push(t.clone(), BranchKind::IfThen, path);
                }
                self.expr(then_br, path);
                self.facts.pop();
                path.pop();
                path.push(format!("!({c})"));
                self.facts.push(PathFact::Holds((**cond).clone(), false));
                if let Some((_, f)) = &ids {
                    self.push(f.clone(), BranchKind::IfElse, path);
                }
                self.expr(else_br, path);
                self.facts.pop();
                path.pop();
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee, path);
                let s = atoms(scrutinee);
                let synthesized = e.cov_site().index().is_none().then(|| {
                    let base = format!("arm::{}#{}", self.owner, self.site_index);
                    self.site_index += 1;
                    base
                });
                for (idx, (pat, body)) in arms.iter().enumerate() {
                    path.push(format!("({s}) is {}", pat_label(pat)));
                    self.facts
                        .push(PathFact::Matches((**scrutinee).clone(), pat.clone()));
                    if let Some(base) = &synthesized {
                        self.push(format!("{base}::{idx}"), BranchKind::MatchArm, path);
                    } else if let (Some(bid), _) = self.schema.match_site(e.cov_site(), idx) {
                        let id = self.schema.branches[bid as usize].obligation_id.clone();
                        self.push(id, BranchKind::MatchArm, path);
                    }
                    self.expr(body, path);
                    self.facts.pop();
                    path.pop();
                }
            }
            Expr::Binary {
                op,
                mode: BinaryMode::Numeric(_),
                lhs,
                rhs,
                ..
            } if prim_name(*op).is_some() => {
                self.expr(lhs, path);
                self.expr(rhs, path);
                if let Some((name, trap)) = prim_name(*op) {
                    let base = format!("prim::{}#{}::{name}", self.owner, self.prim_index);
                    self.prim_index += 1;
                    let operand = atoms(rhs);
                    path.push(format!("!({trap}) [rhs = {operand}]"));
                    self.push(format!("{base}::ok"), BranchKind::PrimOk, path);
                    path.pop();
                    path.push(format!("{trap} [rhs = {operand}]"));
                    self.push(format!("{base}::trap"), BranchKind::PrimTrap, path);
                    path.pop();
                }
            }
            _ => for_each_child(e, &mut |c| self.expr(c, path)),
        }
    }
}

fn root_label(k: &DeclKey) -> String {
    format!("{:?}:{}", k.0, k.1)
}

/// Unified branch universe of `core` sliced to `roots` under [`SliceProfile::Z3`]
/// (the whole program when `roots` is empty).
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "one walk over fns and rules that records every branch with its path facts"
)]
pub fn branch_universe(core: &CoreProgram, roots: &[DeclKey]) -> BranchUniverse {
    let sliced;
    let program = if roots.is_empty() {
        core
    } else {
        sliced = core.slice(roots, SliceProfile::Z3);
        &sliced
    };
    let schema = CoverageSchema::from_program(program);
    let mut w = Walker {
        schema: &schema,
        owner: String::new(),
        prim_index: 0,
        site_index: 0,
        facts: Vec::new(),
        out: Vec::new(),
    };
    for f in &program.fns {
        if f.origin == crate::lang::core_ir::FnOrigin::Synthesized {
            continue;
        }
        w.owner = format!("fn::{}", f.name);
        w.prim_index = 0;
        w.site_index = 0;
        w.facts = f
            .requires
            .iter()
            .map(|r| PathFact::Holds(r.clone(), true))
            .collect();
        let mut path = f.requires.as_ref().map(atoms).into_iter().collect();
        w.expr(&f.body, &mut path);
    }
    w.facts.clear();
    for m in &program.machines {
        if m.name.contains("__") {
            continue;
        }
        for r in &m.rules {
            if r.name.contains("__") {
                continue;
            }
            let rule_id = format!("rule::{}::{}", m.name, r.name);
            w.owner.clone_from(&rule_id);
            w.prim_index = 0;
            w.site_index = 0;
            let guards: Vec<String> = r
                .where_clauses
                .iter()
                .filter_map(|wc| match wc {
                    WhereClause::Requires(c) => Some(atoms(c)),
                    WhereClause::Let(..) | WhereClause::Emit(_) => None,
                })
                .collect();
            w.facts.clear();
            let mut fire_facts = Vec::new();
            for wc in &r.where_clauses {
                match wc {
                    WhereClause::Requires(c) => fire_facts.push(PathFact::Holds(c.clone(), true)),
                    WhereClause::Let(p, e) => {
                        fire_facts.push(PathFact::Binds(p.clone(), e.clone()));
                    }
                    WhereClause::Emit(_) => {}
                }
            }
            w.facts.clone_from(&fire_facts);
            w.push(format!("{rule_id}::fire"), BranchKind::RuleFire, &guards);
            w.facts.clear();
            if !guards.is_empty() {
                let reject = vec![format!("!({})", guards.join(" && "))];
                w.push(
                    format!("{rule_id}::reject"),
                    BranchKind::RuleReject,
                    &reject,
                );
            }
            let mut path = Vec::new();
            for wc in &r.where_clauses {
                match wc {
                    WhereClause::Requires(e) | WhereClause::Let(_, e) | WhereClause::Emit(e) => {
                        w.expr(e, &mut path);
                    }
                }
                match wc {
                    WhereClause::Requires(c) => {
                        path.push(atoms(c));
                        w.facts.push(PathFact::Holds(c.clone(), true));
                    }
                    WhereClause::Let(p, e) => w.facts.push(PathFact::Binds(p.clone(), e.clone())),
                    WhereClause::Emit(_) => {}
                }
            }
            for d in &r.diffs {
                if let Some(after) = &d.after {
                    w.expr(after, &mut path);
                }
            }
            if let Some(st) = &r.state_trans {
                w.expr(&st.to, &mut path);
            }
            if let Some(ret) = &r.ret_expr {
                w.expr(ret, &mut path);
            }
            w.facts.clear();
        }
    }
    let mut branches = w.out;
    branches.sort_by(|a, b| a.id.cmp(&b.id));
    branches.dedup_by(|a, b| a.id == b.id);
    BranchUniverse {
        roots: roots.iter().map(root_label).collect(),
        digest: program.semantic_digest.clone(),
        branches,
    }
}

/// Branch IDs of `universe` witnessed by `rich` (function branches, rule fire / reject).
#[must_use]
pub fn hits_from_rich_coverage(
    universe: &BranchUniverse,
    rich: &RichCaseCoverage,
) -> BTreeSet<String> {
    let mut hits = BTreeSet::new();
    for b in &universe.branches {
        let hit = match b.kind {
            BranchKind::IfThen | BranchKind::IfElse | BranchKind::MatchArm => {
                rich.branch_hits.get(&b.id).copied().unwrap_or(0) > 0
            }
            BranchKind::RuleFire => {
                b.id.strip_prefix("rule::")
                    .and_then(|r| r.strip_suffix("::fire"))
                    .is_some_and(|r| rich.rule_fired.get(r).copied().unwrap_or(0) > 0)
            }
            BranchKind::RuleReject => {
                b.id.strip_prefix("rule::")
                    .and_then(|r| r.strip_suffix("::reject"))
                    .is_some_and(|r| {
                        rich.rule_matched.get(r).copied().unwrap_or(0)
                            > rich.rule_fired.get(r).copied().unwrap_or(0)
                    })
            }
            BranchKind::PrimOk | BranchKind::PrimTrap => false,
        };
        if hit {
            hits.insert(b.id.clone());
        }
    }
    hits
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
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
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
