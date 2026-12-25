//! Branch universe of a Z3-profile [`CoreProgram::slice`] and the Stage 5 `kayo-fuzz`
//! handoff of uncovered branches with their path conditions.
//!
//! Every branch ID is the canonical [`ObligationId`](crate::lang::coverage::ObligationId) string
//! that [`branch_records`] assigns.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use super::smt::{Encoder, LengthKind, SatAnswer, check_sat, check_sat_batch, query_digest};
use crate::lang::core_ir::{
    BuiltinOp, CalleeTarget, CoreProgram, CoreTy, DeclKey, DeclNamespace, Expr, FnOrigin,
    IntWidth, Pat, QualTarget, TypeExpr, VarId, for_each_child,
};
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
                if let Some((kind, container, idx)) = Encoder::indexed_get(scrutinee)
                    && let (Some(len_t), Some(idx_t)) =
                        (enc.length_of(kind, container), enc.expr(idx))
                {
                    match pat {
                        Pat::None => enc.assert(format!("(>= {idx_t} {len_t})")),
                        Pat::Some(_) => enc.assert(format!("(< {idx_t} {len_t})")),
                        _ => {}
                    }
                }
                match pat {
                    Pat::ListEmpty => {
                        if let Some(len_t) = enc.length_of(LengthKind::List, scrutinee) {
                            enc.assert(format!("(= {len_t} 0)"));
                        }
                    }
                    Pat::ListSingle(_) => {
                        if let Some(len_t) = enc.length_of(LengthKind::List, scrutinee) {
                            enc.assert(format!("(= {len_t} 1)"));
                        }
                    }
                    Pat::ListCons { tail, .. } => {
                        if let Some(len_t) = enc.length_of(LengthKind::List, scrutinee) {
                            let (min_len, exact) = list_pat_len_bound(tail, 1);
                            if exact {
                                enc.assert(format!("(= {len_t} {min_len})"));
                            } else {
                                enc.assert(format!("(>= {len_t} {min_len})"));
                            }
                        }
                    }
                    _ => {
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

fn list_pat_len_bound(pat: &Pat, acc: usize) -> (usize, bool) {
    match pat {
        Pat::ListEmpty => (acc, true),
        Pat::ListSingle(_) => (acc + 1, true),
        Pat::ListCons { tail, .. } => list_pat_len_bound(tail, acc + 1),
        _ => (acc, false),
    }
}

/// One sound closed-world parameter equality invariant for a private function:
/// `params[len_idx] == <kind>::len(params[container_idx])` at every call site in the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct PrivateLenInvariant {
    kind: LengthKind,
    container_param_id: u32,
    len_param_id: u32,
}

#[derive(Clone, Copy, Debug)]
enum CallArgKind {
    Var(u32),
    LenOfVar(LengthKind, u32),
    Other,
}

#[derive(Clone)]
struct FnCallSite {
    enclosing_fn: Option<String>,
    target_fn: String,
    args: Vec<CallArgKind>,
    /// Local `let v = <kind>::len(container_var)` bindings in scope at this call site.
    local_lens: BTreeMap<u32, (LengthKind, u32)>,
}

fn builtin_len_of_var(expr: &Expr) -> Option<(LengthKind, u32)> {
    let Expr::QualCall {
        target: QualTarget::Builtin(op),
        args: Some(args),
        ..
    } = expr
    else {
        return None;
    };
    let [Expr::Var(v, _)] = args.as_slice() else {
        return None;
    };
    let kind = match op {
        BuiltinOp::StrLen => LengthKind::Str,
        BuiltinOp::BytesLen => LengthKind::Bytes,
        BuiltinOp::ListLen => LengthKind::List,
        _ => return None,
    };
    Some((kind, v.id))
}

fn summarize_arg(expr: &Expr) -> CallArgKind {
    if let Expr::Var(v, _) = expr {
        CallArgKind::Var(v.id)
    } else if let Some((kind, vid)) = builtin_len_of_var(expr) {
        CallArgKind::LenOfVar(kind, vid)
    } else {
        CallArgKind::Other
    }
}

fn collect_call_sites(
    enclosing_fn: Option<&str>,
    expr: &Expr,
    local_lens: &mut BTreeMap<u32, (LengthKind, u32)>,
    out: &mut Vec<FnCallSite>,
) {
    match expr {
        Expr::Let {
            pat, value, body, ..
        } => {
            collect_call_sites(enclosing_fn, value, local_lens, out);
            let prev = if let Pat::Bind(v) = pat {
                if let Some(binding) = builtin_len_of_var(value) {
                    Some((v.id, local_lens.insert(v.id, binding)))
                } else {
                    Some((v.id, local_lens.remove(&v.id)))
                }
            } else {
                None
            };
            collect_call_sites(enclosing_fn, body, local_lens, out);
            if let Some((vid, old)) = prev {
                match old {
                    Some(b) => {
                        local_lens.insert(vid, b);
                    }
                    None => {
                        local_lens.remove(&vid);
                    }
                }
            }
        }
        Expr::Call {
            target: CalleeTarget::Fn(target_fn),
            args,
            ..
        } => {
            out.push(FnCallSite {
                enclosing_fn: enclosing_fn.map(str::to_owned),
                target_fn: target_fn.clone(),
                args: args.iter().map(summarize_arg).collect(),
                local_lens: local_lens.clone(),
            });
            for a in args {
                collect_call_sites(enclosing_fn, a, local_lens, out);
            }
        }
        _ => {
            for_each_child(expr, &mut |child| {
                collect_call_sites(enclosing_fn, child, local_lens, out);
            });
        }
    }
}

/// Greatest-fixed-point closed-world inference of `len_param == <kind>::len(container_param)`
/// for private (non-`pub`) source functions. Sound because external callers can only invoke
/// `pub` declarations; every call site to a private function is visible inside `core`.
#[expect(
    clippy::too_many_lines,
    reason = "collects closed-world call sites across all CoreProgram decls and computes greatest fixed point"
)]
fn infer_private_len_invariants(core: &CoreProgram) -> BTreeMap<String, Vec<PrivateLenInvariant>> {
    let mut fn_param_ids: BTreeMap<&str, Vec<u32>> = BTreeMap::new();
    let mut candidates: BTreeSet<(&str, LengthKind, usize, usize)> = BTreeSet::new();
    for f in &core.fns {
        fn_param_ids.insert(f.name.as_str(), f.params.iter().map(|p| p.id).collect());
        let is_pub = core
            .pub_decls
            .contains(&(DeclNamespace::Value, f.name.clone()));
        if is_pub || f.origin != FnOrigin::Source {
            continue;
        }
        for (ci, cp) in f.params.iter().enumerate() {
            let kind = match cp.ty {
                TypeExpr::Str => Some(LengthKind::Str),
                TypeExpr::Bytes => Some(LengthKind::Bytes),
                TypeExpr::List(_) => Some(LengthKind::List),
                _ => None,
            };
            let Some(kind) = kind else { continue };
            for (li, lp) in f.params.iter().enumerate() {
                if ci != li && lp.ty == TypeExpr::U64 {
                    candidates.insert((f.name.as_str(), kind, ci, li));
                }
            }
        }
    }
    if candidates.is_empty() {
        return BTreeMap::new();
    }

    let mut sites: Vec<FnCallSite> = Vec::new();
    let mut local_lens = BTreeMap::new();
    for f in &core.fns {
        local_lens.clear();
        if let Some(req) = &f.requires {
            collect_call_sites(Some(f.name.as_str()), req, &mut local_lens, &mut sites);
        }
        collect_call_sites(Some(f.name.as_str()), &f.body, &mut local_lens, &mut sites);
    }
    for m in &core.machines {
        for r in &m.rules {
            local_lens.clear();
            for wc in &r.where_clauses {
                match wc {
                    crate::lang::core_ir::WhereClause::Requires(e)
                    | crate::lang::core_ir::WhereClause::Emit(e)
                    | crate::lang::core_ir::WhereClause::Let(_, e) => {
                        collect_call_sites(None, e, &mut local_lens, &mut sites);
                    }
                }
            }
            for d in &r.diffs {
                if let Some(a) = &d.after {
                    collect_call_sites(None, a, &mut local_lens, &mut sites);
                }
            }
            if let Some(st) = &r.state_trans {
                collect_call_sites(None, &st.to, &mut local_lens, &mut sites);
            }
            if let Some(ret) = &r.ret_expr {
                collect_call_sites(None, ret, &mut local_lens, &mut sites);
            }
        }
    }
    for l in &core.laws {
        local_lens.clear();
        let body = match &l.body {
            crate::lang::core_ir::LawBody::Expr(e)
            | crate::lang::core_ir::LawBody::ForallVal { body: e, .. }
            | crate::lang::core_ir::LawBody::Steps { body: e, .. }
            | crate::lang::core_ir::LawBody::Runs { body: e, .. } => e,
        };
        collect_call_sites(None, body, &mut local_lens, &mut sites);
    }
    for t in &core.tests {
        local_lens.clear();
        collect_call_sites(None, &t.body, &mut local_lens, &mut sites);
    }
    for q in &core.queries {
        local_lens.clear();
        collect_call_sites(None, &q.body, &mut local_lens, &mut sites);
    }

    let mut by_callee: BTreeMap<&str, Vec<&FnCallSite>> = BTreeMap::new();
    for site in &sites {
        by_callee
            .entry(site.target_fn.as_str())
            .or_default()
            .push(site);
    }

    // Require at least one call site so dead/uncalled helpers do not get vacuous invariants.
    candidates.retain(|(fname, ..)| by_callee.contains_key(fname));

    loop {
        let before = candidates.len();
        let snapshot = candidates.clone();
        candidates.retain(|&(fname, kind, ci, li)| {
            let Some(call_sites) = by_callee.get(fname) else {
                return false;
            };
            call_sites.iter().all(|site| {
                let (Some(&c_arg), Some(&l_arg)) = (site.args.get(ci), site.args.get(li)) else {
                    return false;
                };
                // Case 1: direct `len_arg == <kind>::len(c_arg)`
                if let (CallArgKind::Var(cv), CallArgKind::LenOfVar(lk, lv)) = (c_arg, l_arg)
                    && lk == kind
                    && lv == cv
                {
                    return true;
                }
                // Case 2: local `let l_arg = <kind>::len(c_arg)` in scope
                if let (CallArgKind::Var(cv), CallArgKind::Var(lv)) = (c_arg, l_arg)
                    && site.local_lens.get(&lv) == Some(&(kind, cv))
                {
                    return true;
                }
                // Case 3: propagated from caller parameter invariant
                if let (Some(caller), CallArgKind::Var(cv), CallArgKind::Var(lv)) =
                    (site.enclosing_fn.as_deref(), c_arg, l_arg)
                    && let Some(caller_ids) = fn_param_ids.get(caller)
                    && let Some(c_pos) = caller_ids.iter().position(|&id| id == cv)
                    && let Some(l_pos) = caller_ids.iter().position(|&id| id == lv)
                    && snapshot.contains(&(caller, kind, c_pos, l_pos))
                {
                    return true;
                }
                false
            })
        });
        if candidates.len() == before {
            break;
        }
    }

    let mut out: BTreeMap<String, Vec<PrivateLenInvariant>> = BTreeMap::new();
    for (fname, kind, ci, li) in candidates {
        if let Some(ids) = fn_param_ids.get(fname)
            && let (Some(&c_id), Some(&l_id)) = (ids.get(ci), ids.get(li))
        {
            out.entry(fname.to_owned())
                .or_default()
                .push(PrivateLenInvariant {
                    kind,
                    container_param_id: c_id,
                    len_param_id: l_id,
                });
        }
    }
    out
}

fn build_dead_branch_encoder(
    branch: &BranchRecord,
    invariants: &[PrivateLenInvariant],
) -> Encoder {
    let mut enc = Encoder::default();
    for inv in invariants {
        let len_var = Expr::Var(
            VarId {
                name_hint: format!("p{}", inv.len_param_id),
                id: inv.len_param_id,
            },
            CoreTy::Int(IntWidth::U64),
        );
        let container_ty = match inv.kind {
            LengthKind::Str => CoreTy::Str,
            LengthKind::Bytes => CoreTy::Bytes,
            LengthKind::List => CoreTy::List(Box::new(CoreTy::Unit)),
        };
        let container_var = Expr::Var(
            VarId {
                name_hint: format!("p{}", inv.container_param_id),
                id: inv.container_param_id,
            },
            container_ty,
        );
        if let (Some(l_term), Some(c_len)) = (
            enc.expr(&len_var),
            enc.length_of(inv.kind, &container_var),
        ) {
            enc.assert(format!("(= {l_term} {c_len})"));
        }
    }
    encode_facts(&mut enc, &branch.facts);
    enc
}

/// Batch-proves which candidate branch IDs of `core` are unreachable via a single batched Z3
/// session (`(push)` / `(pop)`), incorporating sound closed-world `len == <Container>::len(x)`
/// invariants for private helpers.
#[must_use]
pub fn verify_dead_branches_with_z3(
    core: &CoreProgram,
    candidate_ids: &BTreeSet<String>,
) -> Vec<DeadBranchProof> {
    if candidate_ids.is_empty() {
        return Vec::new();
    }
    let universe = branch_universe(core, &[]);
    let priv_invs = infer_private_len_invariants(core);
    let mut pending: Vec<(&BranchRecord, String)> = Vec::new();
    let mut bodies: Vec<String> = Vec::new();
    for record in &universe.branches {
        if !candidate_ids.contains(&record.id) {
            continue;
        }
        let invs = record
            .owner
            .strip_prefix("fn::")
            .and_then(|name| priv_invs.get(name))
            .map_or(&[][..], Vec::as_slice);
        let enc = build_dead_branch_encoder(record, invs);
        if !enc.has_asserts() {
            continue;
        }
        bodies.push(enc.body());
        let query = format!("; kayo Q4 dead-branch {}\n{}", record.id, enc.script());
        pending.push((record, query));
    }
    let Ok(answers) = check_sat_batch(&bodies, 2_000) else {
        return Vec::new();
    };
    let mut proofs = Vec::new();
    for ((record, query), answer) in pending.into_iter().zip(answers) {
        if answer == SatAnswer::Unsat {
            proofs.push(DeadBranchProof {
                branch: record.id.clone(),
                query_digest: query_digest(DEAD_BRANCH_CONTEXT, &query),
                slice_digest: universe.digest.clone(),
                z3_unsat_verified: true,
            });
        }
    }
    proofs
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

    #[test]
    fn dead_branch_prover_handles_str_byte_at_list_len_and_private_invariants() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        let src = r"
            pub fn direct_guarded(s: Str, i: U64) -> U8 {
                if i < Str::len(s) {
                    match Str::byte_at(s, i) {
                        Option::Some(b) => b,
                        Option::None => 0,
                    }
                } else {
                    0
                }
            }

            pub fn unguarded(s: Str, i: U64) -> U8 {
                match Str::byte_at(s, i) {
                    Option::Some(b) => b,
                    Option::None => 0,
                }
            }

            fn private_helper(s: Str, i: U64, len: U64) -> U8 {
                if i < len {
                    match Str::byte_at(s, i) {
                        Option::Some(b) => b,
                        Option::None => 0,
                    }
                } else {
                    0
                }
            }

            pub fn call_private(s: Str, i: U64) -> U8 {
                let n = Str::len(s);
                private_helper(s, i, n)
            }

            pub fn public_with_free_len(s: Str, i: U64, len: U64) -> U8 {
                if i < len {
                    match Str::byte_at(s, i) {
                        Option::Some(b) => b,
                        Option::None => 0,
                    }
                } else {
                    0
                }
            }

            pub fn list_guarded(xs: List<U8>) -> U8 {
                if List::len(xs) > 0 {
                    match xs {
                        [] => 0,
                        [h, ..] => h,
                    }
                } else {
                    0
                }
            }

            pub fn short_circuit_and_guarded(s: Str, i: U64) -> Bool {
                i + 1 < Str::len(s) && match Str::byte_at(s, i + 1) {
                    Option::Some(b) => b == 97,
                    Option::None => false,
                }
            }
        ";
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        let u = branch_universe(&core, &[]);
        let all_ids: BTreeSet<String> = u.branches.iter().map(|b| b.id.clone()).collect();
        let proved: BTreeSet<String> = verify_dead_branches_with_z3(&core, &all_ids)
            .into_iter()
            .map(|p| p.branch)
            .collect();
        assert!(
            proved.iter().any(|id| id.starts_with("fn_arm::direct_guarded#") && id.ends_with("_None")),
            "direct i < Str::len(s) should prove None arm dead; proved={proved:?}"
        );
        assert!(
            !proved.iter().any(|id| id.starts_with("fn_arm::unguarded#")),
            "unguarded Str::byte_at None arm is reachable; proved={proved:?}"
        );
        assert!(
            proved.iter().any(|id| id.starts_with("fn_arm::private_helper#") && id.ends_with("_None")),
            "private helper called only with Str::len(s) should prove None arm dead; proved={proved:?}"
        );
        assert!(
            !proved.iter().any(|id| id.starts_with("fn_arm::public_with_free_len#")),
            "pub fn with free len parameter must NOT assume len == Str::len(s); proved={proved:?}"
        );
        assert!(
            proved.iter().any(|id| id.starts_with("fn_arm::list_guarded#") && id.ends_with("_empty")),
            "List::len(xs) > 0 should prove [] arm dead; proved={proved:?}"
        );
        assert!(
            proved
                .iter()
                .any(|id| id.starts_with("fn_arm::short_circuit_and_guarded#") && id.ends_with("_None")),
            "short-circuit && should propagate i + 1 < Str::len(s) into RHS match; proved={proved:?}"
        );
    }
}
