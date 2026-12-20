#![forbid(unsafe_code)]
//! Live Z3 SMT verification for `kayo-lang` specifications (`kayo dsl prove`), hardened
//! with deterministic `rlimit` + `smt.random_seed`, `ToolError` separation, vacuity checks,
//! `core_eval` counterexample replay, and opt-in `ArtifactCache` persistence.
//!
//! Discharges three classes of proof obligations against live `z3 -in -smt2`:
//! 1. **Pure equational `law`s** (`forall x: T, ... . P(x)`): proves universal validity (`unsat`
//!    on `¬P`, verified non-vacuous) or returns a concrete Z3 counterexample model (`sat`,
//!    replayed in `core_eval` for scalar `ForallVal` laws).
//! 2. **1-step inductive machine laws** (`forall [s1, s2] in M::steps. P(s1, s2)`): verifies
//!    every rule transition of machine `M`, reporting `Proved` when all rules preserve `P` (with
//!    at least one non-vacuous case) or `Refuted` naming the violating rule and witness state.
//! 3. **Rule guard disjointness & static checked-arithmetic bounds**: discharges syntactically
//!    unresolved overlapping rule pairs (`guard_a ∧ guard_b` `unsat`) and checks fixed-width
//!    checked arithmetic and divisor sites under rule/function `requires` preconditions.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::sync::OnceLock;

use serde::{Deserialize, Serialize};

use super::cache::{ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId};
use super::core_eval::{EvalOutcome, Val, eval_program};
use super::core_hash::CoreDigestTable;
use super::core_ir::{CoreProgram, CoreTy, DeclNamespace, Expr, IntWidth, LawBody, Pat, TestDecl, TypeExpr, VarId};
use super::smt_ir::{Law, Z3_DEFAULT_RLIMIT, Z3_ENC_VERSION};
use super::span::LangError;

/// Named ref-table namespace for cached Z3 law verdicts.
pub const Z3_VERDICT_REF_NAMESPACE: &str = "z3-law-verdict";

/// Blob schema version for cached Z3 law verdicts.
pub const Z3_VERDICT_SCHEMA: u16 = 1;

/// Named ref-table namespace for cached Z3 depth-2 rule-window reachability verdicts.
pub const Z3_RULE_WINDOW_REF_NAMESPACE: &str = "z3-rule-window";

/// Blob schema version for cached Z3 rule-window verdicts.
pub const Z3_RULE_WINDOW_SCHEMA: u16 = 2;

const DOMAIN_Z3_LAW_KEY: &[u8] = b"kayo-dsl:v1:z3-law-key\0";
const DOMAIN_Z3_RULE_WINDOW_KEY: &[u8] = b"kayo-dsl:v2:z3-rule-window-key\0";

static Z3_VERSION_CACHE: OnceLock<Option<String>> = OnceLock::new();

pub use super::ide::{LawProofEntry, LawProofStatus};

/// Single Z3 explicit law verification row shared with audit summaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofLawRow {
    /// Case ID or spec name.
    pub case_id: String,
    /// Law name.
    pub law_name: String,
    /// Exact verified theorem or explicit waiver for a solver-unknown law.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub discharge: Option<String>,
    /// Status (`proved`, `refuted`, `unknown`).
    pub status: String,
    /// Counterexample or witness detail.
    pub detail: String,
}

/// Single emitted Lean theorem row shared with audit summaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofLeanRow {
    /// Case ID or spec name.
    pub case_id: String,
    /// Lean theorem identifier for the checked obligation.
    pub theorem_name: String,
    /// Constructor restrictions for conditional mapping theorems.
    #[serde(default)]
    pub domain: Vec<String>,
    /// Obligation kind.
    pub kind: String,
    /// Generated, compiled, or kernel-audited proof status.
    pub status: String,
    /// True only after verifying the generated module and its axioms.
    pub zero_sorry: bool,
}

/// Registers the Z3 law prover callback with [`super::ide::register_law_prover`].
pub fn register_ide_law_prover() {
    super::ide::register_law_prover(|core, cache| {
        let res = if let Some(c) = cache {
            prove_core_laws_with_z3_cached(core, c, &ToolchainId::current())
        } else {
            prove_core_laws_with_z3(core)
        };
        res.map_or_else(|_| Vec::new(), |r| r.laws)
    });
}

/// Z3 verdict for a syntactically unresolved pair of rules in the same machine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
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
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Advisory warning when Z3 finds a reachable overflow/underflow for a checked fixed-width op.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundsWarning {
    /// Location (`Machine::rule` or `fn name`).
    pub location: String,
    /// Human-readable operation description (e.g. `U64::Add`).
    pub op: String,
    /// Concrete Z3 counterexample model triggering overflow/underflow.
    pub counterexample: String,
}

/// Summary report from [`prove_core_laws_with_z3`] or [`prove_core_laws_with_z3_cached`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveReport {
    /// Total `law` declarations inspected.
    pub total: usize,
    /// Number of laws proved (`unsat` negation, non-vacuous).
    pub proved: usize,
    /// Number of laws refuted with a concrete counterexample (or refused as vacuous).
    pub refuted: usize,
    /// Number of laws outside the SMT fragment or `unknown`.
    pub unknown: usize,
    /// Number of laws where Z3 returned a solver/process tool error.
    #[serde(default)]
    pub tool_errors: usize,
    /// Number of law verdicts served directly from `ArtifactCache`.
    #[serde(default)]
    pub cache_hits: usize,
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
    fn record_bound(&mut self, location: &str, op: String, result: Z3Outcome) {
        let counterexample = match result {
            Z3Outcome::Unsat => {
                self.bounds_safe += 1;
                return;
            }
            Z3Outcome::Sat(model) => model,
            Z3Outcome::Unknown(msg) => format!("unknown ({msg})"),
            Z3Outcome::ToolError(msg) => {
                self.tool_errors += 1;
                format!("tool error ({msg})")
            }
        };
        self.bounds_warnings.push(BoundsWarning {
            location: location.to_owned(),
            op,
            counterexample,
        });
    }

    /// Returns `true` when zero laws were refuted and zero tool errors occurred.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.refuted == 0 && self.tool_errors == 0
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
            "dsl prove (Z3): {} laws ({} proved, {} refuted, {} unknown, {} tool_err) | {} overlaps ({} z3-disjoint) | bounds ({} safe, {} possible-overflow)",
            self.total,
            self.proved,
            self.refuted,
            self.unknown,
            self.tool_errors,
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

/// Returns the first trimmed line of `z3 --version`, cached for the lifetime of the process.
#[must_use]
pub fn z3_version() -> Option<String> {
    Z3_VERSION_CACHE
        .get_or_init(|| {
            let out = kayo_process::run(
                &kayo_process::ProcessSpec::new("z3")
                    .arg("--version")
                    .timeout(std::time::Duration::from_secs(15))
                    .without_concurrency_limit(),
            )
            .ok()?;
            if !out.success() {
                return None;
            }
            let text = String::from_utf8(out.stdout).ok()?;
            let line = text.lines().next()?.trim();
            if line.is_empty() {
                None
            } else {
                Some(line.to_owned())
            }
        })
        .clone()
}

/// Returns `true` when the `z3` solver binary is available on `PATH`.
#[must_use]
pub fn z3_available() -> bool {
    z3_version().is_some()
}

/// Discharge every `law`, syntactically unresolved rule overlap, and checked-arithmetic
/// bounds obligation in `core` using live `z3`.
///
/// # Errors
///
/// Returns [`LangError`] if `core` is unsealed or `z3` fails to spawn.
pub fn prove_core_laws_with_z3(core: &CoreProgram) -> Result<ProveReport, LangError> {
    prove_core_laws_impl(core, None, None)
}

/// Discharge every `law`, overlap, and bounds obligation in `core` using live `z3`, reusing
/// cached `Proved` / `Refuted` law verdicts from `cache`.
///
/// Never caches `Unknown` or `ToolError` verdicts. Cache keys bind `toolchain` (with `z3_version`
/// folded in), `Z3_ENC_VERSION`, `Z3_DEFAULT_RLIMIT`, the law's Merkle-SCC transitive digest,
/// and the exact canonical SMT scripts.
///
/// # Errors
///
/// Returns [`LangError`] if `core` is unsealed or `z3` fails to spawn.
pub fn prove_core_laws_with_z3_cached(
    core: &CoreProgram,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
) -> Result<ProveReport, LangError> {
    let mut effective_tc = toolchain.clone();
    if effective_tc.z3_version.is_none() {
        effective_tc.z3_version = z3_version();
    }
    prove_core_laws_impl(core, Some(cache), Some(&effective_tc))
}

fn prove_core_laws_impl(
    core: &CoreProgram,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
) -> Result<ProveReport, LangError> {
    if core.semantic_digest != core.smt.digest || core.compute_world1_digest() != core.smt.digest {
        return Err(LangError::Backend {
            backend: "z3-prove",
            detail: "unsealed program changed after type checking".into(),
        });
    }
    let digest_table = cache.map(|_| core.digest_table());
    let mut report = ProveReport {
        total: core.smt.laws.len(),
        proved: 0,
        refuted: 0,
        unknown: 0,
        tool_errors: 0,
        cache_hits: 0,
        laws: vec![],
        overlaps: vec![],
        bounds_safe: 0,
        bounds_warnings: vec![],
    };

    for law in &core.smt.laws {
        let cache_key = match (cache, toolchain, digest_table.as_ref()) {
            (Some(_), Some(tc), Some(table)) => Some(z3_law_cache_key(tc, table, law)),
            _ => None,
        };

        let (entry, hit) = if let (Some(c), Some(key)) = (cache, cache_key.as_ref())
            && let Ok(Some(cached)) = lookup_cached_law_verdict(c, key)
        {
            (cached, true)
        } else {
            let computed = discharge(core, law)?;
            if let (Some(c), Some(key)) = (cache, cache_key.as_ref())
                && matches!(
                    computed.status,
                    LawProofStatus::Proved | LawProofStatus::Refuted
                )
            {
                let _ = store_cached_law_verdict(c, key, &computed);
            }
            (computed, false)
        };

        if hit {
            report.cache_hits += 1;
        }
        match entry.status {
            LawProofStatus::Proved => report.proved += 1,
            LawProofStatus::Refuted => report.refuted += 1,
            LawProofStatus::Unknown => report.unknown += 1,
            LawProofStatus::ToolError => report.tool_errors += 1,
        }
        report.laws.push(entry);
    }

    for pair in &core.smt.pairs {
        let (status, detail) = if pair.syntactic_disjoint {
            (
                OverlapZ3Status::Disjoint,
                "syntactic guard contradiction".into(),
            )
        } else if let Some(query) = &pair.query {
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
                Z3Outcome::ToolError(msg) => {
                    report.tool_errors += 1;
                    (OverlapZ3Status::Unknown, format!("tool error ({msg})"))
                }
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
            report.record_bound(location, op, run_z3(&smt)?);
        }
    }
    Ok(report)
}

fn z3_law_cache_key(toolchain: &ToolchainId, table: &CoreDigestTable, law: &Law) -> CacheKey {
    let enc_ver = Z3_ENC_VERSION.to_le_bytes();
    let rlimit = Z3_DEFAULT_RLIMIT.to_le_bytes();
    let mut parts: Vec<&[u8]> = vec![DOMAIN_Z3_LAW_KEY, &enc_ver, &rlimit, law.name.as_bytes()];
    if let Some(def) = table.defs.get(&(DeclNamespace::Law, law.name.clone())) {
        parts.push(def.transitive.as_bytes());
    }
    let case_count = law
        .cases
        .as_ref()
        .map_or(0u64, |cs| u64::try_from(cs.len()).unwrap_or(u64::MAX))
        .to_le_bytes();
    parts.push(&case_count);
    let owned_scripts: Vec<(String, String)> = law
        .cases
        .as_ref()
        .map(|cs| {
            cs.iter()
                .map(|(name, query)| (name.clone(), query.script()))
                .collect()
        })
        .unwrap_or_default();
    for (name, script) in &owned_scripts {
        parts.push(name.as_bytes());
        parts.push(script.as_bytes());
    }
    CacheKey::from_parts(
        Z3_VERDICT_REF_NAMESPACE,
        Z3_VERDICT_SCHEMA,
        toolchain.clone(),
        &parts,
    )
}

fn lookup_cached_law_verdict(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
) -> Result<Option<LawProofEntry>, super::cache::CacheError> {
    let Some(digest) = cache.get_ref(Z3_VERDICT_REF_NAMESPACE, key)? else {
        return Ok(None);
    };
    let Some(blob) = cache.get_blob(&digest)? else {
        return Ok(None);
    };
    if blob.schema != Z3_VERDICT_SCHEMA
        || !matches!(
            blob.kind,
            CacheArtifactKind::Z3Proof | CacheArtifactKind::Z3Refutation
        )
    {
        return Ok(None);
    }
    let entry: LawProofEntry = serde_json::from_slice(&blob.payload)
        .map_err(|e| super::cache::CacheError::Serialization(e.to_string()))?;
    if matches!(
        entry.status,
        LawProofStatus::Proved | LawProofStatus::Refuted
    ) {
        Ok(Some(entry))
    } else {
        Ok(None)
    }
}

fn store_cached_law_verdict(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
    entry: &LawProofEntry,
) -> Result<(), super::cache::CacheError> {
    let kind = match entry.status {
        LawProofStatus::Proved => CacheArtifactKind::Z3Proof,
        LawProofStatus::Refuted => CacheArtifactKind::Z3Refutation,
        LawProofStatus::Unknown | LawProofStatus::ToolError => return Ok(()),
    };
    let payload = serde_json::to_vec(entry)
        .map_err(|e| super::cache::CacheError::Serialization(e.to_string()))?;
    let lease = cache.acquire_lease(Z3_VERDICT_REF_NAMESPACE)?;
    let digest = cache.put_blob(kind, Z3_VERDICT_SCHEMA, &[], &payload)?;
    cache.put_ref(Z3_VERDICT_REF_NAMESPACE, key, digest)?;
    drop(lease);
    Ok(())
}

fn discharge(core: &CoreProgram, law: &Law) -> Result<LawProofEntry, LangError> {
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
    let mut vacuity_checked = 0_usize;
    let mut vacuous_cases = 0_usize;
    for (name, query) in cases {
        if let Some(check) = query.intermediate_safety() {
            match run_z3(&check)? {
                Z3Outcome::Unsat => {}
                Z3Outcome::ToolError(msg) => return entry(LawProofStatus::ToolError, Some(msg)),
                Z3Outcome::Sat(_) | Z3Outcome::Unknown(_) => {
                    return entry(
                        LawProofStatus::Unknown,
                        Some(format!("{name} may refuse before writing its result")),
                    );
                }
            }
        }
        match run_z3(&query.script())? {
            Z3Outcome::Unsat => {
                if let Some(prem_script) = query.premises_only_script() {
                    vacuity_checked += 1;
                    match run_z3(&prem_script)? {
                        Z3Outcome::Unsat => vacuous_cases += 1,
                        Z3Outcome::Sat(_) => {}
                        Z3Outcome::Unknown(msg) => {
                            return entry(
                                LawProofStatus::Unknown,
                                Some(format!("vacuity check inconclusive: {msg}")),
                            );
                        }
                        Z3Outcome::ToolError(msg) => {
                            return entry(LawProofStatus::ToolError, Some(msg));
                        }
                    }
                }
            }
            Z3Outcome::Sat(model) => {
                let input_names = query.input_names();
                let replay_note =
                    replay_counterexample_in_core_eval(core, &law.name, &input_names, &model)
                        .map_or(String::new(), |note| format!(" [{note}]"));
                return entry(
                    LawProofStatus::Refuted,
                    Some(format!("{name} counterexample: {model}{replay_note}")),
                );
            }
            Z3Outcome::Unknown(msg) => return entry(LawProofStatus::Unknown, Some(msg)),
            Z3Outcome::ToolError(msg) => return entry(LawProofStatus::ToolError, Some(msg)),
        }
    }
    if !cases.is_empty() && vacuity_checked == cases.len() && vacuous_cases == cases.len() {
        return entry(
            LawProofStatus::Refuted,
            Some("vacuous law: premises are unsatisfiable across all cases".into()),
        );
    }
    entry(LawProofStatus::Proved, None)
}

/// Attempts to replay a Z3 counterexample model for a scalar `ForallVal` law directly inside
/// `core_eval`.
fn replay_counterexample_in_core_eval(
    core: &CoreProgram,
    law_name: &str,
    input_names: &[String],
    model: &str,
) -> Option<String> {
    let law_decl = core.laws.iter().find(|l| l.name == law_name)?;
    let LawBody::ForallVal { params, body } = &law_decl.body else {
        return None;
    };
    let parsed = parse_z3_int_model(model);
    let mut wrapped = body.clone();
    for (idx, param) in params.iter().enumerate().rev() {
        let var_key = input_names.get(idx)?;
        let raw_val = parsed.get(var_key)?;
        let lit = model_value_to_core_expr(raw_val, &param.ty)?;
        let result_ty = wrapped.ty().clone();
        wrapped = Expr::Let {
            pat: Pat::Bind(VarId {
                id: param.id,
                name_hint: param.name.clone(),
            }),
            ty: Some(Box::new(param.ty.clone())),
            value: Box::new(lit),
            body: Box::new(wrapped),
            result_ty,
        };
    }

    let replay_core = core
        .with_tests(vec![TestDecl {
            name: "__z3_counterexample_replay".to_owned(),
            hook_binds: Vec::new(),
            body: wrapped,
        }])
        .ok()?;
    match eval_program(&replay_core) {
        EvalOutcome::Finished(Val::Bool(false)) => {
            Some("core_eval replay: confirmed false".to_owned())
        }
        EvalOutcome::Refused(reason) => {
            Some(format!("core_eval replay: confirmed refused({reason})"))
        }
        EvalOutcome::Finished(Val::Bool(true)) => {
            Some("core_eval replay: model evaluated true (abstracted)".to_owned())
        }
        EvalOutcome::Finished(_) | EvalOutcome::Incomplete { .. } => None,
    }
}

fn model_value_to_core_expr(raw: &str, ty: &TypeExpr) -> Option<Expr> {
    match ty {
        TypeExpr::Bool => Some(Expr::Bool(raw != "0" && raw != "false", CoreTy::Bool)),
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => {
            let w = IntWidth::from_type(ty);
            if let Ok(n) = raw.parse::<i128>() {
                Some(Expr::Int(n, CoreTy::Int(w)))
            } else {
                Some(Expr::BigInt(raw.to_owned(), CoreTy::Int(w)))
            }
        }
        _ => None,
    }
}

fn parse_z3_int_model(model: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut rest = model;
    while let Some(pos) = rest.find("(define-fun ") {
        rest = &rest[pos + "(define-fun ".len()..];
        let mut parts = rest.split_whitespace();
        let Some(name) = parts.next() else { break };
        if !name.starts_with('v') {
            continue;
        }
        let Some(after_sort) = rest.find("() Int ") else {
            continue;
        };
        let val_slice = rest[after_sort + "() Int ".len()..].trim_start();
        if let Some(neg) = val_slice.strip_prefix("(- ") {
            if let Some(end) = neg.find(')') {
                let digits = neg[..end].trim();
                if digits.chars().all(|c| c.is_ascii_digit()) && !digits.is_empty() {
                    out.insert(name.to_owned(), format!("-{digits}"));
                }
            }
        } else if let Some(end) = val_slice.find(')') {
            let digits = val_slice[..end].trim();
            if digits.chars().all(|c| c.is_ascii_digit()) && !digits.is_empty() {
                out.insert(name.to_owned(), digits.to_owned());
            }
        }
    }
    out
}

fn check_property(
    label: &str,
    obligation: Option<super::smt_ir::properties::Obligation>,
    expect_sat: bool,
) -> Option<String> {
    let Some(test) = obligation else {
        return Some(format!("{label} unknown (outside typed SMT fragment)"));
    };
    match run_z3(&test.query.script()) {
        Ok(Z3Outcome::Sat(_)) if expect_sat => None,
        Ok(Z3Outcome::Unsat) if !expect_sat => None,
        Ok(Z3Outcome::Unsat) => Some(format!("{label} (UNSAT)")),
        Ok(Z3Outcome::Sat(model)) => {
            let values = parse_z3_int_model(&model);
            let inputs = test
                .inputs
                .iter()
                .map(|(name, var)| format!("{name}={}", values.get(var).unwrap_or(var)))
                .collect::<Vec<_>>()
                .join(", ");
            Some(format!("{label} witness [{inputs}] {model}"))
        }
        Ok(Z3Outcome::Unknown(msg) | Z3Outcome::ToolError(msg)) => {
            Some(format!("{label} unknown ({msg})"))
        }
        Err(e) => Some(format!("{label} failed ({e})")),
    }
}

#[doc(hidden)]
#[must_use]
pub fn progress(
    core: &CoreProgram,
    m: &super::core_ir::CoreMachine,
    deadlock_free: bool,
) -> Vec<String> {
    use super::smt_ir::properties::{covered, live};
    let mut gaps = vec![];
    for r in &m.rules {
        gaps.extend(check_property(
            &format!("dead rule {}", r.name),
            live(core, m, r),
            true,
        ));
    }
    if deadlock_free {
        for state in m
            .states
            .iter()
            .filter(|s| !s.is_terminal)
            .map(|s| Some(s.name.as_str()))
            .chain(m.states.is_empty().then_some(None))
        {
            gaps.extend(check_property(
                &format!("stuck state {}", state.unwrap_or("(stateless)")),
                covered(core, m, state),
                false,
            ));
        }
    }
    gaps
}

#[doc(hidden)]
#[must_use]
pub fn noninterference(
    core: &CoreProgram,
    m: &super::core_ir::CoreMachine,
    secrets: &[String],
) -> Vec<String> {
    use super::smt_ir::properties::independent;
    let mut gaps = vec![];
    for r in &m.rules {
        for (outputs, label) in [
            (false, "enablement/timing leak"),
            (true, "public output/event leak"),
        ] {
            gaps.extend(check_property(
                &format!("{} {label}", r.name),
                independent(core, m, r, secrets, outputs),
                false,
            ));
        }
    }
    gaps
}

enum Z3Outcome {
    Unsat,
    Sat(String),
    Unknown(String),
    ToolError(String),
}

fn run_z3(smt: &str) -> Result<Z3Outcome, LangError> {
    let mut child = kayo_process::StreamingChild::spawn(
        &kayo_process::ProcessSpec::new("z3").args(["-in", "-smt2"]),
    )
    .map_err(|e| LangError::Backend {
        backend: "z3-prove",
        detail: format!("failed to spawn `z3`: {e}"),
    })?;

    let mut stdin = child.take_stdin().ok_or_else(|| LangError::Backend {
        backend: "z3-prove",
        detail: "failed to capture z3 stdin".into(),
    })?;
    let stdout = child.take_stdout().ok_or_else(|| LangError::Backend {
        backend: "z3-prove",
        detail: "failed to capture z3 stdout".into(),
    })?;
    let mut stderr = child.take_stderr().ok_or_else(|| LangError::Backend {
        backend: "z3-prove",
        detail: "failed to capture z3 stderr".into(),
    })?;

    stdin
        .write_all(format!("{smt}(check-sat)\n").as_bytes())
        .and_then(|()| stdin.flush())
        .map_err(|e| LangError::Backend {
            backend: "z3-prove",
            detail: e.to_string(),
        })?;

    let mut reader = BufReader::new(stdout);
    let mut first_line_buf = String::new();
    let _ = reader.read_line(&mut first_line_buf);
    let first_line = first_line_buf.trim().to_owned();

    if first_line == "sat" {
        let _ = stdin.write_all(b"(get-model)\n");
        let _ = stdin.flush();
    }
    drop(stdin);

    let model = if first_line == "sat" {
        let mut rest = String::new();
        let _ = reader.read_to_string(&mut rest);
        rest.lines().collect::<Vec<_>>().join(" ").trim().to_owned()
    } else {
        let mut drain = String::new();
        let _ = reader.read_to_string(&mut drain);
        String::new()
    };

    let mut stderr_text = String::new();
    let _ = stderr.read_to_string(&mut stderr_text);
    let status = child.wait().map_err(|e| LangError::Backend {
        backend: "z3-prove",
        detail: e.to_string(),
    })?;

    let stderr_trimmed = stderr_text.trim();
    if !stderr_trimmed.is_empty() {
        return Ok(Z3Outcome::ToolError(format!(
            "z3 stderr: {stderr_trimmed}"
        )));
    }
    if first_line.starts_with("(error") {
        return Ok(Z3Outcome::ToolError(format!("z3 error: {first_line}")));
    }
    if !status.success() {
        return Ok(Z3Outcome::ToolError(format!(
            "z3 exited with status {status}: {first_line}"
        )));
    }

    match first_line.as_str() {
        "unsat" => Ok(Z3Outcome::Unsat),
        "sat" => Ok(Z3Outcome::Sat(model)),
        "unknown" => Ok(Z3Outcome::Unknown("unknown".to_owned())),
        other => Ok(Z3Outcome::ToolError(format!(
            "unexpected z3 output: {other}"
        ))),
    }
}

/// Z3 reachability verdict for a depth-2 consecutive machine rule window `(rule_a -> rule_b)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RuleWindowProofStatus {
    /// Provably unreachable (`unsat` under sound scalar-tape frame projection & priority shadowing).
    Unreachable,
    /// Unabstracted `sat` model suggesting reachability (advisory hint, never treated as proof).
    ReachableHint,
    /// Outside SMT fragment, UF-abstracted `sat`, or solver returned `unknown` / unavailable.
    Unknown,
}

/// Checks whether consecutive rule window `(rule_a -> rule_b)` in `machine` is provably
/// unreachable using sound scalar-tape frame projection, `WhereClause::Emit` ignoring, and
/// higher-priority rule shadowing (Invariant I-8).
#[must_use]
pub fn check_rule_window_reachability(
    core: &CoreProgram,
    machine: &str,
    rule_a: &str,
    rule_b: &str,
) -> (RuleWindowProofStatus, String) {
    let schema = crate::lang::coverage::CoverageSchema::from_program(core);
    let (Some(&id_a), Some(&id_b)) = (
        schema.rule_index.get(&(machine.to_owned(), rule_a.to_owned())),
        schema.rule_index.get(&(machine.to_owned(), rule_b.to_owned())),
    ) else {
        return (
            RuleWindowProofStatus::Unknown,
            format!("unknown rule in `{machine}`: `{rule_a}` or `{rule_b}`"),
        );
    };
    if !schema.static_rule_windows.contains(&(id_a, id_b)) {
        return (
            RuleWindowProofStatus::Unreachable,
            "statically incompatible machine typestates".to_owned(),
        );
    }
    let Some((query, abstracted)) =
        super::smt_ir::lower_rule_window(core, machine, rule_a, rule_b)
    else {
        return (
            RuleWindowProofStatus::Unknown,
            "rule window outside scalar-projected SMT fragment".to_owned(),
        );
    };
    if query.contradictory() {
        return (
            RuleWindowProofStatus::Unreachable,
            "contradictory scalar guards".to_owned(),
        );
    }
    let Some(script) = query.premises_only_script() else {
        return (
            RuleWindowProofStatus::Unknown,
            "no SMT guards generated for rule window".to_owned(),
        );
    };
    if !z3_available() {
        return (
            RuleWindowProofStatus::Unknown,
            "z3 binary not available on PATH".to_owned(),
        );
    }
    match run_z3(&script) {
        Ok(Z3Outcome::Unsat) => (
            RuleWindowProofStatus::Unreachable,
            if abstracted {
                "proved unreachable by Z3 (sound scalar-tape projection)".to_owned()
            } else {
                "proved unreachable by Z3".to_owned()
            },
        ),
        Ok(Z3Outcome::Sat(model)) => {
            if abstracted {
                // Invariant I-8: UF-abstracted or scalar-projected SAT models are NEVER verified
                // witnesses — return Unknown so downstream never trusts a spurious UF model!
                (
                    RuleWindowProofStatus::Unknown,
                    "UF/projected SAT model rejected (not a verified witness)".to_owned(),
                )
            } else {
                (
                    RuleWindowProofStatus::ReachableHint,
                    format!("reachable hint: {model}"),
                )
            }
        }
        Ok(Z3Outcome::Unknown(msg)) => (RuleWindowProofStatus::Unknown, format!("z3 unknown: {msg}")),
        Ok(Z3Outcome::ToolError(msg)) => {
            (RuleWindowProofStatus::Unknown, format!("z3 tool error: {msg}"))
        }
        Err(err) => (RuleWindowProofStatus::Unknown, format!("z3 failed: {err}")),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedRuleWindowVerdict {
    status: RuleWindowProofStatus,
    detail: String,
}

/// Cached version of [`check_rule_window_reachability`] keyed by the machine's transitive World-1
/// digest, `(machine, rule_a, rule_b)`, and live `z3_version` + `Z3_ENC_VERSION`.
///
/// Reuses `cache` when provided; falls back to direct Z3 execution when `cache` is `None`.
#[must_use]
pub fn check_rule_window_reachability_cached(
    core: &CoreProgram,
    table: &CoreDigestTable,
    machine: &str,
    rule_a: &str,
    rule_b: &str,
    cache: Option<&dyn ArtifactCache>,
    toolchain: &ToolchainId,
) -> (RuleWindowProofStatus, String) {
    let Some(cache) = cache else {
        return check_rule_window_reachability(core, machine, rule_a, rule_b);
    };
    let z3_ver = z3_version().unwrap_or_else(|| "none".to_owned());
    let mach_digest = table
        .defs
        .get(&(DeclNamespace::Machine, machine.to_owned()))
        .map_or_else(
            || table.world1_digest.as_bytes().to_vec(),
            |d| d.transitive.as_bytes().to_vec(),
        );
    let rlimit_bytes = Z3_DEFAULT_RLIMIT.to_le_bytes();
    let enc_bytes = Z3_ENC_VERSION.to_le_bytes();
    let key = CacheKey::from_parts(
        Z3_RULE_WINDOW_REF_NAMESPACE,
        Z3_RULE_WINDOW_SCHEMA,
        toolchain.clone(),
        &[
            DOMAIN_Z3_RULE_WINDOW_KEY,
            &mach_digest,
            machine.as_bytes(),
            rule_a.as_bytes(),
            rule_b.as_bytes(),
            z3_ver.as_bytes(),
            &enc_bytes,
            &rlimit_bytes,
        ],
    );
    if let Ok(Some(digest)) = cache.get_ref(Z3_RULE_WINDOW_REF_NAMESPACE, &key)
        && let Ok(Some(blob)) = cache.get_blob(&digest)
        && blob.kind == CacheArtifactKind::Z3Proof
        && blob.schema == Z3_RULE_WINDOW_SCHEMA
        && let Ok(cached) = serde_json::from_slice::<CachedRuleWindowVerdict>(&blob.payload)
    {
        return (cached.status, cached.detail);
    }

    let (status, detail) = check_rule_window_reachability(core, machine, rule_a, rule_b);
    let payload = CachedRuleWindowVerdict {
        status,
        detail: detail.clone(),
    };
    if let Ok(bytes) = serde_json::to_vec(&payload)
        && let Ok(lease) = cache.acquire_lease(Z3_RULE_WINDOW_REF_NAMESPACE)
    {
        if let Ok(digest) =
            cache.put_blob(CacheArtifactKind::Z3Proof, Z3_RULE_WINDOW_SCHEMA, &[], &bytes)
        {
            let _ = cache.put_ref(Z3_RULE_WINDOW_REF_NAMESPACE, &key, digest);
        }
        drop(lease);
    }
    (status, detail)
}

/// Returns `true` if `expr` references the given World-1 symbol name (function, machine,
/// qualified namespace, or type constructor), preventing vacuous unrelated laws like
/// `law trivial: true;` from claiming `standing = "proved"` on an unrelated waiver.
fn expr_references_symbol(expr: &Expr, symbol: &str) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            callee == symbol || args.iter().any(|a| expr_references_symbol(a, symbol))
        }
        Expr::QualCall { ns, op, args, .. } => {
            ns == symbol
                || op == symbol
                || args
                    .as_deref()
                    .is_some_and(|es| es.iter().any(|a| expr_references_symbol(a, symbol)))
        }
        Expr::MachineInit {
            machine, fields, ..
        }
        | Expr::MachineRun {
            machine, fields, ..
        } => machine == symbol || fields.iter().any(|(_, e)| expr_references_symbol(e, symbol)),
        Expr::Let { value, body, .. } => {
            expr_references_symbol(value, symbol) || expr_references_symbol(body, symbol)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            expr_references_symbol(cond, symbol)
                || expr_references_symbol(then_br, symbol)
                || expr_references_symbol(else_br, symbol)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_references_symbol(scrutinee, symbol)
                || arms.iter().any(|(_, b)| expr_references_symbol(b, symbol))
        }
        Expr::Some(e, _)
        | Expr::Ok(e, _)
        | Expr::Err(e, _)
        | Expr::Try(e, _, _)
        | Expr::Unary { expr: e, .. }
        | Expr::Field { base: e, .. }
        | Expr::Coerce { value: e, .. }
        | Expr::IsPat { expr: e, .. } => expr_references_symbol(e, symbol),
        Expr::Tuple(a, b, _)
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::ListCons { head: a, tail: b, .. } => {
            expr_references_symbol(a, symbol) || expr_references_symbol(b, symbol)
        }
        Expr::List(es, _) => es.iter().any(|e| expr_references_symbol(e, symbol)),
        Expr::MethodCall {
            base,
            method,
            args,
            ..
        } => {
            method == symbol
                || expr_references_symbol(base, symbol)
                || args.iter().any(|a| expr_references_symbol(a, symbol))
        }
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => {
            enum_name == symbol
                || variant == symbol
                || fields.iter().any(|(_, e)| expr_references_symbol(e, symbol))
        }
        Expr::StructLit { name, fields, .. } => {
            name == symbol || fields.iter().any(|(_, e)| expr_references_symbol(e, symbol))
        }
        Expr::ListFold {
            list, init, body, ..
        } => {
            expr_references_symbol(list, symbol)
                || expr_references_symbol(init, symbol)
                || expr_references_symbol(body, symbol)
        }
        Expr::Quantifier { pred, .. } => expr_references_symbol(pred, symbol),
        Expr::Assert { cond, rest, .. } => {
            expr_references_symbol(cond, symbol)
                || rest
                    .as_deref()
                    .is_some_and(|m| expr_references_symbol(m, symbol))
        }
        _ => false,
    }
}

/// Checks whether `law_name` qualifies for `standing = "proved"` on a `[[waiver]]` targeting
/// `target_machine` / `target_fn` (Invariant I-8).
///
/// Strictly requires:
/// 1. Target relevance (no unrelated `law trivial: true;` and no cross-machine inheritance across
///    `refines`/`override`: `LawBody::Steps { machine, .. }` MUST match `target_machine`), AND
/// 2. EITHER a kernel-verified zero-`sorry` Lean theorem (`status == "proved" && zero_sorry`), OR
///    a non-vacuous Z3 `status == "proved"` verdict (with an accompanying `_init` / `_base` proof
///    for inductive `LawBody::Steps` laws).
///
/// NEVER accepts `QuickCheck` PBT (`obligations::Check::Passed`) or `LawBody::Runs`.
#[must_use]
pub fn is_law_proved_for_waiver_target(
    core: &CoreProgram,
    law_name: &str,
    target_machine: Option<&str>,
    target_fn: Option<&str>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> bool {
    let core_law = core.laws.iter().find(|l| l.name == law_name);

    // Check target relevance when a specific machine or function target is waived.
    let target_relevant = |law: &super::core_ir::LawDecl| -> bool {
        if let Some(tm) = target_machine {
            match &law.body {
                LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
                    return machine == tm;
                }
                LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } => {
                    return expr_references_symbol(e, tm);
                }
            }
        }
        if let Some(tf) = target_fn {
            match &law.body {
                LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } => {
                    return expr_references_symbol(e, tf);
                }
                LawBody::Steps { body, .. } => return expr_references_symbol(body, tf),
                LawBody::Runs { .. } => return false,
            }
        }
        true
    };

    // 1. Kernel-verified Lean theorem (`zero_sorry == true`, `status == "proved"`).
    if lean_theorems
        .iter()
        .any(|t| t.theorem_name == law_name && t.status == "proved" && t.zero_sorry)
    {
        if let Some(law) = core_law {
            return target_relevant(law);
        }
        // External Lean theorem without a matching World-1 `law`: check symbol mention when scoped.
        if let Some(tm) = target_machine {
            return law_name.contains(tm)
                || law_name.to_ascii_lowercase().contains(&tm.to_ascii_lowercase());
        }
        if let Some(tf) = target_fn {
            return law_name.contains(tf)
                || law_name.to_ascii_lowercase().contains(&tf.to_ascii_lowercase());
        }
        return true;
    }

    // 2. Non-vacuous Z3 `status == "proved"` row (must NOT be an ungrounded `Steps` invariant).
    let z3_proved = z3_laws
        .iter()
        .any(|l| l.law_name == law_name && l.status == "proved");
    if !z3_proved {
        return false;
    }
    let Some(law) = core_law else {
        return false;
    };
    if !target_relevant(law) {
        return false;
    }
    match &law.body {
        LawBody::Expr(_) | LawBody::ForallVal { .. } => true,
        LawBody::Steps { .. } => {
            // Invariant I-8: A 1-step `M::steps` law proves transition preservation only;
            // to grant `standing = "proved"` for unreachability, it must also be backed by a
            // separate base-case law (`<law_name>_init` or `<law_name>_base`) proved by Z3!
            let init_names = [format!("{law_name}_init"), format!("{law_name}_base")];
            z3_laws
                .iter()
                .any(|l| init_names.contains(&l.law_name) && l.status == "proved")
        }
        LawBody::Runs { .. } => false,
    }
}

/// Checks whether `law_name` qualifies for `standing = "proved"` on an unscoped `[[waiver]]`
/// (Invariant I-8). Prefer [`is_law_proved_for_waiver_target`] whenever a machine/function scope
/// is known so unrelated laws cannot grant `standing = "proved"`.
#[must_use]
pub fn is_law_proved_for_waiver(
    core: &CoreProgram,
    law_name: &str,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> bool {
    is_law_proved_for_waiver_target(core, law_name, None, None, z3_laws, lean_theorems)
}

#[cfg(test)]
mod tests {
    use super::{
        LawProofStatus, prove_core_laws_with_z3, prove_core_laws_with_z3_cached, z3_available,
        z3_version,
    };
    use crate::lang::cache::{MemoryCache, ToolchainId};
    use crate::lang::elaborate_spec;

    #[test]
    fn inconclusive_bounds_produce_warnings() {
        use super::Z3Outcome;
        let core = elaborate_spec("test t { true }").expect("fixture");
        let mut report = prove_core_laws_with_z3(&core).expect("empty plan");
        for (result, reason) in [
            (Z3Outcome::Unknown("resource limit".into()), "unknown"),
            (Z3Outcome::ToolError("solver failed".into()), "tool error"),
        ] {
            report.record_bound("fn f", "U8::Add".into(), result);
            let warning = report.bounds_warnings.last().expect("warning");
            assert!(warning.counterexample.starts_with(reason));
        }
        assert_eq!(report.bounds_warnings.len(), 2);
        assert_eq!(report.bounds_safe, 0);
    }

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
        assert!(z3_version().is_some());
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

    #[test]
    fn vacuous_law_refused_counterexample_replayed_and_z3_cas_caches_only_proved_and_refuted() {
        if !z3_available() {
            return;
        }
        // 1. Vacuous implication law must NOT be reported Proved.
        let vacuous = elaborate_spec(
            "law impossible: forall x: Int . (x > 5 && x < 3) ==> (1 == 2);",
        )
        .expect("vacuous");
        let vac_rep = prove_core_laws_with_z3(&vacuous).expect("z3 vacuous");
        assert_eq!(vac_rep.laws[0].status, LawProofStatus::Refuted);
        assert!(
            vac_rep.laws[0]
                .detail
                .as_deref()
                .is_some_and(|d| d.contains("vacuous"))
        );

        // 2. Counterexample replays in core_eval + Z3 CAS.
        let core = elaborate_spec(
            r"
            law good_add: forall x: Int . x + 0 == x;
            law bad_gt: forall x: Int . x > 10;
            ",
        )
        .expect("laws");
        let cache = MemoryCache::new();
        let tc = ToolchainId::dev();

        let first = prove_core_laws_with_z3_cached(&core, &cache, &tc).expect("first z3");
        assert_eq!(first.proved, 1);
        assert_eq!(first.refuted, 1);
        assert_eq!(first.cache_hits, 0);
        let bad = first.laws.iter().find(|l| l.name == "bad_gt").expect("bad_gt");
        assert!(
            bad.detail
                .as_deref()
                .is_some_and(|d| d.contains("core_eval replay: confirmed false")),
            "expected CoreEval counterexample replay confirmation, got {:?}",
            bad.detail
        );

        // Second call hits CAS for both Proved and Refuted verdicts.
        let second = prove_core_laws_with_z3_cached(&core, &cache, &tc).expect("second z3");
        assert_eq!(second.cache_hits, 2);
        assert_eq!(second.laws, first.laws);

        // Toolchain change misses CAS cleanly.
        let tc2 = ToolchainId::dev().with_z3_version("Z3 version 9.99.9");
        let third = prove_core_laws_with_z3_cached(&core, &cache, &tc2).expect("third z3");
        assert_eq!(third.cache_hits, 0);
    }
}
