//! `trust-ledger.toml`: the 3-column accountability ledger of a sign-off.
//!
//! - **Proved**: theorems accepted by one comparator run (with its kernels and 6-tuple), plus
//!   premises upgraded by a sidecar discharge theorem accepted in that same run.
//! - **Assumed**: unproved `premise`s and executable hooks of the
//!   [`SliceProfile::TrustLedger`] slice. Hooks reached only through a signature, and
//!   declarations of dependencies that no root uses, never appear.
//! - **Anchored**: external-world `[[anchor]]` records, marked stale mechanically when the
//!   recorded stage pin, external digest, or toolchain no longer matches.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use kayo_dsl::lang::core_ir::{DeclKey, DeclNamespace};
use kayo_dsl::lang::slice::SliceProfile;
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::comparator_gate::{ChainSpec, ComparatorRun, SixView};
use crate::v2_pkg::{LoadedPackage, b3, b3_bytes, edge_names};

/// Ledger schema identifier.
pub const LEDGER_SCHEMA: &str = "kayo-v2-trust-ledger";

/// Empirical anchor kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum AnchorKind {
    /// Byte equality of emitted artifacts.
    Emitted,
    /// Differential testing against external code.
    Differential,
    /// Replay of recorded external traces.
    Replay,
    /// Encode/decode round trip of external artifacts.
    Roundtrip,
}

/// One `[[anchor]]` record as written by its author.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnchorSpec {
    /// Anchor name.
    pub name: String,
    /// Anchor kind.
    pub kind: AnchorKind,
    /// Stage key the anchor attaches to (`world1`, `<tag>:<name>`, `six_tuple`,
    /// `stmt`, or `theorem:<Name>`).
    pub stage: String,
    /// Stage pin recorded when the anchor was measured.
    pub stage_pin: String,
    /// External artifact identity.
    pub external: String,
    /// External artifact digest (`blake3:<hex>`).
    pub external_digest: String,
    /// External toolchain identity.
    pub toolchain: String,
    /// Optional file (relative to the anchor file) re-hashed against `external_digest`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub external_path: Option<String>,
    /// Optional file (relative to the anchor file) whose trimmed contents must equal
    /// `toolchain`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub toolchain_file: Option<String>,
    /// Observed interface members.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub observes: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AnchorFile {
    #[serde(default)]
    anchor: Vec<AnchorSpec>,
}

/// An anchor file together with the directory its relative paths resolve against.
pub struct LoadedAnchors {
    dir: PathBuf,
    specs: Vec<AnchorSpec>,
}

/// Reads one `anchor.toml`.
///
/// # Errors
/// Returns [`CliError`] for unreadable or malformed files.
pub fn load_anchors(path: &Path) -> Result<LoadedAnchors, CliError> {
    let text = fs::read_to_string(path)?;
    let file: AnchorFile = toml::from_str(&text)
        .map_err(|e| CliError::InvalidArgument(format!("{}: {e}", path.display())))?;
    Ok(LoadedAnchors {
        dir: path.parent().map(Path::to_path_buf).unwrap_or_default(),
        specs: file.anchor,
    })
}

/// Ledger entry of the Proved column.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ProvedEntry {
    /// Theorem or premise name.
    pub name: String,
    /// `theorem` or `sidecar-premise`.
    pub kind: String,
    /// `<passed>/<total>` kernels.
    pub kernel_score: String,
    /// Kernels that accepted the run.
    pub kernels: Vec<String>,
    /// Per-theorem statement digest.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stmt_digest: Option<String>,
    /// Discharge theorem (sidecar premises).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub discharged_by: Option<String>,
    /// Proof theorem (sidecar premises).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proof: Option<String>,
}

/// Ledger entry of the Assumed column.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AssumedEntry {
    /// Premise or hook name.
    pub name: String,
    /// `premise` or `hook`.
    pub kind: String,
    /// Owning package (or `chain` for gate premises).
    pub package: String,
    /// Owning module.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub module: String,
    /// Owning `law_group`, for group members.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub law_group: Option<String>,
    /// Hook operations.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub ops: Vec<String>,
    /// Typed edges reaching the declaration from the roots.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub edges: Vec<String>,
    /// Interface digest.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub def_interface: Option<String>,
    /// Semantic digest.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub def_semantic: Option<String>,
    /// How the premise enters the statements (gate premises).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub form: Option<String>,
}

/// Ledger entry of the Anchored column.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AnchoredEntry {
    /// Anchor name.
    pub name: String,
    /// Anchor kind.
    pub kind: AnchorKind,
    /// Stage key.
    pub stage: String,
    /// Recorded stage pin.
    pub stage_pin: String,
    /// Current stage pin (absent when the stage is unknown).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub current_stage_pin: Option<String>,
    /// External artifact identity.
    pub external: String,
    /// Recorded external digest.
    pub external_digest: String,
    /// Re-hashed external digest.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub current_external_digest: Option<String>,
    /// Recorded toolchain.
    pub toolchain: String,
    /// Current toolchain.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub current_toolchain: Option<String>,
    /// Observed interface members.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub observes: Vec<String>,
    /// Whether every recomputable pin still matches.
    pub fresh: bool,
    /// Mechanical staleness reasons.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub stale: Vec<String>,
}

/// Column counts.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct LedgerSummary {
    /// Proved entries.
    pub proved: usize,
    /// Assumed entries.
    pub assumed: usize,
    /// Anchored entries.
    pub anchored: usize,
    /// Stale anchored entries.
    pub anchored_stale: usize,
}

/// The complete `trust-ledger.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TrustLedger {
    /// Schema identifier.
    pub schema: &'static str,
    /// Schema version.
    pub fmt_ver: u16,
    /// Subject of the sign-off (package name and/or gate configuration).
    pub subject: String,
    /// `accepted`, `rejected`, or `unverified` (no comparator run).
    pub verdict: String,
    /// World-1 digest of the package.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub world1_digest: Option<String>,
    /// Semantic digest of the trust-ledger slice.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub trust_slice_digest: Option<String>,
    /// Comparator configuration.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub comparator: Option<String>,
    /// Column counts.
    pub summary: LedgerSummary,
    /// Frozen 6-tuple of the comparator run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub six_tuple: Option<SixView>,
    /// Proved column.
    pub proved: Vec<ProvedEntry>,
    /// Assumed column.
    pub assumed: Vec<AssumedEntry>,
    /// Anchored column.
    pub anchored: Vec<AnchoredEntry>,
}

impl TrustLedger {
    /// Deterministic TOML rendering.
    ///
    /// # Errors
    /// Returns [`CliError`] on serialization failure.
    pub fn to_toml(&self) -> Result<String, CliError> {
        let body = toml::to_string(self)
            .map_err(|e| CliError::InvalidArgument(format!("trust-ledger.toml: {e}")))?;
        Ok(format!(
            "# kayo trust-ledger v1: Proved (kernel-checked) | Assumed (premise, executed hook) | Anchored (empirical).\n{body}"
        ))
    }
}

/// Inputs of [`build_ledger`].
pub struct LedgerInputs<'a> {
    /// Elaborated package, if any.
    pub package: Option<&'a LoadedPackage>,
    /// Slice roots of the package.
    pub roots: &'a [DeclKey],
    /// Comparator run, if any.
    pub comparator: Option<&'a ComparatorRun>,
    /// Package premise to discharge theorem (`--discharge PREMISE=THEOREM`).
    pub discharges: &'a BTreeMap<String, String>,
    /// Anchor files.
    pub anchors: &'a [LoadedAnchors],
}

/// Stage pins available to anchors.
#[must_use]
pub fn stage_pins(
    package: Option<&LoadedPackage>,
    comparator: Option<&ComparatorRun>,
) -> BTreeMap<String, String> {
    let mut pins = BTreeMap::new();
    if let Some(pkg) = package {
        pins.insert("world1".to_owned(), b3(&pkg.table.world1_digest));
        for (key, d) in &pkg.table.defs {
            pins.insert(crate::v2_pkg::stage_key(key), b3(&d.transitive));
        }
    }
    if let Some(run) = comparator {
        if let Some(six) = &run.six_tuple {
            pins.insert("six_tuple".to_owned(), six.digest.clone());
            pins.insert("stmt".to_owned(), six.stmt_digest.clone());
        }
        for (thm, d) in &run.theorem_stmt_digests {
            pins.insert(format!("theorem:{thm}"), d.clone());
        }
    }
    pins
}

fn evaluate_anchor(
    spec: &AnchorSpec,
    dir: &Path,
    pins: &BTreeMap<String, String>,
) -> AnchoredEntry {
    let mut stale = Vec::new();
    let current_stage_pin = pins.get(&spec.stage).cloned();
    match &current_stage_pin {
        None => stale.push(format!("stage `{}` not found", spec.stage)),
        Some(cur) if *cur != spec.stage_pin => stale.push("stage_pin changed".to_owned()),
        Some(_) => {}
    }
    let current_external_digest = spec.external_path.as_ref().map(|rel| {
        fs::read(dir.join(rel)).map_or_else(|_| format!("missing:{rel}"), |b| b3_bytes(&b))
    });
    if let Some(cur) = &current_external_digest
        && *cur != spec.external_digest
    {
        stale.push("external_digest changed".to_owned());
    }
    let current_toolchain = spec.toolchain_file.as_ref().map(|rel| {
        fs::read_to_string(dir.join(rel))
            .map_or_else(|_| format!("missing:{rel}"), |s| s.trim().to_owned())
    });
    if let Some(cur) = &current_toolchain
        && *cur != spec.toolchain
    {
        stale.push("toolchain changed".to_owned());
    }
    AnchoredEntry {
        name: spec.name.clone(),
        kind: spec.kind,
        stage: spec.stage.clone(),
        stage_pin: spec.stage_pin.clone(),
        current_stage_pin,
        external: spec.external.clone(),
        external_digest: spec.external_digest.clone(),
        current_external_digest,
        toolchain: spec.toolchain.clone(),
        current_toolchain,
        observes: spec.observes.clone(),
        fresh: stale.is_empty(),
        stale,
    }
}

fn package_assumed(pkg: &LoadedPackage, roots: &[DeclKey]) -> Result<Vec<AssumedEntry>, CliError> {
    let keys = pkg.core.slice_keys(roots, SliceProfile::TrustLedger);
    let ledger = pkg.core.try_slice(roots, SliceProfile::TrustLedger)?;
    let reach = pkg.table.reach(roots, SliceProfile::TrustLedger.follows());
    let mut out = Vec::new();
    let entry = |key: &DeclKey, name: String, kind: &str| {
        let qual = pkg.table.qual_key(key);
        let digest = pkg.table.get(key);
        AssumedEntry {
            name,
            kind: kind.to_owned(),
            package: qual.map_or_else(|| pkg.name.clone(), |q| pkg.pkg_label(q).to_owned()),
            module: qual.map(|q| q.module.clone()).unwrap_or_default(),
            law_group: None,
            ops: Vec::new(),
            edges: reach.get(key).map(|e| edge_names(*e)).unwrap_or_default(),
            def_interface: digest.map(|d| b3(&d.interface)),
            def_semantic: digest.map(|d| b3(&d.semantic)),
            form: None,
        }
    };
    for hook in &ledger.hooks {
        let key = (DeclNamespace::Effect, hook.name.clone());
        if keys.contains(&key) {
            let mut e = entry(&key, hook.name.clone(), "hook");
            e.ops = hook.fns.iter().map(|f| f.name.clone()).collect();
            out.push(e);
        }
    }
    for law in &ledger.laws {
        let key = (DeclNamespace::Law, law.name.clone());
        if law.is_premise && keys.contains(&key) {
            out.push(entry(&key, law.name.clone(), "premise"));
        }
    }
    for group in &ledger.law_groups {
        let key = (DeclNamespace::LawGroup, group.name.clone());
        if !keys.contains(&key) {
            continue;
        }
        for law in group.laws.iter().filter(|l| l.is_premise) {
            let mut e = entry(&key, law.name.clone(), "premise");
            e.law_group = Some(group.name.clone());
            out.push(e);
        }
    }
    Ok(out)
}

fn chain_assumed(chain: &ChainSpec, discharged: &BTreeSet<String>) -> Vec<AssumedEntry> {
    chain
        .premise
        .iter()
        .filter(|p| !discharged.contains(&p.name))
        .map(|p| AssumedEntry {
            name: p.name.clone(),
            kind: "premise".to_owned(),
            package: "chain".to_owned(),
            module: String::new(),
            law_group: None,
            ops: Vec::new(),
            edges: Vec::new(),
            def_interface: None,
            def_semantic: None,
            form: p.form.clone(),
        })
        .collect()
}

/// Proved entries of an accepted run: every theorem, plus each chain premise whose sidecar
/// `thm_e2e_discharged` (and stated proof) was accepted in this same run.
fn comparator_proved(run: &ComparatorRun) -> (Vec<ProvedEntry>, BTreeSet<String>) {
    let mut proved = Vec::new();
    let mut discharged = BTreeSet::new();
    if run.accepted {
        for thm in &run.theorem_names {
            proved.push(ProvedEntry {
                name: thm.clone(),
                kind: "theorem".to_owned(),
                kernel_score: run.kernel_score.clone(),
                kernels: run.kernels_passed.clone(),
                stmt_digest: run.theorem_stmt_digests.get(thm).cloned(),
                discharged_by: None,
                proof: None,
            });
        }
        for sidecar in &run.chain.sidecar {
            let theorem = ChainSpec::discharge_theorem(sidecar);
            let proof = run
                .chain
                .premise
                .iter()
                .find(|p| p.name == sidecar.discharges)
                .and_then(|p| p.proof.clone());
            let proof_ok = proof.as_deref().is_none_or(|p| run.accepted_theorem(p));
            if run.accepted_theorem(&theorem) && proof_ok {
                discharged.insert(sidecar.discharges.clone());
                proved.push(ProvedEntry {
                    name: sidecar.discharges.clone(),
                    kind: "sidecar-premise".to_owned(),
                    kernel_score: run.kernel_score.clone(),
                    kernels: run.kernels_passed.clone(),
                    stmt_digest: None,
                    discharged_by: Some(theorem),
                    proof,
                });
            }
        }
    }
    (proved, discharged)
}

/// Builds the ledger.
///
/// # Errors
/// Returns [`CliError`] when the trust-ledger slice fails to reseal.
pub fn build_ledger(inputs: &LedgerInputs<'_>) -> Result<TrustLedger, CliError> {
    let run = inputs.comparator;
    let (mut proved, discharged) = run.map(comparator_proved).unwrap_or_default();
    let mut assumed = Vec::new();
    if let Some(pkg) = inputs.package {
        for e in package_assumed(pkg, inputs.roots)? {
            let theorem = (e.kind == "premise")
                .then(|| inputs.discharges.get(&e.name))
                .flatten();
            match (theorem, run) {
                (Some(thm), Some(r)) if r.accepted_theorem(thm) => proved.push(ProvedEntry {
                    name: e.name.clone(),
                    kind: "sidecar-premise".to_owned(),
                    kernel_score: r.kernel_score.clone(),
                    kernels: r.kernels_passed.clone(),
                    stmt_digest: r.theorem_stmt_digests.get(thm).cloned(),
                    discharged_by: Some(thm.clone()),
                    proof: None,
                }),
                _ => assumed.push(e),
            }
        }
    }
    if let Some(run) = run {
        assumed.extend(chain_assumed(&run.chain, &discharged));
    }
    let pins = stage_pins(inputs.package, run);
    let mut anchored: Vec<AnchoredEntry> = inputs
        .anchors
        .iter()
        .flat_map(|a| a.specs.iter().map(|s| evaluate_anchor(s, &a.dir, &pins)))
        .collect();
    proved.sort_by(|a, b| (&a.kind, &a.name).cmp(&(&b.kind, &b.name)));
    assumed.sort_by(|a, b| {
        (&a.kind, &a.package, &a.module, &a.law_group, &a.name)
            .cmp(&(&b.kind, &b.package, &b.module, &b.law_group, &b.name))
    });
    anchored.sort_by(|a, b| (&a.name, &a.stage).cmp(&(&b.name, &b.stage)));
    let mut subject = Vec::new();
    if let Some(pkg) = inputs.package {
        subject.push(pkg.name.clone());
    }
    if let Some(run) = run {
        subject.push(run.config.clone());
    }
    let verdict = match run {
        None => "unverified",
        Some(r) if r.accepted => "accepted",
        Some(_) => "rejected",
    };
    let trust_slice_digest = match inputs.package {
        Some(pkg) => Some(
            pkg.core
                .try_slice(inputs.roots, SliceProfile::TrustLedger)?
                .semantic_digest
                .clone(),
        ),
        None => None,
    };
    Ok(TrustLedger {
        schema: LEDGER_SCHEMA,
        fmt_ver: 1,
        subject: subject.join(" + "),
        verdict: verdict.to_owned(),
        world1_digest: inputs.package.map(|p| b3(&p.table.world1_digest)),
        trust_slice_digest,
        comparator: run.map(|r| r.config.clone()),
        summary: LedgerSummary {
            proved: proved.len(),
            assumed: assumed.len(),
            anchored: anchored.len(),
            anchored_stale: anchored.iter().filter(|a| !a.fresh).count(),
        },
        six_tuple: run.and_then(|r| r.six_tuple.clone()),
        proved,
        assumed,
        anchored,
    })
}
