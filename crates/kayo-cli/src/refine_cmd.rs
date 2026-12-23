//! `kayo refine`: elaborate a v2 package, tree-shake it per backend, pin its imports, optionally
//! emit and verify `kayo2lean v2`, and optionally run a 6-kernel `lake comparator` gate.
//!
//! The subject is either a `.kayo` package (file, directory, or `kayo.toml`) or a Lean v2
//! comparator gate JSON such as `lean/kayo-v2-showcase/comparator-showcase.json`; a package can
//! also attach a gate with `--comparator`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_cas_core::v2::ObligationKey;
use kayo_dsl::lang::backend::lean::audit::{PARANOID_CHECKERS, verify_refine_challenge};
use kayo_dsl::lang::backend::lean::v2::{
    SidecarDischarge, V2Options, V2Package, emit_v2_package, sidecar_theorem, write_v2_package,
};
use kayo_dsl::lang::core_ir::{DeclKey, DeclNamespace, TypeExpr};
use kayo_dsl::lang::instantiate::InstantiationSpec;
use kayo_dsl::lang::slice::SliceProfile;
use serde::Serialize;

use crate::CliError;
use crate::adequacy_cmd::{AdequacyView, Q7Source, harness_q7, run_adequacy};
use crate::chain_html::ChainGraph;
use crate::comparator_gate::{
    ComparatorRun, RECEIPT_STATUS, SixView, read_v2_manifest, run_gate, sandbox_problem,
    scrub_paths,
};
use crate::trust_ledger::{LedgerInputs, build_ledger};
use crate::v2_pkg::{LoadedPackage, PinView, b3, load_package, stage_key};

/// Subject selection shared by `kayo refine` and `kayo sign-off`.
#[derive(Debug, Clone, Args)]
pub struct SubjectArgs {
    /// `.kayo` file, package directory, `kayo.toml`, or Lean v2 comparator JSON.
    pub path: PathBuf,
    /// Restrict the slice roots to one refinement.
    #[arg(long)]
    pub refinement: Option<String>,
    /// The package's own `kayo2lean v2` gate (`comparator.json` beside `kayo-v2.toml`), or a
    /// saved `--json` receipt (never accepted).
    #[arg(long)]
    pub comparator: Option<PathBuf>,
    /// Require all 6 kernels (`--paranoid=false` opts out; `kayo sign-off` defaults to `true`,
    /// `kayo refine` to `false`).
    #[arg(long, num_args = 0..=1, default_missing_value = "true", value_name = "BOOL")]
    pub paranoid: Option<bool>,
    /// Upgrade package premise PREMISE when THEOREM is its frozen sidecar theorem in the
    /// package's own gate and is accepted in the same run.
    #[arg(long = "discharge", value_name = "PREMISE=THEOREM")]
    pub discharge: Vec<String>,
}

/// Command-line arguments for `kayo refine`.
#[derive(Debug, Args)]
pub struct RefineArgs {
    /// Subject.
    #[command(flatten)]
    pub subject: SubjectArgs,
    /// Emit the `kayo2lean v2` package of the Lean slice into this directory.
    #[arg(long)]
    pub emit_lean: Option<PathBuf>,
    /// Lean package name for `--emit-lean` (defaults to the CamelCase package name).
    #[arg(long)]
    pub lean_name: Option<String>,
    /// Run `KayoRefineChallenge` verification on the emitted package (requires `--emit-lean`).
    #[arg(long)]
    pub verify_lean: bool,
    /// Emit a frozen sidecar discharge theorem for package premise PREMISE (`name` or
    /// `group::name`).
    #[arg(long = "sidecar", value_name = "PREMISE")]
    pub sidecar: Vec<String>,
}

/// Evaluated subject.
pub struct Subject {
    /// Elaborated package.
    pub package: Option<Box<LoadedPackage>>,
    /// Slice roots.
    pub roots: Vec<DeclKey>,
    /// Import pins.
    pub pins: Vec<kayo_cas_core::v2::ImportPin>,
    /// Comparator run.
    pub comparator: Option<Box<ComparatorRun>>,
    /// `--discharge` map.
    pub discharges: BTreeMap<String, String>,
    /// Binding of the comparator gate to the package (package + gate subjects only).
    pub tie: Option<PackageTie>,
    /// Whether all 6 kernels were required.
    pub paranoid: bool,
    /// Live `Q0`–`Q7` adequacy of every root refinement.
    pub adequacy: Vec<AdequacyView>,
    /// Obligation discharged by the comparator run.
    pub obligation: ObligationKey,
}

/// One frozen challenge theorem of a package-tied gate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TiedObligation {
    /// `refinement` or `law`.
    pub kind: &'static str,
    /// Refinement or law name.
    pub name: String,
    /// Owning `law_group`.
    pub law_group: Option<String>,
    /// Fully qualified Lean theorem.
    pub theorem: String,
}

/// Proof that a comparator gate is the `kayo2lean v2` emission of the package: every file of a
/// fresh emission of the package's Lean slice except the prover-owned `Pkg/Proofs.lean`
/// (`lean-toolchain`, `lakefile.lean`, `kayo-v2.toml`, `comparator.json`, `Spec`, `Impl`,
/// `Challenge`, and `Gen` when emitted) is byte-identical in the gate directory, and the gate has
/// no `Gen.lean` the emission lacks. The trusted harness never reads the gate's `lakefile.lean`,
/// `lake-manifest.json`, `Gen.lean`, or `.lake`; it regenerates its Lake configuration in
/// staging.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageTie {
    /// Lean package root.
    pub lean_name: String,
    /// Frozen refinement and law theorems.
    pub obligations: Vec<TiedObligation>,
    /// `kayo2lean v2` premise key (`name` or `group.name`) to its frozen sidecar theorem.
    pub sidecars: BTreeMap<String, String>,
    /// Fresh emission the gate is tied to: relative path to contents.
    pub emission: BTreeMap<String, String>,
}

/// Lean roots that a package may not use: they collide with Lean, Lake, the standard library,
/// the Kayo prelude, or the `Main` module of the search path.
pub const RESERVED_LEAN_ROOTS: [&str; 12] = [
    "Main",
    "Init",
    "Lean",
    "Lake",
    "Std",
    "Mathlib",
    "Batteries",
    "Aesop",
    "Qq",
    "Plausible",
    "KayoPrelude",
    "KayoPlausible",
];

/// Checks that `name` is a valid, unreserved Lean package root.
///
/// # Errors
/// Returns [`CliError::InvalidArgument`] for an invalid or reserved root.
pub fn check_lean_name(name: &str) -> Result<(), CliError> {
    if name.is_empty()
        || !name.starts_with(|c: char| c.is_ascii_uppercase())
        || !name.chars().all(|c| c.is_ascii_alphanumeric())
    {
        return Err(CliError::InvalidArgument(format!(
            "Lean package name `{name}` must be an ASCII CamelCase identifier"
        )));
    }
    if RESERVED_LEAN_ROOTS.contains(&name) {
        return Err(CliError::InvalidArgument(format!(
            "Lean package name `{name}` is reserved; pick another --lean-name"
        )));
    }
    Ok(())
}

/// Whether `path` names a comparator JSON subject.
#[must_use]
pub fn is_gate(path: &Path) -> bool {
    path.extension().is_some_and(|e| e.eq_ignore_ascii_case("json"))
}

fn v2_options() -> Result<V2Options, CliError> {
    let prelude_dir = kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
        .ok_or_else(|| {
            CliError::InvalidArgument(
                "cannot locate lean/kayo-prelude (set KAYO_PRELUDE_DIR or KAYO_REPO_ROOT)".into(),
            )
        })?;
    Ok(V2Options {
        prelude_dir,
        plausible_dir: kayo_process::find_repo_resource(None, "lean/kayo-plausible"),
    })
}

/// `kayo2lean v2` premise key of a package premise spelled `name`, `group::name`, or
/// `group.name`.
fn premise_key(pkg: &V2Package, spelled: &str) -> Result<String, CliError> {
    let (group, law) = match spelled.split_once("::").or_else(|| spelled.split_once('.')) {
        Some((g, l)) => (Some(g), l),
        None => (None, spelled),
    };
    let known = match group {
        Some(g) => pkg
            .law_groups
            .iter()
            .any(|x| x.name == g && x.laws.iter().any(|l| l.name == law && l.is_premise)),
        None => pkg.laws.iter().any(|l| l.name == law && l.is_premise),
    };
    if !known {
        return Err(CliError::InvalidArgument(format!(
            "`{spelled}` is not a premise of the package's Lean slice"
        )));
    }
    Ok(group.map_or_else(|| law.to_owned(), |g| format!("{g}.{law}")))
}

/// Adds one sidecar per premise key, sorted by sidecar theorem so the emission is canonical.
fn add_sidecars(v2: &mut V2Package, premises: impl IntoIterator<Item = String>) {
    let mut keys: Vec<String> = premises.into_iter().collect::<BTreeSet<_>>().into_iter().collect();
    keys.sort_by_key(|k| sidecar_theorem(k));
    for premise in keys {
        let module = format!(
            "{}.Sidecar.Proofs.{}",
            v2.name,
            lean_package_name(&premise)
        );
        v2.sidecars.push(SidecarDischarge { premise, module });
    }
}

fn lean_v2_package(
    pkg: &LoadedPackage,
    roots: &[DeclKey],
    name: &str,
) -> Result<V2Package, CliError> {
    check_lean_name(name)?;
    let lean_slice = pkg.core.try_slice(roots, SliceProfile::Lean)?;
    Ok(V2Package::from_core(&lean_slice, name)?)
}

/// Why the gate directory `dir` of Lean package `name` is not byte-identical to `emission`
/// outside the prover-owned `Pkg/Proofs.lean`, if it is not.
fn check_emission(
    dir: &Path,
    name: &str,
    emission: &BTreeMap<String, String>,
) -> Result<(), String> {
    let proofs = format!("{name}/Proofs.lean");
    let first = [
        "lean-toolchain".to_owned(),
        "lakefile.lean".to_owned(),
        "kayo-v2.toml".to_owned(),
        "comparator.json".to_owned(),
        format!("{name}/Spec.lean"),
        format!("{name}/Impl.lean"),
        format!("{name}/Challenge.lean"),
    ];
    let ordered = first
        .iter()
        .chain(emission.keys().filter(|k| !first.contains(k)))
        .filter(|rel| **rel != proofs);
    for rel in ordered {
        let want = emission
            .get(rel)
            .ok_or_else(|| format!("the emission lacks `{rel}`"))?;
        let path = dir.join(rel);
        let regular = std::fs::symlink_metadata(&path).is_ok_and(|m| m.file_type().is_file());
        let have = if regular {
            std::fs::read(&path).ok()
        } else {
            None
        };
        if have.as_deref() != Some(want.as_bytes()) {
            return Err(format!(
                "`{rel}` is not the kayo2lean v2 emission of the package"
            ));
        }
    }
    let gen_rel = format!("{name}/Gen.lean");
    if !emission.contains_key(&gen_rel) && std::fs::symlink_metadata(dir.join(&gen_rel)).is_ok() {
        return Err(format!(
            "`{gen_rel}` is not part of the kayo2lean v2 emission of the package"
        ));
    }
    Ok(())
}

/// Binds the gate at `gate` to the package before any Lean runs: the gate must be the
/// `comparator.json` of a `kayo2lean v2` package whose frozen files are byte-identical to a fresh
/// emission of the package, and every `--discharge PREMISE=THEOREM` must name the frozen sidecar
/// theorem of that premise.
fn tie_gate(
    pkg: &LoadedPackage,
    roots: &[DeclKey],
    gate: &Path,
    discharges: &BTreeMap<String, String>,
) -> Result<PackageTie, CliError> {
    let shown = gate.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
    let refuse = |why: String| {
        CliError::PolicyViolation(format!(
            "--comparator {shown}: {why}; refusing a gate unrelated to package `{}`",
            pkg.name
        ))
    };
    let dir = gate.parent().unwrap_or_else(|| Path::new("."));
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    if shown != "comparator.json" || !dir.join("kayo-v2.toml").is_file() {
        return Err(refuse(
            "a .kayo package only attaches its own kayo2lean v2 gate (comparator.json beside kayo-v2.toml)"
                .to_owned(),
        ));
    }
    let manifest = read_v2_manifest(dir)?;
    let mut v2 = lean_v2_package(pkg, roots, &manifest.package)?;
    add_sidecars(&mut v2, manifest.sidecar_theorems.values().cloned());
    let output = emit_v2_package(&v2, &v2_options()?)?;
    let name = &manifest.package;
    let emission: BTreeMap<String, String> = output
        .files
        .iter()
        .map(|f| (f.path.clone(), f.contents.clone()))
        .collect();
    check_emission(dir, name, &emission).map_err(refuse)?;
    let challenge = format!("{name}.Challenge");
    let names: Vec<String> = v2
        .challenge_theorems()?
        .into_iter()
        .map(|(t, _)| format!("{challenge}.{t}"))
        .collect();
    let mut kinds: Vec<(&'static str, String, Option<String>)> = v2
        .refinements
        .iter()
        .map(|r| ("refinement", r.name.clone(), None))
        .collect();
    for g in &v2.law_groups {
        for l in g.laws.iter().filter(|l| !l.is_premise) {
            kinds.push(("law", l.name.clone(), Some(g.name.clone())));
        }
    }
    for l in v2.laws.iter().filter(|l| !l.is_premise) {
        kinds.push(("law", l.name.clone(), None));
    }
    if names.len() != kinds.len() + v2.sidecars.len() {
        return Err(refuse("challenge theorems do not match the package".to_owned()));
    }
    let sidecars: BTreeMap<String, String> = v2
        .sidecars
        .iter()
        .zip(names.iter().skip(kinds.len()))
        .map(|(s, t)| (s.premise.clone(), t.clone()))
        .collect();
    for (premise, theorem) in discharges {
        let key = premise_key(&v2, premise)?;
        let frozen = sidecars.get(&key);
        if frozen != Some(theorem) {
            return Err(CliError::PolicyViolation(format!(
                "--discharge {premise}={theorem}: `{theorem}` is not the frozen sidecar theorem of premise `{premise}` in the package's own gate{}",
                frozen.map(|t| format!(" (expected `{t}`)")).unwrap_or_default()
            )));
        }
    }
    Ok(PackageTie {
        lean_name: name.clone(),
        obligations: kinds
            .into_iter()
            .zip(names)
            .map(|((kind, name, law_group), theorem)| TiedObligation {
                kind,
                name,
                law_group,
                theorem,
            })
            .collect(),
        sidecars,
        emission,
    })
}

/// Obligation of the package's Lean slice: `Generic`, or `PerInstance` over the closed generic
/// instantiations it needs.
fn obligation_of(pkg: &LoadedPackage, roots: &[DeclKey]) -> ObligationKey {
    let Ok(slice) = pkg.core.try_slice(roots, SliceProfile::Lean) else {
        return ObligationKey::Generic;
    };
    let uses = InstantiationSpec::closed_uses(&slice);
    if uses.is_empty() {
        return ObligationKey::Generic;
    }
    let mut rendered: Vec<String> = uses.iter().map(|u| format!("{u:?}")).collect();
    rendered.sort();
    let mut h = blake3::Hasher::new_derive_key("kayo/v2/ObligationInstance/1");
    for r in &rendered {
        h.update(&(r.len() as u64).to_le_bytes());
        h.update(r.as_bytes());
    }
    ObligationKey::PerInstance(kayo_cas_core::ContentDigest::from_bytes(*h.finalize().as_bytes()))
}

/// How [`evaluate_with`] evaluates a subject.
#[derive(Clone, Copy, Debug)]
pub struct EvaluateOptions {
    /// Applies when `--paranoid` is absent.
    pub default_paranoid: bool,
    /// Recompute `Q7` with a second paranoid trusted-harness run of an accepted package gate
    /// (`kayo sign-off --crdt-dir`).
    pub harness_q7: bool,
}

/// Evaluates the subject; `default_paranoid` applies when `--paranoid` is absent. `Q7` is not
/// recomputed.
///
/// # Errors
/// Returns the errors of [`evaluate_with`].
pub fn evaluate(args: &SubjectArgs, default_paranoid: bool) -> Result<Subject, CliError> {
    evaluate_with(
        args,
        EvaluateOptions {
            default_paranoid,
            harness_q7: false,
        },
    )
}

/// Evaluates the subject under `opts`.
///
/// # Errors
/// Returns [`CliError`] for elaboration failures, malformed `--discharge` values, an unreadable
/// gate, or a gate that is not the package's own `kayo2lean v2` emission.
pub fn evaluate_with(args: &SubjectArgs, opts: EvaluateOptions) -> Result<Subject, CliError> {
    let default_paranoid = opts.default_paranoid;
    let paranoid = args.paranoid.unwrap_or(default_paranoid);
    let mut discharges = BTreeMap::new();
    for d in &args.discharge {
        let (premise, theorem) = d.split_once('=').ok_or_else(|| {
            CliError::InvalidArgument(format!("--discharge `{d}`: expected PREMISE=THEOREM"))
        })?;
        discharges.insert(premise.trim().to_owned(), theorem.trim().to_owned());
    }
    if is_gate(&args.path) {
        if args.comparator.is_some() {
            return Err(CliError::InvalidArgument(
                "a comparator JSON subject cannot take --comparator".to_owned(),
            ));
        }
        if !discharges.is_empty() {
            return Err(CliError::InvalidArgument(
                "--discharge upgrades package premises; it needs a .kayo package subject".to_owned(),
            ));
        }
        return Ok(Subject {
            package: None,
            roots: Vec::new(),
            pins: Vec::new(),
            comparator: Some(run_gate(&args.path, paranoid)?),
            discharges,
            tie: None,
            paranoid,
            adequacy: Vec::new(),
            obligation: ObligationKey::Generic,
        });
    }
    let package = load_package(&args.path)?;
    let roots = package.roots(args.refinement.as_deref())?;
    let pins = package.import_pins(&roots);
    if args.comparator.is_none() && !discharges.is_empty() {
        return Err(CliError::InvalidArgument(
            "--discharge needs the package's own --comparator gate".to_owned(),
        ));
    }
    let tie = match &args.comparator {
        Some(gate) => Some(tie_gate(&package, &roots, gate, &discharges)?),
        None => None,
    };
    let comparator = match &args.comparator {
        Some(path) => Some(run_gate(path, paranoid)?),
        None => None,
    };
    let refinements: Vec<String> = roots
        .iter()
        .filter(|k| k.0 == DeclNamespace::Refinement)
        .map(|k| k.1.clone())
        .collect();
    let q7 = match (&args.comparator, comparator.as_deref(), &tie) {
        (Some(gate), Some(run), Some(tie)) if opts.harness_q7 => {
            let dir = gate.parent().unwrap_or_else(|| Path::new("."));
            let dir = if dir.as_os_str().is_empty() {
                Path::new(".")
            } else {
                dir
            };
            Some(harness_q7(dir, run, tie))
        }
        _ => None,
    };
    let source = match (&q7, &comparator) {
        (Some(e), _) => Q7Source::Harness(e),
        (None, Some(_)) => Q7Source::Deferred,
        (None, None) => Q7Source::NoGate,
    };
    let adequacy = run_adequacy(&package, &roots, &refinements, &source);
    let obligation = obligation_of(&package, &roots);
    Ok(Subject {
        package: Some(package),
        roots,
        pins,
        comparator,
        discharges,
        tie,
        paranoid,
        adequacy,
        obligation,
    })
}

fn type_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named(n, args) if args.is_empty() => n.clone(),
        TypeExpr::Named(n, args) => format!(
            "{n}<{}>",
            args.iter().map(type_name).collect::<Vec<_>>().join(", ")
        ),
        other => serde_json::to_string(other).unwrap_or_default(),
    }
}

impl Subject {
    /// Title used in reports.
    #[must_use]
    pub fn title(&self) -> String {
        let mut parts = Vec::new();
        if let Some(p) = &self.package {
            parts.push(p.name.clone());
        }
        if let Some(r) = &self.comparator {
            parts.push(r.config.clone());
        }
        parts.join(" + ")
    }

    /// Pin views.
    #[must_use]
    pub fn pin_views(&self) -> Vec<PinView> {
        self.pins.iter().map(PinView::from).collect()
    }

    /// Refinement chain graph of the package and the gate.
    #[must_use]
    pub fn graph(&self) -> ChainGraph {
        let mut g = ChainGraph::default();
        if let Some(run) = &self.comparator {
            chain_graph(&mut g, run);
        }
        if let Some(pkg) = &self.package {
            for r in &pkg.core.refinements {
                let spec = type_name(&r.spec_ty);
                let imp = type_name(&r.impl_ty);
                let s = g.node(&spec, "spec machine");
                let i = g.node(&imp, "impl machine");
                g.edge(i, s, &format!("refinement {}", r.name));
            }
            let root = g.node(&format!("package {}", pkg.name), "root package");
            for dep in pkg.dependency_packages() {
                let d = g.node(&format!("package {dep}"), "dependency");
                g.edge(root, d, "imports");
            }
        }
        g
    }
}

/// Stages, `refines` edges, and a `discharges` edge only for a sidecar discharge accepted in
/// this run.
fn chain_graph(g: &mut ChainGraph, run: &ComparatorRun) {
    let chain = &run.chain;
    let ids: Vec<usize> = chain
        .stage
        .iter()
        .map(|s| g.node(&s.root, &format!("stage {} · {}", s.id, s.role)))
        .collect();
    for pair in ids.windows(2) {
        g.edge(pair[1], pair[0], "refines");
    }
    for sc in &chain.sidecar {
        let n = g.node(&sc.root, "sidecar");
        let target = chain
            .stage
            .iter()
            .position(|s| sc.discharges.starts_with(&format!("{}.", s.root)))
            .map(|i| ids[i]);
        let accepted = run.accepted && run.verified_discharges.contains(&sc.discharges);
        if let (Some(t), true) = (target, accepted) {
            g.edge(n, t, &format!("discharges {}", sc.discharges));
        }
    }
}

/// Size and digest of one backend slice.
#[derive(Clone, Debug, Serialize)]
pub struct SliceView {
    /// Selected declarations.
    pub decls: usize,
    /// Semantic digest of the resealed slice.
    pub digest: String,
}

/// Refinement summary.
#[derive(Clone, Debug, Serialize)]
pub struct RefinementView {
    /// Name.
    pub name: String,
    /// Implementation machine type.
    pub impl_ty: String,
    /// Specification machine type.
    pub spec_ty: String,
    /// Observed members.
    pub observes: Vec<String>,
    /// Allowed undefined-behaviour labels.
    pub allow_undef: Vec<String>,
    /// `using` activations.
    pub using: Vec<String>,
}

/// Package section of the refine report.
#[derive(Clone, Debug, Serialize)]
pub struct PackageView {
    /// Package name.
    pub name: String,
    /// World-1 digest.
    pub world1_digest: String,
    /// Slice roots.
    pub roots: Vec<String>,
    /// Per-profile slices.
    pub slices: BTreeMap<&'static str, SliceView>,
    /// Import pins.
    pub import_pins: Vec<PinView>,
    /// Refinements.
    pub refinements: Vec<RefinementView>,
    /// Stage pins for `[[anchor]]` records.
    pub stage_pins: BTreeMap<String, String>,
}

/// Premise status.
#[derive(Clone, Debug, Serialize)]
pub struct PremiseView {
    /// Premise name.
    pub name: String,
    /// `assumed` or `proved`.
    pub status: &'static str,
    /// Discharge theorem.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
}

/// Lean section of the refine report.
#[derive(Clone, Debug, Serialize)]
pub struct LeanView {
    /// Lean package name.
    pub package: String,
    /// Files written.
    pub files_written: usize,
    /// Frozen theorems.
    pub theorems: Vec<String>,
    /// Verification verdict, when `--verify-lean` ran.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verify: Option<LeanVerifyView>,
}

/// `--verify-lean` outcome.
#[derive(Clone, Debug, Serialize)]
pub struct LeanVerifyView {
    /// Whether the challenge verified under the sandbox policy (and with all 6 kernels when
    /// paranoid).
    pub accepted: bool,
    /// Lake judgement.
    pub judgement: String,
    /// Whether every Lake step ran inside `bwrap`.
    pub sandboxed: bool,
    /// Whether all 6 kernels were required.
    pub paranoid: bool,
    /// Kernels.
    pub kernels: Vec<String>,
    /// Frozen 6-tuple.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub six_tuple: Option<SixView>,
    /// Sidecar premise statuses.
    pub premises: BTreeMap<String, String>,
    /// Error.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// `kayo refine` report.
#[derive(Clone, Debug, Serialize)]
pub struct RefineReport {
    /// Schema identifier.
    pub schema: &'static str,
    /// `package`, `gate`, or `package+gate`.
    pub mode: &'static str,
    /// `accepted` (a comparator gate or `--verify-lean` accepted, nothing rejected),
    /// `rejected`, [`RECEIPT_STATUS`], or `elaborated` (nothing judged by Lean).
    pub verdict: &'static str,
    /// Package section.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub package: Option<PackageView>,
    /// Lean emission.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean: Option<LeanView>,
    /// Comparator run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub comparator: Option<Box<ComparatorRun>>,
    /// Premise upgrade status.
    pub premises: Vec<PremiseView>,
    /// Live `Q0`–`Q7` adequacy of every root refinement.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub adequacy: Vec<AdequacyView>,
}

fn package_view(pkg: &LoadedPackage, roots: &[DeclKey], pins: &[PinView]) -> Result<PackageView, CliError> {
    let mut slices = BTreeMap::new();
    for (name, profile) in [
        ("eval", SliceProfile::Eval),
        ("native", SliceProfile::Native),
        ("z3", SliceProfile::Z3),
        ("lean", SliceProfile::Lean),
        ("trust_ledger", SliceProfile::TrustLedger),
    ] {
        let resealed = pkg.core.try_slice(roots, profile)?;
        slices.insert(
            name,
            SliceView {
                decls: pkg.core.slice_keys(roots, profile).len(),
                digest: resealed.semantic_digest.clone(),
            },
        );
    }
    let refinements = pkg
        .core
        .refinements
        .iter()
        .filter(|r| pkg.is_root(&(DeclNamespace::Refinement, r.name.clone())))
        .map(|r| RefinementView {
            name: r.name.clone(),
            impl_ty: type_name(&r.impl_ty),
            spec_ty: type_name(&r.spec_ty),
            observes: r.observes.clone(),
            allow_undef: r.allow_undef.clone(),
            using: r
                .using_groups
                .iter()
                .map(|u| {
                    if u.except.is_empty() {
                        format!("{}@\"{}\"", u.group, u.version)
                    } else {
                        format!("{}@\"{}\" except {{ {} }}", u.group, u.version, u.except.join(", "))
                    }
                })
                .collect(),
        })
        .collect();
    Ok(PackageView {
        name: pkg.name.clone(),
        world1_digest: b3(&pkg.table.world1_digest),
        roots: roots.iter().map(stage_key).collect(),
        slices,
        import_pins: pins.to_vec(),
        refinements,
        stage_pins: pkg.stage_pins(),
    })
}

/// CamelCase Lean package name of a Kayo package name.
#[must_use]
pub fn lean_package_name(name: &str) -> String {
    let mut out = String::new();
    for part in name.split(|c: char| !c.is_ascii_alphanumeric()).filter(|p| !p.is_empty()) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    if out.chars().next().is_none_or(|c| c.is_ascii_digit()) || RESERVED_LEAN_ROOTS.contains(&out.as_str()) {
        out.insert_str(0, "Kayo");
    }
    out
}

fn verify_view(dir: &Path, paranoid: bool) -> LeanVerifyView {
    match verify_refine_challenge(dir, paranoid, None) {
        Ok(v) => {
            let mut problems = Vec::new();
            if v.summary.judgement != "accepted" {
                problems.push(format!("judgement `{}`", v.summary.judgement));
            }
            problems.extend(sandbox_problem(v.summary.sandboxed));
            if paranoid {
                for k in PARANOID_CHECKERS {
                    if !v.summary.kernels.iter().any(|x| x == k) {
                        problems.push(format!("paranoid kernel `{k}` missing"));
                    }
                }
            }
            LeanVerifyView {
                accepted: problems.is_empty(),
                judgement: v.summary.judgement.clone(),
                sandboxed: v.summary.sandboxed,
                paranoid,
                kernels: v.summary.kernels,
                six_tuple: Some(SixView::from(&v.six)),
                premises: v
                    .premises
                    .iter()
                    .map(|(k, s)| (k.clone(), format!("{s:?}")))
                    .collect(),
                error: (!problems.is_empty()).then(|| problems.join("; ")),
            }
        }
        Err(e) => {
            let text = e.to_string();
            let (sandboxed, error) = failed_report(&text)
                .unwrap_or_else(|| (false, text.clone()));
            LeanVerifyView {
                accepted: false,
                judgement: "rejected".to_owned(),
                sandboxed,
                paranoid,
                kernels: Vec::new(),
                six_tuple: None,
                premises: BTreeMap::new(),
                error: Some(scrub_paths(&error, dir)),
            }
        }
    }
}

/// Condenses a `lake comparator failed (...): <json>` error to its failed phases.
fn failed_report(text: &str) -> Option<(bool, String)> {
    let (head, json) = text.split_once('\n')?;
    let receipt: serde_json::Value = serde_json::from_str(json).ok()?;
    let report = receipt.get("report")?.as_object()?;
    let detail = |v: &serde_json::Value| {
        let out = v.get("output");
        let line = out
            .and_then(|o| o.pointer("/str/string"))
            .or_else(|| out.and_then(|o| o.pointer("/proc/stderr")))
            .and_then(serde_json::Value::as_str)
            .and_then(|t| t.lines().find(|l| !l.trim().is_empty()))
            .unwrap_or("");
        line.chars().take(240).collect::<String>()
    };
    let mut failed: Vec<String> = report
        .iter()
        .filter(|(k, v)| {
            *k != "config"
                && *k != "kernel_reports"
                && v.get("judgement").and_then(serde_json::Value::as_str) == Some("failure")
        })
        .map(|(k, v)| format!("{k}: {}", detail(v)))
        .collect();
    if let Some(kernels) = report.get("kernel_reports").and_then(serde_json::Value::as_object) {
        failed.extend(
            kernels
                .iter()
                .filter(|(_, v)| v.get("judgement").and_then(serde_json::Value::as_str) == Some("failure"))
                .map(|(k, v)| format!("kernel {k}: {}", detail(v))),
        );
    }
    let sandboxed = receipt.get("sandboxed").and_then(serde_json::Value::as_bool) == Some(true);
    let head = head.trim_end_matches(':');
    Some((sandboxed, format!("{head}: {}", failed.join("; "))))
}

struct EmitRequest<'a> {
    dir: &'a Path,
    name: &'a str,
    sidecars: &'a [String],
    verify: bool,
    paranoid: bool,
}

fn emit_lean(
    pkg: &LoadedPackage,
    roots: &[DeclKey],
    req: &EmitRequest<'_>,
) -> Result<LeanView, CliError> {
    let mut v2 = lean_v2_package(pkg, roots, req.name)?;
    let keys = req
        .sidecars
        .iter()
        .map(|p| premise_key(&v2, p))
        .collect::<Result<Vec<_>, _>>()?;
    add_sidecars(&mut v2, keys);
    let files_written = write_v2_package(&v2, &v2_options()?, req.dir)?;
    let manifest = v2.manifest()?;
    let verify = req.verify.then(|| verify_view(req.dir, req.paranoid));
    Ok(LeanView {
        package: req.name.to_owned(),
        files_written,
        theorems: manifest.theorems,
        verify,
    })
}

/// Premise statuses after the comparator run (a sidecar discharge upgrades a premise only when
/// accepted in the same run).
///
/// # Errors
/// Returns [`CliError`] when the trust-ledger slice fails to reseal.
pub fn premise_views(subject: &Subject) -> Result<Vec<PremiseView>, CliError> {
    let ledger = build_ledger(&LedgerInputs {
        package: subject.package.as_deref(),
        roots: &subject.roots,
        comparator: subject.comparator.as_deref(),
        discharges: &subject.discharges,
        tie: subject.tie.as_ref(),
        anchors: &[],
    })?;
    let mut out: Vec<PremiseView> = ledger
        .proved
        .iter()
        .filter(|p| p.kind == "sidecar-premise")
        .map(|p| PremiseView {
            name: p.name.clone(),
            status: "proved",
            via: p.discharged_by.clone(),
        })
        .chain(
            ledger
                .assumed
                .iter()
                .filter(|a| a.kind == "premise")
                .map(|a| PremiseView {
                    name: a.law_group.as_ref().map_or_else(
                        || a.name.clone(),
                        |g| format!("{g}::{}", a.name),
                    ),
                    status: "assumed",
                    via: None,
                }),
        )
        .collect();
    out.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(out)
}

/// Builds the refine report.
///
/// # Errors
/// Returns [`CliError`] on elaboration, emission, or gate errors.
pub fn build(args: &RefineArgs) -> Result<RefineReport, CliError> {
    if args.verify_lean && args.emit_lean.is_none() {
        return Err(CliError::InvalidArgument(
            "--verify-lean requires --emit-lean <dir>".to_owned(),
        ));
    }
    if !args.sidecar.is_empty() && args.emit_lean.is_none() {
        return Err(CliError::InvalidArgument(
            "--sidecar requires --emit-lean <dir>".to_owned(),
        ));
    }
    let subject = evaluate(&args.subject, false)?;
    let pins = subject.pin_views();
    let package = match &subject.package {
        Some(pkg) => Some(package_view(pkg, &subject.roots, &pins)?),
        None => None,
    };
    let lean = match (&subject.package, &args.emit_lean) {
        (Some(pkg), Some(dir)) => {
            let name = args
                .lean_name
                .clone()
                .unwrap_or_else(|| lean_package_name(&pkg.name));
            Some(emit_lean(
                pkg,
                &subject.roots,
                &EmitRequest {
                    dir,
                    name: &name,
                    sidecars: &args.sidecar,
                    verify: args.verify_lean,
                    paranoid: subject.paranoid,
                },
            )?)
        }
        (None, Some(_)) => {
            return Err(CliError::InvalidArgument(
                "--emit-lean needs a .kayo package subject".to_owned(),
            ));
        }
        _ => None,
    };
    let premises = premise_views(&subject)?;
    let lean_verify = lean.as_ref().and_then(|l| l.verify.as_ref());
    let lean_ok = lean_verify.is_none_or(|v| v.accepted);
    let gate_ok = subject.comparator.as_deref().is_none_or(|r| r.accepted);
    let adequacy_ok = subject.adequacy.iter().all(|a| !a.contract_violation);
    let receipt = subject
        .comparator
        .as_ref()
        .is_some_and(|r| r.status == RECEIPT_STATUS);
    let verdict = if receipt {
        RECEIPT_STATUS
    } else if !(gate_ok && lean_ok && adequacy_ok) {
        "rejected"
    } else if subject.comparator.is_some() || lean_verify.is_some() {
        "accepted"
    } else {
        "elaborated"
    };
    let mode = match (&subject.package, &subject.comparator) {
        (Some(_), Some(_)) => "package+gate",
        (Some(_), None) => "package",
        _ => "gate",
    };
    Ok(RefineReport {
        schema: "kayo-v2-refine",
        mode,
        verdict,
        package,
        lean,
        comparator: subject.comparator,
        premises,
        adequacy: subject.adequacy,
    })
}

/// Runs `kayo refine` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on elaboration, emission, gate, or JSON errors.
pub fn run(args: &RefineArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let report = build(args)?;
    let ok = matches!(report.verdict, "accepted" | "elaborated");
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((ok, out));
    }
    let mut out = String::new();
    let _ = writeln!(out, "refine [{}]: {}", report.mode, report.verdict.to_uppercase());
    if let Some(p) = &report.package {
        let _ = writeln!(out, "  package {} world1={}", p.name, p.world1_digest);
        let _ = writeln!(out, "  roots: {}", p.roots.join(", "));
        for (name, s) in &p.slices {
            let _ = writeln!(out, "  slice {name:<12} decls={:<4} digest={}", s.decls, s.digest);
        }
        for pin in &p.import_pins {
            let _ = writeln!(
                out,
                "  pin {}::{} [{}]",
                pin.pkg_id,
                pin.decl_path,
                pin.edges.join("|")
            );
        }
        for r in &p.refinements {
            let _ = writeln!(out, "  refinement {} : {} => {}", r.name, r.impl_ty, r.spec_ty);
        }
    }
    if let Some(l) = &report.lean {
        let _ = writeln!(
            out,
            "  lean {}: {} file(s) written, {} theorem(s)",
            l.package,
            l.files_written,
            l.theorems.len()
        );
        if let Some(v) = &l.verify {
            let _ = writeln!(
                out,
                "  lean verify: {} kernels={} sandboxed={} paranoid={} {}",
                if v.accepted { "accepted" } else { "rejected" },
                v.kernels.len(),
                v.sandboxed,
                v.paranoid,
                v.error.as_deref().unwrap_or("")
            );
        }
    }
    if let Some(r) = &report.comparator {
        let _ = writeln!(
            out,
            "  comparator {} ({}): {} kernels {} sandboxed={} paranoid={}",
            r.config,
            r.mode,
            r.status,
            r.kernel_score,
            r.sandboxed,
            r.paranoid
        );
        for p in &r.problems {
            let _ = writeln!(out, "    problem: {p}");
        }
        if let Some(six) = &r.six_tuple {
            let _ = writeln!(out, "  6-tuple {}", six.digest);
            let _ = writeln!(out, "    stmt_digest           {}", six.stmt_digest);
            let _ = writeln!(out, "    subject_bound_impl    {}", six.subject_bound_impl);
            let _ = writeln!(out, "    subject_bound_spec    {}", six.subject_bound_spec);
            let _ = writeln!(out, "    toolchain_id          {}", six.toolchain_id);
            let _ = writeln!(out, "    comparator_cfg_digest {}", six.comparator_cfg_digest);
            let _ = writeln!(out, "    dep_manifest_digest   {}", six.dep_manifest_digest);
        }
    }
    for a in &report.adequacy {
        for g in &a.gates {
            let _ = writeln!(
                out,
                "  adequacy {} {}: {} {}",
                a.refinement, g.gate, g.status, g.detail
            );
        }
    }
    for p in &report.premises {
        let _ = writeln!(
            out,
            "  premise {} {}{}",
            p.name,
            p.status,
            p.via.as_ref().map(|v| format!(" via {v}")).unwrap_or_default()
        );
    }
    Ok((ok, out))
}
