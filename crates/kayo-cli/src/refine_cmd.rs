//! `kayo refine`: elaborate a v2 package, tree-shake it per backend, pin its imports, optionally
//! emit and verify `kayo2lean v2`, and optionally run a 6-kernel `lake comparator` gate.
//!
//! The subject is either a `.kayo` package (file, directory, or `kayo.toml`) or a Lean v2
//! comparator gate JSON such as `lean/kayo-v2-showcase/comparator-showcase.json`; a package can
//! also attach a gate with `--comparator`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_dsl::lang::backend::lean::audit::verify_refine_challenge;
use kayo_dsl::lang::backend::lean::v2::{V2Options, V2Package, write_v2_package};
use kayo_dsl::lang::core_ir::{DeclKey, DeclNamespace, TypeExpr};
use kayo_dsl::lang::slice::SliceProfile;
use serde::Serialize;

use crate::CliError;
use crate::chain_html::ChainGraph;
use crate::comparator_gate::{ChainSpec, ComparatorRun, SixView, run_gate};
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
    /// Lean v2 comparator gate (configuration or saved `--json` receipt) to attach.
    #[arg(long)]
    pub comparator: Option<PathBuf>,
    /// Run the comparator with `--paranoid` (all 6 kernels required).
    #[arg(long)]
    pub paranoid: bool,
    /// Upgrade a package premise when THEOREM is accepted in the same comparator run.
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
    pub comparator: Option<ComparatorRun>,
    /// `--discharge` map.
    pub discharges: BTreeMap<String, String>,
}

fn is_gate(path: &Path) -> bool {
    path.extension().is_some_and(|e| e.eq_ignore_ascii_case("json"))
}

/// Evaluates the subject.
///
/// # Errors
/// Returns [`CliError`] for elaboration failures, malformed `--discharge` values, or an
/// unreadable gate.
pub fn evaluate(args: &SubjectArgs) -> Result<Subject, CliError> {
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
        return Ok(Subject {
            package: None,
            roots: Vec::new(),
            pins: Vec::new(),
            comparator: Some(run_gate(&args.path, args.paranoid)?),
            discharges,
        });
    }
    let package = load_package(&args.path)?;
    let roots = package.roots(args.refinement.as_deref())?;
    let pins = package.import_pins(&roots);
    let comparator = match &args.comparator {
        Some(path) => Some(run_gate(path, args.paranoid)?),
        None => None,
    };
    Ok(Subject {
        package: Some(package),
        roots,
        pins,
        comparator,
        discharges,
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
            chain_graph(&mut g, &run.chain);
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

fn chain_graph(g: &mut ChainGraph, chain: &ChainSpec) {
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
        if let Some(t) = target {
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
    /// Whether the challenge verified.
    pub accepted: bool,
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
    /// `accepted`, `rejected`, or `elaborated` (no comparator).
    pub verdict: &'static str,
    /// Package section.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub package: Option<PackageView>,
    /// Lean emission.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean: Option<LeanView>,
    /// Comparator run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub comparator: Option<ComparatorRun>,
    /// Premise upgrade status.
    pub premises: Vec<PremiseView>,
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
    if out.chars().next().is_none_or(|c| c.is_ascii_digit()) {
        out.insert_str(0, "Kayo");
    }
    out
}

fn emit_lean(
    pkg: &LoadedPackage,
    roots: &[DeclKey],
    dir: &Path,
    name: &str,
    verify: bool,
    paranoid: bool,
) -> Result<LeanView, CliError> {
    let lean_slice = pkg.core.try_slice(roots, SliceProfile::Lean)?;
    let v2 = V2Package::from_core(&lean_slice, name)?;
    let prelude_dir = kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
        .ok_or_else(|| {
            CliError::InvalidArgument(
                "cannot locate lean/kayo-prelude (set KAYO_PRELUDE_DIR or KAYO_REPO_ROOT)".into(),
            )
        })?;
    let plausible_dir = kayo_process::find_repo_resource(None, "lean/kayo-plausible");
    let opts = V2Options {
        prelude_dir,
        plausible_dir,
    };
    let files_written = write_v2_package(&v2, &opts, dir)?;
    let manifest = v2.manifest()?;
    let verify = verify.then(|| match verify_refine_challenge(dir, paranoid, None) {
        Ok(v) => LeanVerifyView {
            accepted: v.summary.judgement == "accepted",
            kernels: v.summary.kernels,
            six_tuple: Some(SixView::from(&v.six)),
            premises: v
                .premises
                .iter()
                .map(|(k, s)| (k.clone(), format!("{s:?}")))
                .collect(),
            error: None,
        },
        Err(e) => LeanVerifyView {
            accepted: false,
            kernels: Vec::new(),
            six_tuple: None,
            premises: BTreeMap::new(),
            error: Some(e.to_string()),
        },
    });
    Ok(LeanView {
        package: name.to_owned(),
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
        comparator: subject.comparator.as_ref(),
        discharges: &subject.discharges,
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
    let subject = evaluate(&args.subject)?;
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
                dir,
                &name,
                args.verify_lean,
                args.subject.paranoid,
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
    let lean_ok = lean
        .as_ref()
        .and_then(|l| l.verify.as_ref())
        .is_none_or(|v| v.accepted);
    let gate_ok = subject.comparator.as_ref().is_none_or(|r| r.accepted);
    let verdict = if !(gate_ok && lean_ok) {
        "rejected"
    } else if subject.comparator.is_some() {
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
    })
}

/// Runs `kayo refine` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on elaboration, emission, gate, or JSON errors.
pub fn run(args: &RefineArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let report = build(args)?;
    let ok = report.verdict != "rejected";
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
                "  lean verify: {} {}",
                if v.accepted { "accepted" } else { "rejected" },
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
            if r.accepted { "accepted" } else { "rejected" },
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
