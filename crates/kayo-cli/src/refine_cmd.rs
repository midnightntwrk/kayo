//! `kayo refine`: elaborate a v2 package, tree-shake it per backend, pin its imports, optionally
//! emit and verify `kayo2lean v2`, and optionally run a 6-kernel `lake comparator` gate.
//!
//! The subject is either a `.kayo` package (file, directory, or `kayo.toml`) or a Lean v2
//! comparator gate JSON such as `lean/kayo-v2-showcase/comparator-showcase.json`; a package can
//! also attach a gate with `--comparator`.
//!
//! Every root refinement with an executable `map` gets a `D0` stutter check: from related
//! configurations, one abstract step must be matched by one implementation call and up to
//! `--max-stutter` automatic implementation steps that restore the `map` and emit the same
//! events of the variants in `observes`.
//!
//! The run is `inconclusive`, and does not exit cleanly, when `D0`, the constant-time check of
//! `--secret`, or `--plausible-tactic` ends without a verdict.
//!
//! `--plausible-tactic` searches counterexamples of the frozen law goals with the Lean tactic
//! `kayo_plausible` first; a counterexample rejects the package before any gate or kernel runs.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use clap::Args;
use kayo_dsl::lang::backend::lean::audit::{
    PARANOID_CHECKERS, build_v2_modules, verify_refine_challenge,
};
use kayo_lang_verify::lang::adequacy::resolve_as_of_date;
use kayo_lang_verify::lang::v2_store::ObligationKey;
pub use kayo_dsl::lang::backend::lean::v2::{
    RESERVED_LEAN_ROOTS, check_lean_root, lean_package_name,
};
use kayo_dsl::lang::backend::lean::v2::{
    V2Options, V2Package, emit_v2_package, write_v2_package,
};
use kayo_dsl::lang::core_eval::{
    MachineSession, NormativeLimits, PreparedProgram, TraceEnd, TypeGen,
};
use kayo_dsl::lang::core_ir::{
    CoreMachine, CoreProgram, CoreTy, DeclKey, DeclNamespace, Expr, FnDecl, MachineRef, RuleDecl,
    TypeExpr, VariantKind, WhereClause, for_each_child,
};
use kayo_dsl::lang::instantiate::InstantiationSpec;
use kayo_dsl::lang::slice::SliceProfile;
use kayo_dsl::lang::val::{CodeInterner, EvalOutcome, STUCK_REFUSAL, StepVal, Val};
use kayo_lang_verify::lang::backend::lean::meta::Reachability;
use kayo_lang_verify::lang::core_eval::{MachineTraceRecorder, TraceAction};
use kayo_lang_verify::lang::funnel_v2::{
    BlameTarget, DiffObservation, FailureKind, GateFailure, GateId, GateResult, OracleRow,
    OracleSource, OracleVerdict, StageOutcome, d0_diff_fuzz, d1_plausible_oracle,
};
use kayo_lang_verify::lang::itf_export::itf_value;
use kayo_lang_verify::lang::itf_replay::{
    ReplayAction, ReplayItfMeta, collect_def_digests, prepare_core_for_init_state,
};
use kayo_lang_verify::lang::kayotrc::{
    KayotrcExtensions, KayotrcReader, KayotrcWriteInput, WireRefinementMeta,
    export_ktrc_to_itf_json, write_kayotrc_bytes,
};
use kayo_lang_verify::lang::slicing::{
    self, ConjunctResult, DualSliceResult, LockstepEntry, SpecStateSnapshot, ThinSliceOptions,
    WhyNotRuleResult, WhyNotRuleVerdict,
};
use kayo_lang_verify::lang::trace_engine::TraceEngine;
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::adequacy_cmd::{
    AdequacyView, CtInputs, INDUCTIVE_CEX, LawQ1View, Q7Source, REACHABLE, harness_q7, law_q1,
    machine_of, run_adequacy,
};
use crate::chain_html::ChainGraph;
use crate::comparator_gate::{
    ComparatorRun, RECEIPT_STATUS, SixView, read_v2_manifest, run_gate, sandbox_problem,
    scrub_paths,
};
use crate::trust_ledger::{LedgerInputs, build_ledger};
use crate::v2_pkg::{LoadedPackage, PinView, b3, load_package, stage_key};

/// Default of `--max-stutter`.
pub const DEFAULT_MAX_STUTTER: usize = 8;
/// Default of `--max-spec-steps`: abstract/spec steps (`0..=N`) explaining one impl step.
pub const DEFAULT_MAX_SPEC_STEPS: usize = 2;
/// Default cap on surviving candidate spec states retained per implementation step.
pub const DEFAULT_MAX_FRONTIER: usize = 32;
/// Default cap on spec states expanded while searching explanations for one impl step.
pub const DEFAULT_MAX_SPEC_EXPANSIONS: usize = 128;
/// Default maximum exploration depth (implementation transitions from a start pair).
pub const DEFAULT_MAX_DEPTH: usize = 32;

/// Subject selection shared by `kayo prove refine` and `kayo certify sign-off`.
#[derive(Debug, Clone, Args)]
pub struct SubjectArgs {
    /// `.kayo` file, package directory, `kayo.toml`, or Lean comparator JSON.
    pub path: PathBuf,
    /// Restrict the slice roots to one refinement.
    #[arg(long, conflicts_with = "law")]
    pub refinement: Option<String>,
    /// Restrict the slice roots to one standalone `law` or `law_group` by name.
    #[arg(long, conflicts_with = "refinement")]
    pub law: Option<String>,
    /// The package's own Lean comparator manifest (`comparator.json` beside `kayo-v2.toml`), or a
    /// saved `--json` receipt (never accepted).
    #[arg(long)]
    pub comparator: Option<PathBuf>,
    /// Require all 6 kernels (`--paranoid=false` opts out; `sign-off` defaults to `true`,
    /// `refine` to `false`).
    #[arg(long, num_args = 0..=1, default_missing_value = "true", value_name = "BOOL")]
    pub paranoid: Option<bool>,
    /// Upgrade package premise PREMISE when THEOREM is its frozen sidecar theorem in the
    /// package's own comparator manifest and is accepted in the same run.
    #[arg(long = "discharge", value_name = "PREMISE=THEOREM")]
    pub discharge: Vec<String>,
    /// Secret tape or field of the implementation machine of every root refinement, checked for
    /// constant-time noninterference in addition to `secret_tapes` in `hillclimb.toml`.
    #[arg(long = "secret", value_name = "NAME")]
    pub secret: Vec<String>,
    /// `pub transparent fn` that states what the secrets may disclose (defaults to the only one).
    #[arg(long, value_name = "FN")]
    pub disclosure: Option<String>,
    /// Automatic implementation steps that may follow one abstract step before the refinement
    /// `map` must hold again.
    #[arg(long, value_name = "N", default_value_t = DEFAULT_MAX_STUTTER)]
    pub max_stutter: usize,
}

/// Command-line arguments for `kayo prove refine`.
#[derive(Debug, Args)]
pub struct RefineArgs {
    /// Subject.
    #[command(flatten)]
    pub subject: SubjectArgs,
    /// Emit the Lean refinement package into this directory.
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
    /// Search a counterexample of every frozen law with the Lean tactic `kayo_plausible` before
    /// `--comparator` or `--verify-lean` runs. A pass is evidence, not a proof.
    #[arg(long, value_name = "TRIALS", num_args = 0..=1, require_equals = true, default_missing_value = "100")]
    pub plausible_tactic: Option<std::num::NonZeroU32>,
    /// Maximum abstract/spec steps (`0..=N`) used to explain one implementation step during stutter refinement.
    #[arg(long, value_name = "N", default_value_t = DEFAULT_MAX_SPEC_STEPS)]
    pub max_spec_steps: usize,
    /// Write the first refinement divergence trace to this path (`.ktrc` by default, or `.itf.json` when the path ends with `.itf.json`).
    #[arg(long, value_name = "PATH")]
    pub trace_out: Option<PathBuf>,
    /// Print a detailed lockstep post-mortem (last good spec states, failing `map` conjuncts,
    /// thin-slice blame on diverging impl dims, and `why_not_rule` hints) for refinement divergences.
    #[arg(long)]
    pub debug_divergence: bool,
    /// Transparency log file (or directory) to check for revoked certificates or verdicts; also
    /// auto-discovers `<package-dir>/transparency-log.ndjson` when present.
    #[arg(long, value_name = "PATH")]
    pub log: Option<PathBuf>,
    /// Reference date (`YYYY-MM-DD`, UTC) for waiver expiry checks; defaults to today UTC.
    #[arg(long, value_name = "YYYY-MM-DD")]
    pub as_of: Option<String>,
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
    /// `D0` stutter check and live `Q0`–`Q7` adequacy of every root refinement.
    pub adequacy: Vec<AdequacyView>,
    /// Concrete `D0` divergences captured during frontier search.
    pub divergences: Vec<RefinementDivergence>,
    /// Z3 law `Q1` of the certified slice (`.kayo` subjects only).
    pub law_q1: Option<LawQ1View>,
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

/// Checks that `name` is a valid, unreserved Lean package root.
///
/// # Errors
/// Returns [`CliError::InvalidArgument`] for an invalid or reserved root.
pub fn check_lean_name(name: &str) -> Result<(), CliError> {
    check_lean_root(name)
        .map_err(|e| CliError::InvalidArgument(format!("{e}; pick another --lean-name")))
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
    v2.add_sidecars(manifest.sidecar_theorems.values().cloned())?;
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
pub struct EvaluateOptions<'a> {
    /// Applies when `--paranoid` is absent.
    pub default_paranoid: bool,
    /// Check `Q7` via the trusted harness (`kayo sign-off --log`).
    pub harness_q7: bool,
    /// Optional explicit UTC date (`YYYY-MM-DD`) for `Q4` waiver evaluation.
    pub as_of: Option<&'a str>,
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
            as_of: None,
        },
    )
}

/// The subject of a comparator JSON path, which takes no package option.
fn gate_subject(
    args: &SubjectArgs,
    paranoid: bool,
    ct_requested: bool,
    discharges: BTreeMap<String, String>,
) -> Result<Subject, CliError> {
    if ct_requested {
        return Err(CliError::InvalidArgument(
            "--secret and --disclosure need a .kayo package subject".to_owned(),
        ));
    }
    if args.refinement.is_some() {
        return Err(CliError::InvalidArgument(
            "--refinement selects a refinement of a .kayo package subject".to_owned(),
        ));
    }
    if args.law.is_some() {
        return Err(CliError::InvalidArgument(
            "--law selects a law of a .kayo package subject".to_owned(),
        ));
    }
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
    Ok(Subject {
        package: None,
        roots: Vec::new(),
        pins: Vec::new(),
        comparator: Some(run_gate(&args.path, paranoid)?),
        discharges,
        tie: None,
        paranoid,
        adequacy: Vec::new(),
        divergences: Vec::new(),
        law_q1: None,
        obligation: ObligationKey::Generic,
    })
}

/// Evaluates the subject under `opts`.
///
/// # Errors
/// Returns [`CliError`] for elaboration failures, malformed `--discharge` values, an unreadable
/// gate, or a gate that is not the package's own `kayo2lean v2` emission.
pub fn evaluate_with(args: &SubjectArgs, opts: EvaluateOptions<'_>) -> Result<Subject, CliError> {
    evaluate_with_spec_steps(args, opts, DEFAULT_MAX_SPEC_STEPS)
}

fn evaluate_with_spec_steps(
    args: &SubjectArgs,
    opts: EvaluateOptions<'_>,
    max_spec_steps: usize,
) -> Result<Subject, CliError> {
    let default_paranoid = opts.default_paranoid;
    let paranoid = args.paranoid.unwrap_or(default_paranoid);
    let mut discharges = BTreeMap::new();
    for d in &args.discharge {
        let (premise, theorem) = d.split_once('=').ok_or_else(|| {
            CliError::InvalidArgument(format!("--discharge `{d}`: expected PREMISE=THEOREM"))
        })?;
        discharges.insert(premise.trim().to_owned(), theorem.trim().to_owned());
    }
    let ct_requested = !args.secret.is_empty() || args.disclosure.is_some();
    if is_gate(&args.path) {
        return gate_subject(args, paranoid, ct_requested, discharges);
    }
    let package = load_package(&args.path)?;
    let roots = package.roots_for(args.refinement.as_deref(), args.law.as_deref())?;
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
    if ct_requested && refinements.is_empty() {
        return Err(CliError::InvalidArgument(
            "--secret and --disclosure apply to the implementation of a root refinement, and the selected slice has none"
                .to_owned(),
        ));
    }
    let ct = CtInputs::load(&args.path, &args.secret, args.disclosure.as_ref())?;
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
    let mut adequacy = run_adequacy(&package, &roots, &refinements, &ct, &source, opts.as_of);
    let mut divergences = Vec::new();
    let config = FrontierConfig {
        max_impl_stutter: args.max_stutter,
        max_spec_steps,
        ..FrontierConfig::default()
    };
    for a in &mut adequacy {
        let outcome = d0_frontier_search(&package.core, &a.refinement, config);
        if let FrontierVerdict::Diverged(div) = outcome.verdict {
            divergences.push(*div);
        }
        a.prepend(GateId::D0, &outcome.gate);
    }
    let law_q1 = Some(law_q1(&package, &roots));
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
        divergences,
        law_q1,
        obligation,
    })
}

/// Related pairs whose steps are checked, per reachability class, shared evenly by the initial
/// typestates.
const MAX_PAIRS: usize = 64;
/// Sampled configurations of one machine per initial typestate.
const CONFIG_ROWS: usize = 32;
const MAX_ARG_ROWS: usize = 8;
const SAMPLES_PER_TYPE: usize = 4;
const SAMPLE_DEPTH: usize = 3;

pub(crate) type Tapes = BTreeMap<String, Val>;
pub(crate) type Call = (String, Vec<Val>);

/// A configuration, as the calls that reach it from an initial typestate and tapes.
#[derive(Clone, Debug)]
pub(crate) struct Config {
    start: usize,
    /// Initial tapes.
    pub(crate) tapes: Tapes,
    /// Rule calls in execution order.
    pub(crate) script: Vec<Call>,
}

/// A configuration that its machine reached, with the evaluation that stands there.
struct Reached<'p> {
    config: Config,
    session: MachineSession<'p>,
    /// Steps from the start, beginning with the initial state.
    steps: Vec<Val>,
    /// Argument of the `map` function, built at its first use.
    map_argument: OnceCell<Option<Val>>,
}

type Node<'p> = Rc<Reached<'p>>;

impl<'p> Reached<'p> {
    /// Fires `call` on a fork, so `self` is unchanged and a failed call leaves nothing behind.
    fn call(&self, call: &Call) -> Result<Node<'p>, EvalOutcome> {
        let mut session = self.session.fork();
        let (rule, args) = call;
        match session.fire(rule, args.clone()) {
            Ok(fired) => {
                let mut config = self.config.clone();
                config.script.push(call.clone());
                let mut steps = self.steps.clone();
                steps.push(fired.state_after);
                Ok(Rc::new(Reached {
                    config,
                    session,
                    steps,
                    map_argument: OnceCell::new(),
                }))
            }
            Err(EvalOutcome::Refused(code)) if code == "input-rule-not-enabled" => {
                Err(EvalOutcome::Refused(STUCK_REFUSAL.to_owned()))
            }
            Err(end) => Err(match TraceEnd::from(end.clone()) {
                TraceEnd::Timeout => EvalOutcome::Incomplete {
                    reason: "timeout".to_owned(),
                },
                TraceEnd::Ok
                | TraceEnd::Refused(_)
                | TraceEnd::Incomplete(_)
                | TraceEnd::SoundnessFault(_) => end,
            }),
        }
    }

    /// Name of the typestate.
    fn typestate(&self) -> String {
        let name = self.session.state().variant_path();
        name.map_or_else(String::new, |(_, name)| name.to_owned())
    }

    /// Argument of the `map` function: the state, or the whole trace.
    fn map_argument(&self, machine: &CoreMachine, ty: &TypeExpr) -> Option<Val> {
        let build = || {
            if matches!(ty, TypeExpr::Trace(_)) {
                return Some(Val::List(self.steps.iter().cloned().collect()));
            }
            let mut fields = self.session.tapes().clone();
            if !machine.states.is_empty() {
                fields.insert("__state".to_owned(), self.session.state().clone());
            }
            Some(Val::structure(format!("{}__Inst", machine.name), fields))
        };
        self.map_argument.get_or_init(build).clone()
    }
}

/// One machine of a refinement, with a program per initial typestate where every rule is callable.
struct Side<'a> {
    machine: &'a CoreMachine,
    programs: &'a [PreparedProgram<'a>],
    faults: &'a FaultCell,
}

/// First soundness fault of any evaluation of one `D0` run.
///
/// The search drops evaluations that relate nothing, so each one is noted here first, and a noted
/// fault decides the gate whatever the search concludes.
#[derive(Default)]
struct FaultCell(OnceCell<String>);

impl FaultCell {
    fn note(&self, outcome: &EvalOutcome) {
        if let EvalOutcome::SoundnessFault { reason } = outcome {
            self.0.get_or_init(|| reason.clone());
        }
    }

    fn is_set(&self) -> bool {
        self.0.get().is_some()
    }

    /// Fails `D0` when a fault was noted.
    fn reject(&self) -> Result<(), GateFailure> {
        self.0.get().map_or(Ok(()), |reason| Err(d0_fault(reason)))
    }
}

/// `D0` failure for a run that contradicts what the checker established.
fn d0_fault(reason: &str) -> GateFailure {
    GateFailure::new(
        GateId::D0,
        BlameTarget::Toolchain,
        format!("a run has a soundness fault: {reason}"),
    )
}

pub(crate) fn is_input_rule(r: &RuleDecl) -> bool {
    r.has_input_parens || r.input.is_some()
}

/// Whether the event of `r` can carry its return value.
pub(crate) fn returns_value(r: &RuleDecl) -> bool {
    r.ret_expr.is_some()
        && !r
            .where_clauses
            .iter()
            .any(|w| matches!(w, WhereClause::Emit(_)))
}

/// `core` once per initial typestate of `machine`, with every rule of `machine` callable.
fn callable_programs(
    core: &CoreProgram,
    machine: &CoreMachine,
) -> Result<Vec<CoreProgram>, CliError> {
    let starts = (0..machine.states.len().max(1)).filter(|&i| {
        i == 0
            || machine
                .states
                .get(i)
                .is_some_and(|s| matches!(s.kind, VariantKind::Unit))
    });
    starts
        .map(|start| {
            Ok(core.try_reseal(|d| {
                d.tests.clear();
                let Some(m) = d.machines.iter_mut().find(|m| m.name == machine.name) else {
                    return;
                };
                for r in &mut m.rules {
                    if is_input_rule(r) && returns_value(r) {
                        let value = r.ret_expr.clone();
                        r.where_clauses.extend(value.map(WhereClause::Emit));
                    }
                    r.has_input_parens = true;
                }
                if start != 0 {
                    m.states.swap(0, start);
                }
            })?)
        })
        .collect()
}

impl<'a> Side<'a> {
    fn rule(&self, name: &str) -> Option<&RuleDecl> {
        self.machine
            .rules
            .iter()
            .find(|r| r.name == name && is_input_rule(r))
    }

    fn is_automatic(&self) -> bool {
        self.machine.rules.iter().any(|r| !is_input_rule(r))
    }

    /// The initial configuration of the program with index `start`.
    fn start(&self, start: usize, tapes: &Tapes) -> Option<Node<'a>> {
        let session = MachineSession::init(
            &self.programs[start],
            &self.machine.name,
            tapes.clone(),
            NormativeLimits::DEFAULT,
        )
        .inspect_err(|end| self.faults.note(end))
        .ok()?;
        let initial = Val::step(StepVal {
            machine: self.machine.name.clone(),
            tapes: session.tapes().clone(),
            state: session.state().clone(),
            event: Val::None,
        });
        Some(Rc::new(Reached {
            config: Config {
                start,
                tapes: tapes.clone(),
                script: Vec::new(),
            },
            session,
            steps: vec![initial],
            map_argument: OnceCell::new(),
        }))
    }

    /// The start of every run in `runs`.
    fn starts(&self, runs: &[Config]) -> Vec<Node<'a>> {
        runs.iter()
            .filter_map(|c| self.start(c.start, &c.tapes))
            .collect()
    }

    /// [`Reached::call`] on `c`.
    fn call(&self, c: &Node<'a>, call: &Call) -> Result<Node<'a>, EvalOutcome> {
        c.call(call).inspect_err(|end| self.faults.note(end))
    }

    /// The first enabled automatic rule, in declaration order, returning `(rule_name, outcome)` on error.
    fn automatic_with_rule(&self, c: &Node<'a>) -> Result<Node<'a>, (String, EvalOutcome)> {
        let stuck = EvalOutcome::Refused(STUCK_REFUSAL.to_owned());
        for r in self.machine.rules.iter().filter(|r| !is_input_rule(r)) {
            match self.call(c, &(r.name.clone(), Vec::new())) {
                Err(e) if e == stuck => {}
                Ok(next) => return Ok(next),
                Err(err) => return Err((r.name.clone(), err)),
            }
        }
        Err((String::new(), stuck))
    }

    /// The first enabled automatic rule, in declaration order.
    fn automatic(&self, c: &Node<'a>) -> Result<Node<'a>, EvalOutcome> {
        self.automatic_with_rule(c).map_err(|(_, e)| e)
    }

    /// Every automatic rule enabled from `c`, in declaration order.
    fn all_automatics(&self, c: &Node<'a>) -> Vec<Result<Node<'a>, EvalOutcome>> {
        let stuck = EvalOutcome::Refused(STUCK_REFUSAL.to_owned());
        let mut out = Vec::new();
        for r in self.machine.rules.iter().filter(|r| !is_input_rule(r)) {
            match self.call(c, &(r.name.clone(), Vec::new())) {
                Err(e) if e == stuck => {}
                other => out.push(other),
            }
        }
        out
    }

    /// What the steps of `c` after its first `from` calls show: the return value of a call when
    /// `returns`, and every event whose variant is in `events`.
    fn observed(
        &self,
        c: &Reached<'_>,
        from: usize,
        returns: bool,
        events: &BTreeSet<&str>,
    ) -> Vec<Val> {
        let mut out = Vec::new();
        for (step, (rule, _)) in c.steps.iter().skip(1).zip(&c.config.script).skip(from) {
            let Val::Step(step) = step else {
                continue;
            };
            let Val::Some(event) = &step.event else {
                continue;
            };
            if self.rule(rule).is_some_and(returns_value) {
                if returns {
                    out.push((**event).clone());
                }
                continue;
            }
            match &**event {
                Val::Ctor(cv) if events.contains(cv.variant.as_str()) => {
                    out.push(Val::ctor("", cv.variant.clone(), cv.args.clone()));
                }
                Val::CtorStruct(csv) if events.contains(csv.variant.as_str()) => {
                    out.push(Val::ctor_struct("", csv.variant.clone(), csv.fields.clone()));
                }
                _ => {}
            }
        }
        out
    }

    fn event_variants(&self, core: &'a CoreProgram) -> Vec<&'a str> {
        let Some(TypeExpr::Named(name, _)) = &self.machine.emits else {
            return Vec::new();
        };
        core.enums
            .iter()
            .filter(|e| &e.name == name)
            .flat_map(|e| e.variants.iter().map(|v| v.name.as_str()))
            .collect()
    }

    fn show(&self, c: &Reached<'_>) -> String {
        let (tapes, state) = (c.session.tapes(), c.session.state());
        let calls: Vec<&str> = c.config.script.iter().map(|(r, _)| r.as_str()).collect();
        format!(
            "{} {tapes:?} in {state:?} after {calls:?}",
            self.machine.name
        )
    }

    fn sampled(&self, types: &TypeGen<'_>) -> Vec<Tapes> {
        let columns: Vec<Vec<Val>> = self
            .machine
            .tapes
            .iter()
            .map(|t| types.samples(&t.ty, SAMPLE_DEPTH, SAMPLES_PER_TYPE))
            .collect();
        rows(&columns, CONFIG_ROWS)
            .into_iter()
            .map(|row| {
                let names = self.machine.tapes.iter().map(|t| t.name.clone());
                names.zip(row).collect()
            })
            .collect()
    }
}

/// Up to `cap` rows that take one value of each column: all of them when they fit, else rows that
/// vary every column.
fn rows<T: Clone>(columns: &[Vec<T>], cap: usize) -> Vec<Vec<T>> {
    let total = columns
        .iter()
        .try_fold(1usize, |n, c| n.checked_mul(c.len()))
        .unwrap_or(usize::MAX);
    (0..total.min(cap))
        .map(|row| {
            let mut rest = row;
            let pick = |(i, column): (usize, &Vec<T>)| {
                let n = column.len();
                let at = if total <= cap {
                    let digit = rest % n;
                    rest /= n;
                    digit
                } else {
                    (row * (i + 1) + row / n) % n
                };
                column[at].clone()
            };
            columns.iter().enumerate().map(pick).collect()
        })
        .collect()
}

/// Abstract step whose match is searched.
#[derive(Clone, Debug)]
enum Label {
    Call(Call),
    Automatic,
}

/// Bounds governing bounded `D0` multi-step spec frontier search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrontierConfig {
    /// Maximum automatic implementation stutter steps per transition.
    pub max_impl_stutter: usize,
    /// Maximum abstract/spec steps (`0..=max_spec_steps`) explaining one implementation step.
    pub max_spec_steps: usize,
    /// Maximum surviving candidate spec states retained per frontier.
    pub max_frontier: usize,
    /// Maximum spec states expanded while searching explanations for one implementation step.
    pub max_spec_expansions: usize,
    /// Maximum reached implementation pairs explored from package tests.
    pub max_pairs: usize,
    /// Maximum exploration depth (implementation transitions from a start pair).
    pub max_depth: usize,
}

impl FrontierConfig {
    /// Default bounds with `max_impl_stutter` and [`DEFAULT_MAX_SPEC_STEPS`].
    #[must_use]
    pub const fn with_stutter(max_impl_stutter: usize) -> Self {
        Self {
            max_impl_stutter,
            max_spec_steps: DEFAULT_MAX_SPEC_STEPS,
            max_frontier: DEFAULT_MAX_FRONTIER,
            max_spec_expansions: DEFAULT_MAX_SPEC_EXPANSIONS,
            max_pairs: MAX_PAIRS,
            max_depth: DEFAULT_MAX_DEPTH,
        }
    }
}

impl Default for FrontierConfig {
    fn default() -> Self {
        Self::with_stutter(DEFAULT_MAX_STUTTER)
    }
}

/// Maximum spec candidate states recorded in a [`DivergencePostMortem`] or [`LockstepEntry`].
const MAX_POST_MORTEM_CANDIDATES: usize = 16;

/// Why a candidate specification state failed to match the diverging implementation step.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DeadCandidateReason {
    /// One or more top-level `&&` conjuncts of the refinement `map` evaluated to `false`.
    MapConjunctsFailed {
        /// Individual conjunct evaluations from [`slicing::eval_conjuncts`].
        conjuncts: Vec<ConjunctResult>,
    },
    /// The refinement `map` held, but observed events or return values disagreed.
    ObservedMismatch {
        /// Observed implementation events/returns (ITF JSON).
        impl_observed: Vec<serde_json::Value>,
        /// Observed specification events/returns (ITF JSON).
        spec_observed: Vec<serde_json::Value>,
    },
    /// Specification could not fire the matching transition (stuck or refused).
    SpecStuckOrRefused {
        /// Rule or transition label that could not fire on the spec side.
        attempted_rule: String,
        /// Specification refusal detail, if any.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refusal: Option<String>,
        /// Optional `why_not_rule` diagnosis explaining why the spec transition was disabled.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        why_not: Option<Box<WhyNotRuleResult>>,
    },
    /// Implementation refused the step while the specification candidate did not match that refusal.
    ImplRefused {
        /// Rule or label refused by the implementation.
        attempted_rule: String,
        /// Implementation refusal detail.
        impl_refusal: String,
    },
}

/// Diagnostic record for one candidate specification state that died at divergence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeadSpecCandidate {
    /// Candidate specification state snapshot.
    pub spec_state: SpecStateSnapshot,
    /// Number of spec steps taken from the last-good frontier (`0` if stuck before stepping).
    pub spec_steps: usize,
    /// Exact reason this candidate failed to match the diverging implementation step.
    pub reason: DeadCandidateReason,
}

/// Lockstep post-mortem attached to [`RefinementDivergence`] when `D0` frontier search diverges.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DivergencePostMortem {
    /// Specification machine name.
    pub spec_machine: String,
    /// Refinement `map` function name.
    pub map_fn: String,
    /// Surviving spec frontier states from the last matching step before divergence.
    pub last_good_spec_states: Vec<SpecStateSnapshot>,
    /// Per-candidate explanation of why every candidate spec state died at divergence.
    pub dead_spec_candidates: Vec<DeadSpecCandidate>,
    /// Step-by-step Impl <-> Spec frontier alignment entries up to and including divergence.
    pub lockstep: Vec<LockstepEntry>,
}

/// Concrete counterexample captured when `D0` frontier search returns [`FrontierVerdict::Diverged`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementDivergence {
    /// Name of the refinement that diverged.
    pub refinement: String,
    /// Implementation machine name.
    pub impl_machine: String,
    /// Step index in the concrete implementation trace where all spec candidates died.
    pub step: usize,
    /// Observed field, tape, event, or return summary that disagreed.
    pub mismatched_field: String,
    /// Reachability classification (`Reached` from tests or `Unreached` sampled pair).
    pub reachability: Reachability,
    /// Human-readable witness summary.
    pub witness: String,
    /// Initial implementation tape assignment for deterministic replay.
    pub init_tapes: BTreeMap<String, Val>,
    /// Optional initial implementation typestate variant name (`None` for stateless machines).
    pub init_state: Option<String>,
    /// Ordered replay actions reproducing the diverging implementation trace.
    pub actions: Vec<ReplayAction>,
    /// Exact automatic step counts parallel to `actions` (`Some(n)` for `Resume`, `None` for `Invoke`).
    pub resume_steps: Vec<Option<usize>>,
    /// Expected number of trace states (including `__init__`) when the divergence is replayed.
    pub expected_step_count: usize,
    /// Expected implementation tape assignment at the diverging state.
    pub expected_final_tapes: BTreeMap<String, Val>,
    /// Expected implementation typestate at the diverging state.
    pub expected_final_state: Val,
    /// Expected trace termination reason when the divergence is replayed.
    pub expected_end: TraceEnd,
    /// Normative execution limits matching the recorded divergence.
    pub limits: NormativeLimits,
    /// Lockstep divergence post-mortem (surviving prior spec frontier, dead candidate reasons,
    /// and Impl <-> Spec lockstep entries).
    pub post_mortem: Option<DivergencePostMortem>,
}

/// Four-valued verdict of bounded `D0` multi-step spec frontier search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrontierVerdict {
    /// Every explored impl transition had a matching spec explanation within bounds and all
    /// reachable states within budget were covered.
    Explained,
    /// Every explored prefix step was explained, while further states remain beyond the
    /// exploration depth or pair budget.
    PrefixExplained,
    /// All candidate spec explanations died for a concrete implementation trace.
    Diverged(Box<RefinementDivergence>),
    /// Search hit a frontier-size, expansion, or fuel budget before deciding, an `observes` entry
    /// was not compared, or the refinement has an unchecked `crash` clause.
    Inconclusive {
        /// Human-readable explanation of why the check was inconclusive.
        reason: String,
    },
}

/// Combined outcome of `D0` frontier search: its 4-valued [`FrontierVerdict`] and [`GateResult`].
pub struct FrontierOutcome {
    /// Four-valued frontier verdict.
    pub verdict: FrontierVerdict,
    /// Adequacy gate result for `D0`.
    pub gate: GateResult,
}

fn trace_ends_equivalent(actual: &TraceEnd, expected: &TraceEnd, trailing_resume: bool) -> bool {
    if actual == expected {
        return true;
    }
    match (actual, expected) {
        (TraceEnd::Refused(a), TraceEnd::Refused(b)) => {
            (a == "input-rule-not-enabled" && b == STUCK_REFUSAL)
                || (a == STUCK_REFUSAL && b == "input-rule-not-enabled")
        }
        (TraceEnd::Incomplete(reason), TraceEnd::Ok) => {
            trailing_resume && reason.starts_with("fuel-exhausted:")
        }
        _ => false,
    }
}

fn trace_matches_divergence(
    trace: &MachineTraceRecorder,
    divergence: &RefinementDivergence,
) -> bool {
    let trailing_resume = matches!(
        divergence.actions.last(),
        Some(ReplayAction::Resume | ReplayAction::ResumeSteps { .. })
    );
    if !trace_ends_equivalent(trace.end(), &divergence.expected_end, trailing_resume) {
        return false;
    }
    if trace.steps().len() != divergence.expected_step_count {
        return false;
    }
    let Some(last) = trace.steps().last() else {
        return false;
    };
    let Val::Step(step) = &last.state_after else {
        return false;
    };
    step.tapes == divergence.expected_final_tapes && step.state == divergence.expected_final_state
}

fn bounded_resume_actions(divergence: &RefinementDivergence) -> Vec<ReplayAction> {
    divergence
        .actions
        .iter()
        .enumerate()
        .map(|(idx, action)| match action {
            ReplayAction::Resume => {
                if let Some(Some(steps)) = divergence.resume_steps.get(idx) {
                    ReplayAction::ResumeSteps {
                        max_steps: *steps as u64,
                    }
                } else {
                    ReplayAction::Resume
                }
            }
            other => other.clone(),
        })
        .collect()
}

/// Builds a lossless `KAYOTRC` v2 [`KayotrcWriteInput`] for a concrete [`RefinementDivergence`]
/// with replay actions, declaration digests, and full [`WireRefinementMeta`] (`lockstep`,
/// `last_good_spec_states`, and `dead_spec_candidates_json`).
///
/// Replays the recorded actions before returning to verify the trace reaches the exact recorded
/// divergence, using exact per-segment `Resume` step counts when an intermediate automatic
/// segment stopped before quiescence.
///
/// # Errors
/// Returns [`CliError`] if the implementation machine is missing, its initial typestate cannot be
/// resealed, replay metadata construction fails, or replay fails to reproduce the recorded
/// divergence.
#[expect(
    clippy::too_many_lines,
    reason = "replays and packages refinement divergence into lossless KAYOTRC v2"
)]
pub fn build_refinement_divergence_ktrc(
    core: &CoreProgram,
    divergence: &RefinementDivergence,
) -> Result<KayotrcWriteInput, CliError> {
    let machine = core
        .resolve_machine(&divergence.impl_machine)
        .ok_or_else(|| {
            CliError::InvalidArgument(format!(
                "unknown implementation machine `{}` for refinement divergence",
                divergence.impl_machine
            ))
        })?;
    let effective_core =
        prepare_core_for_init_state(core, machine, divergence.init_state.as_deref())
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let trace_actions: Vec<TraceAction<'_>> = divergence
        .actions
        .iter()
        .map(ReplayAction::to_trace_action)
        .collect();
    let direct_trace = MachineTraceRecorder::record(
        &effective_core,
        &machine.name,
        divergence.init_tapes.clone(),
        &trace_actions,
        &BTreeMap::new(),
        divergence.limits,
    );
    let (trace, effective_actions, effective_limits, used_exact_resume_steps) =
        if trace_matches_divergence(&direct_trace, divergence) {
            (
                direct_trace,
                divergence.actions.clone(),
                divergence.limits,
                false,
            )
        } else {
            let exact_actions = bounded_resume_actions(divergence);
            let exact_limits = if divergence.expected_end == TraceEnd::Ok {
                NormativeLimits::DEFAULT
            } else {
                divergence.limits
            };
            let exact_trace_actions: Vec<TraceAction<'_>> = exact_actions
                .iter()
                .map(ReplayAction::to_trace_action)
                .collect();
            let exact = MachineTraceRecorder::record(
                &effective_core,
                &machine.name,
                divergence.init_tapes.clone(),
                &exact_trace_actions,
                &BTreeMap::new(),
                exact_limits,
            );
            if !trace_matches_divergence(&exact, divergence) {
                return Err(CliError::InvalidArgument(format!(
                    "divergence replay for `{}` failed to reproduce recorded step {} (expected {} state(s) ending {:?}, got {} state(s) ending {:?})",
                    divergence.refinement,
                    divergence.step,
                    divergence.expected_step_count,
                    divergence.expected_end,
                    exact.steps().len(),
                    exact.end(),
                )));
            }
            (exact, exact_actions, exact_limits, true)
        };
    let replay_meta = ReplayItfMeta::from_run(
        core,
        &machine.name,
        divergence.init_tapes.clone(),
        divergence.init_state.clone(),
        effective_limits,
        effective_actions,
        BTreeMap::new(),
    )?
    .with_def_digests(collect_def_digests(core));

    let ref_meta = WireRefinementMeta {
        name: divergence.refinement.clone(),
        verdict: "Diverged".to_owned(),
        step: divergence.step as u64,
        mismatched_field: divergence.mismatched_field.clone(),
        resume_steps: if used_exact_resume_steps {
            divergence
                .resume_steps
                .iter()
                .map(|opt| opt.map(|n| n as u64))
                .collect()
        } else {
            Vec::new()
        },
        spec_machine: divergence.post_mortem.as_ref().map(|pm| pm.spec_machine.clone()),
        map_fn: divergence.post_mortem.as_ref().map(|pm| pm.map_fn.clone()),
        lockstep: divergence
            .post_mortem
            .as_ref()
            .map_or_else(Vec::new, |pm| pm.lockstep.clone()),
        last_good_spec_states: divergence
            .post_mortem
            .as_ref()
            .map_or_else(Vec::new, |pm| pm.last_good_spec_states.clone()),
        dead_spec_candidates_json: divergence.post_mortem.as_ref().map_or_else(Vec::new, |pm| {
            pm.dead_spec_candidates
                .iter()
                .filter_map(|c| serde_json::to_value(c).ok())
                .collect()
        }),
    };

    let mut write_input = KayotrcWriteInput::from_recorder_and_meta(&trace, &replay_meta);
    write_input.extensions = Some(KayotrcExtensions {
        crash: None,
        refinement: Some(ref_meta),
    });
    Ok(write_input)
}

/// Exports a concrete [`RefinementDivergence`] as an ADR-015 ITF JSON trace with both
/// `#meta.kayo.replay` and `#meta.kayo.refinement` embedded via [`export_ktrc_to_itf_json`].
///
/// # Errors
/// Returns [`CliError`] if building the underlying `.ktrc` archive or exporting ITF fails.
pub fn export_refinement_divergence_itf(
    core: &CoreProgram,
    divergence: &RefinementDivergence,
) -> Result<serde_json::Value, CliError> {
    let write_input = build_refinement_divergence_ktrc(core, divergence)?;
    let bytes = write_kayotrc_bytes(&write_input)
        .map_err(|e| CliError::InvalidArgument(format!("divergence ktrc encode failed: {e}")))?;
    let mut reader = KayotrcReader::from_bytes(bytes)
        .map_err(|e| CliError::InvalidArgument(format!("divergence ktrc decode failed: {e}")))?;
    export_ktrc_to_itf_json(&mut reader)
        .map_err(|e| CliError::InvalidArgument(format!("divergence ITF export failed: {e}")))
}

/// Candidate spec states discovered by bounded multi-step BFS for one implementation transition.
struct SpecCandidates<'a> {
    /// `(spec_state, spec_steps_taken, origin_script_len)`
    ok_states: Vec<(Node<'a>, usize, usize)>,
    refusals: Vec<EvalOutcome>,
    budget_hit: Option<String>,
    fault: Option<EvalOutcome>,
}

/// One matched implementation step and its surviving candidate spec frontier.
struct MatchedStep<'a> {
    impl_steps: usize,
    spec_steps: usize,
    imp: Node<'a>,
    specs: Vec<Node<'a>>,
    truncated: bool,
    shown_events: Vec<String>,
}

/// Result of matching `first..=max_impl_stutter` impl automatic steps against candidate spec states.
struct MatchOutcome<'a> {
    matched: Option<MatchedStep<'a>>,
    first_obs_mismatch: Option<(Node<'a>, Node<'a>, Vec<Val>, Vec<Val>)>,
    last_imp: Node<'a>,
    undecided: Option<EvalOutcome>,
    fault: Option<EvalOutcome>,
}

/// Parameters for finalizing a frontier match result into observations and next frontier entry.
struct FinalizeContext<'a, 'b> {
    entry: &'b FrontierEntry<'a>,
    name: &'b str,
    returns: bool,
    is_call: bool,
    reachability: Reachability,
    ref_spec: &'b (Node<'a>, usize, usize),
    spec_cands: &'b [(Node<'a>, usize, usize)],
    budget_hit: Option<String>,
    fallback_imp: Option<Node<'a>>,
}

fn seen_outcome(related: bool, shown: Vec<Val>) -> EvalOutcome {
    EvalOutcome::Finished(Val::Tuple(
        Box::new(Val::Bool(related)),
        Box::new(Val::List(shown.into())),
    ))
}

struct Stutter<'a> {
    refinement: &'a str,
    core: &'a PreparedProgram<'a>,
    map: &'a FnDecl,
    imp: Side<'a>,
    spec: Side<'a>,
    /// Event variants in `observes`.
    events: BTreeSet<&'a str>,
    config: FrontierConfig,
}

/// Counts and observations of one `D0` run.
#[derive(Default)]
struct StutterRun {
    observations: Vec<DiffObservation>,
    failures: BTreeMap<String, (Reachability, String)>,
    interner: CodeInterner,
    pairs: [usize; 2],
    /// Why an entry of `observes` was not compared.
    unmatched: Vec<String>,
    /// Callable input rules of `imp` omitted from `observes` and never exercised by `D0`.
    unexercised_impl_rules: Vec<String>,
    /// Entries of `observes` that an agreeing step shows.
    compared: BTreeSet<String>,
    refused: usize,
    schedules: BTreeMap<usize, usize>,
    spec_schedules: BTreeMap<usize, usize>,
    prefix_truncated: bool,
    budget_reason: Option<String>,
    first_divergence: Option<RefinementDivergence>,
}

fn expr_uses_var_beyond_last(expr: &Expr, trace_param_ids: &BTreeSet<u32>) -> bool {
    match expr {
        Expr::Field { base, field, .. }
            if field == "last"
                && matches!(base.as_ref(), Expr::Var(v, _) if trace_param_ids.contains(&v.id)) =>
        {
            false
        }
        Expr::Var(v, _) if trace_param_ids.contains(&v.id) => true,
        Expr::Quantifier { list_id, pred, .. } => {
            trace_param_ids.contains(&list_id.id)
                || expr_uses_var_beyond_last(pred, trace_param_ids)
        }
        _ => {
            let mut found = false;
            for_each_child(expr, &mut |child| {
                if !found && expr_uses_var_beyond_last(child, trace_param_ids) {
                    found = true;
                }
            });
            found
        }
    }
}

fn map_depends_on_history(map: &FnDecl) -> bool {
    let trace_param_ids: BTreeSet<u32> = map
        .params
        .iter()
        .filter(|p| matches!(p.ty, TypeExpr::Trace(_)))
        .map(|p| p.id)
        .collect();
    if trace_param_ids.is_empty() {
        return false;
    }
    expr_uses_var_beyond_last(&map.body, &trace_param_ids)
}

fn state_dedup_key(c: &Reached<'_>, trace_sensitive: bool) -> String {
    if trace_sensitive {
        return format!("{:?}", c.steps);
    }
    format!("{:?}", c.steps.last())
}

fn frontier_state_key(entry: &FrontierEntry<'_>, trace_sensitive: bool) -> String {
    if trace_sensitive {
        let spec_keys: BTreeSet<String> = entry
            .specs
            .iter()
            .map(|s| format!("{:?}", s.steps))
            .collect();
        return format!("{:?}|{spec_keys:?}", entry.imp.steps);
    }
    let spec_keys: BTreeSet<String> = entry
        .specs
        .iter()
        .map(|s| format!("{:?}", s.steps.last()))
        .collect();
    format!("{:?}|{spec_keys:?}", entry.imp.steps.last())
}

fn diff_mismatched_field(imp: &Reached<'_>, spec: &Reached<'_>, map_name: &str, step_name: &str) -> String {
    let mut diffs: Vec<String> = Vec::new();
    for (k, iv) in imp.session.tapes() {
        if let Some(sv) = spec.session.tapes().get(k)
            && iv != sv
        {
            diffs.push(k.clone());
        }
    }
    if !diffs.is_empty() {
        return diffs.join(", ");
    }
    if imp.typestate() != spec.typestate() {
        return "__state".to_owned();
    }
    format!("map({map_name}) on {step_name}")
}

fn observed_mismatch_label(
    name: &str,
    returns: bool,
    imp_obs: &[Val],
    spec_obs: &[Val],
) -> String {
    for (i_val, s_val) in imp_obs.iter().zip(spec_obs.iter()) {
        if i_val != s_val {
            if let Some((_, variant)) = i_val.variant_path().or_else(|| s_val.variant_path()) {
                return variant.to_owned();
            }
            if returns {
                return name.to_owned();
            }
        }
    }
    for extra in imp_obs.iter().skip(spec_obs.len()).chain(spec_obs.iter().skip(imp_obs.len())) {
        if let Some((_, variant)) = extra.variant_path() {
            return variant.to_owned();
        }
    }
    name.to_owned()
}

fn init_state_of(machine: &CoreMachine, c: &Reached<'_>) -> Option<String> {
    if machine.states.is_empty() {
        return None;
    }
    match c.steps.first() {
        Some(Val::Step(step)) => step.state.variant_path().map(|(_, name)| name.to_owned()),
        _ => None,
    }
}

fn snapshot_reached(machine: &CoreMachine, c: &Reached<'_>) -> SpecStateSnapshot {
    let state = c.typestate();
    let state_value = (!machine.states.is_empty()).then(|| itf_value(c.session.state()));
    let tapes = c
        .session
        .tapes()
        .iter()
        .map(|(k, v)| (k.clone(), itf_value(v)))
        .collect();
    let script = c.config.script.iter().map(|(r, _)| r.clone()).collect();
    SpecStateSnapshot {
        state,
        state_value,
        tapes,
        script,
    }
}

fn snapshot_spec_frontier(machine: &CoreMachine, specs: &[Node<'_>]) -> Vec<SpecStateSnapshot> {
    specs
        .iter()
        .take(MAX_POST_MORTEM_CANDIDATES)
        .map(|s| snapshot_reached(machine, s))
        .collect()
}

fn initial_lockstep_entry(
    imp: &Reached<'_>,
    spec_machine: &CoreMachine,
    specs: &[Node<'_>],
) -> LockstepEntry {
    let impl_rule = imp
        .config
        .script
        .last()
        .map_or_else(|| "kayo::init".to_owned(), |(r, _)| r.clone());
    LockstepEntry {
        impl_step: imp.config.script.len(),
        impl_rule,
        impl_state: imp.typestate(),
        matched: true,
        spec_frontier_size: specs.len(),
        spec_frontier: snapshot_spec_frontier(spec_machine, specs),
        note: Some("initial related frontier".to_owned()),
    }
}

impl<'a> Stutter<'a> {
    fn trace_sensitive(&self) -> bool {
        map_depends_on_history(self.map)
    }

    fn related(&self, imp: &Reached<'_>, spec: &Reached<'_>) -> bool {
        self.map_outcome(imp, spec) == Some(EvalOutcome::Finished(Val::Bool(true)))
    }

    fn map_outcome(&self, imp: &Reached<'_>, spec: &Reached<'_>) -> Option<EvalOutcome> {
        let [i, s] = self.map.params.as_slice() else {
            return None;
        };
        let a = imp.map_argument(self.imp.machine, &i.ty)?;
        let b = spec.map_argument(self.spec.machine, &s.ty)?;
        let limits = NormativeLimits::DEFAULT;
        let outcome = self.core.eval_fn(&self.map.name, vec![a, b], limits);
        self.imp.faults.note(&outcome);
        Some(outcome)
    }

    /// Bounded BFS over `0..=max_steps` automatic spec transitions from `seeds`.
    fn expand_spec_automatics(
        &self,
        seeds: &[(Node<'a>, usize, usize)],
        max_steps: usize,
        expansions: &mut usize,
    ) -> SpecCandidates<'a> {
        let mut queue: VecDeque<(Node<'a>, usize, usize)> = VecDeque::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut out = SpecCandidates {
            ok_states: Vec::new(),
            refusals: Vec::new(),
            budget_hit: None,
            fault: None,
        };
        let trace_sensitive = self.trace_sensitive();
        for (node, depth, origin_len) in seeds {
            let obs = self.spec.observed(node, *origin_len, false, &self.events);
            let key = format!("{}|{obs:?}", state_dedup_key(node, trace_sensitive));
            if visited.insert(key) {
                queue.push_back((Rc::clone(node), *depth, *origin_len));
            }
        }
        while let Some((cur, depth, origin_len)) = queue.pop_front() {
            out.ok_states.push((Rc::clone(&cur), depth, origin_len));
            if depth >= max_steps || !self.spec.is_automatic() {
                continue;
            }
            let autos = self.spec.all_automatics(&cur);
            if autos.is_empty() {
                continue;
            }
            if *expansions >= self.config.max_spec_expansions {
                out.budget_hit.get_or_insert_with(|| {
                    format!(
                        "spec frontier expansion cap ({}) reached",
                        self.config.max_spec_expansions
                    )
                });
                break;
            }
            *expansions += 1;
            for res in autos {
                match res {
                    Ok(next) => {
                        let obs = self.spec.observed(&next, origin_len, false, &self.events);
                        let key = format!("{}|{obs:?}", state_dedup_key(&next, trace_sensitive));
                        if visited.insert(key) {
                            queue.push_back((next, depth + 1, origin_len));
                        }
                    }
                    Err(end @ EvalOutcome::SoundnessFault { .. }) => {
                        out.fault = Some(end);
                        return out;
                    }
                    Err(EvalOutcome::Incomplete { reason }) => {
                        out.budget_hit.get_or_insert(reason);
                    }
                    Err(refused @ EvalOutcome::Refused(_)) => {
                        out.refusals.push(refused);
                    }
                    Err(EvalOutcome::Finished(_)) => {}
                }
            }
        }
        out
    }

    /// Candidate spec states for `Label::Call(call)`: `p` pre-call automatic steps, `call`, then
    /// `q` post-call automatic steps with `p + q <= max_spec_steps`.
    fn spec_candidates_for_call(&self, frontier: &[Node<'a>], call: &Call) -> SpecCandidates<'a> {
        let mut expansions = 0usize;
        let seeds: Vec<(Node<'a>, usize, usize)> = frontier
            .iter()
            .map(|s| (Rc::clone(s), 0, s.config.script.len()))
            .collect();
        let pre = self.expand_spec_automatics(&seeds, self.config.max_spec_steps, &mut expansions);
        if pre.fault.is_some() {
            return pre;
        }
        let mut out = SpecCandidates {
            ok_states: Vec::new(),
            refusals: pre.refusals,
            budget_hit: pre.budget_hit,
            fault: None,
        };
        let mut post_seeds: Vec<(Node<'a>, usize, usize)> = Vec::new();
        for (pre_s, pre_steps, origin_len) in pre.ok_states {
            match self.spec.call(&pre_s, call) {
                Ok(post_s) => post_seeds.push((post_s, pre_steps, origin_len)),
                Err(end @ EvalOutcome::SoundnessFault { .. }) => {
                    out.fault = Some(end);
                    return out;
                }
                Err(EvalOutcome::Incomplete { reason }) => {
                    out.budget_hit.get_or_insert(reason);
                }
                Err(refused @ EvalOutcome::Refused(_)) => {
                    out.refusals.push(refused);
                }
                Err(EvalOutcome::Finished(_)) => {}
            }
        }
        if post_seeds.is_empty() {
            return out;
        }
        let post =
            self.expand_spec_automatics(&post_seeds, self.config.max_spec_steps, &mut expansions);
        if post.fault.is_some() {
            return post;
        }
        if let Some(reason) = post.budget_hit {
            out.budget_hit.get_or_insert(reason);
        }
        out.refusals.extend(post.refusals);
        out.ok_states = post
            .ok_states
            .into_iter()
            .map(|(node, auto_steps, origin_len)| (node, auto_steps + 1, origin_len))
            .collect();
        out
    }

    fn match_spec_candidates_at_step(
        &self,
        taken: usize,
        cur: &Node<'a>,
        imp_obs: &[Val],
        spec_cands: &[(Node<'a>, usize, usize)],
        returns: bool,
        acc: &mut MatchOutcome<'a>,
    ) -> Result<Option<MatchedStep<'a>>, EvalOutcome> {
        let mut matched_specs: Vec<Node<'a>> = Vec::new();
        let mut seen_specs: BTreeSet<String> = BTreeSet::new();
        let mut min_spec_steps: Option<usize> = None;
        let mut shown_events: Vec<String> = Vec::new();
        let mut truncated = false;
        for (s_cand, spec_steps, origin_len) in spec_cands {
            match self.map_outcome(cur, s_cand) {
                Some(EvalOutcome::Finished(Val::Bool(true))) => {
                    let spec_obs = self.spec.observed(s_cand, *origin_len, returns, &self.events);
                    if imp_obs == spec_obs {
                        let events = self
                            .spec
                            .observed(s_cand, *origin_len, false, &self.events)
                            .into_iter()
                            .filter_map(|e| Some(e.variant_path()?.1.to_owned()))
                            .filter(|v| self.spec.rule(v).is_none());
                        shown_events.extend(events);
                        min_spec_steps = Some(
                            min_spec_steps.map_or(*spec_steps, |m| m.min(*spec_steps)),
                        );
                        if seen_specs.insert(state_dedup_key(s_cand, self.trace_sensitive())) {
                            if matched_specs.len() < self.config.max_frontier {
                                matched_specs.push(Rc::clone(s_cand));
                            } else {
                                truncated = true;
                            }
                        }
                    } else if acc.first_obs_mismatch.is_none() {
                        acc.first_obs_mismatch =
                            Some((Rc::clone(cur), Rc::clone(s_cand), imp_obs.to_vec(), spec_obs));
                    }
                }
                Some(end @ EvalOutcome::SoundnessFault { .. }) => return Err(end),
                Some(end @ EvalOutcome::Incomplete { .. }) => {
                    acc.undecided.get_or_insert(end);
                }
                Some(EvalOutcome::Finished(_) | EvalOutcome::Refused(_)) | None => {}
            }
        }
        if matched_specs.is_empty() {
            Ok(None)
        } else {
            Ok(Some(MatchedStep {
                impl_steps: taken,
                spec_steps: min_spec_steps.unwrap_or(0),
                imp: Rc::clone(cur),
                specs: matched_specs,
                truncated,
                shown_events,
            }))
        }
    }

    /// Searches `first..=max_impl_stutter` automatic impl steps from `imp_start` against
    /// `spec_cands`, collecting all matching spec candidates for the earliest matching impl count.
    fn match_frontier(
        &self,
        imp_origin_len: usize,
        imp_start: &Node<'a>,
        spec_cands: &[(Node<'a>, usize, usize)],
        first_taken: usize,
        max_taken: usize,
        returns: bool,
    ) -> MatchOutcome<'a> {
        let mut out = MatchOutcome {
            matched: None,
            first_obs_mismatch: None,
            last_imp: Rc::clone(imp_start),
            undecided: None,
            fault: None,
        };
        for taken in first_taken..=max_taken {
            let cur = Rc::clone(&out.last_imp);
            let imp_obs = self.imp.observed(&cur, imp_origin_len, returns, &self.events);
            match self.match_spec_candidates_at_step(
                taken,
                &cur,
                &imp_obs,
                spec_cands,
                returns,
                &mut out,
            ) {
                Err(fault) => {
                    out.undecided = None;
                    out.fault = Some(fault);
                    return out;
                }
                Ok(Some(matched)) => {
                    out.matched = Some(matched);
                    return out;
                }
                Ok(None) => {}
            }
            if taken == max_taken {
                break;
            }
            match self.imp.automatic(&cur) {
                Ok(next) => out.last_imp = next,
                Err(EvalOutcome::Refused(code)) if code == STUCK_REFUSAL => break,
                Err(end @ EvalOutcome::SoundnessFault { .. }) => {
                    out.undecided = None;
                    out.fault = Some(end);
                    return out;
                }
                Err(end @ EvalOutcome::Incomplete { .. }) => {
                    out.undecided.get_or_insert(end);
                    break;
                }
                Err(_) if out.first_obs_mismatch.is_some() || out.undecided.is_some() => break,
                Err(end) => {
                    out.undecided.get_or_insert(end);
                    break;
                }
            }
        }
        out
    }

    #[expect(clippy::too_many_arguments, reason = "constructs full RefinementDivergence with post-mortem")]
    fn build_divergence(
        &self,
        failing_imp: &Node<'a>,
        refused_call: Option<&Call>,
        mismatched_field: String,
        reachability: Reachability,
        witness: String,
        expected_end: TraceEnd,
        post_mortem: DivergencePostMortem,
    ) -> RefinementDivergence {
        let mut actions: Vec<ReplayAction> = Vec::new();
        let mut resume_steps: Vec<Option<usize>> = Vec::new();
        let mut trailing_auto_steps = 0usize;
        let mut max_earlier_auto_steps = 0usize;
        for (rule, args) in &failing_imp.config.script {
            if self.imp.rule(rule).is_some() {
                max_earlier_auto_steps = max_earlier_auto_steps.max(trailing_auto_steps);
                trailing_auto_steps = 0;
                actions.push(ReplayAction::invoke(rule.clone(), args.clone()));
                resume_steps.push(None);
            } else {
                if !matches!(actions.last(), Some(ReplayAction::Resume)) {
                    actions.push(ReplayAction::Resume);
                    resume_steps.push(Some(0));
                }
                if let Some(Some(count)) = resume_steps.last_mut() {
                    *count += 1;
                }
                trailing_auto_steps += 1;
            }
        }
        if let Some((rule, args)) = refused_call {
            if self.imp.rule(rule).is_some() {
                actions.push(ReplayAction::invoke(rule.clone(), args.clone()));
                resume_steps.push(None);
                trailing_auto_steps = 0;
            } else {
                if !matches!(actions.last(), Some(ReplayAction::Resume)) {
                    actions.push(ReplayAction::Resume);
                    resume_steps.push(Some(0));
                }
                if let Some(Some(count)) = resume_steps.last_mut() {
                    *count += 1;
                }
                trailing_auto_steps += 1;
            }
        }
        let mut limits = NormativeLimits::DEFAULT;
        if refused_call.is_none()
            && trailing_auto_steps > 0
            && matches!(actions.last(), Some(ReplayAction::Resume))
            && self.imp.automatic(failing_imp).is_ok()
        {
            limits.machine_steps = trailing_auto_steps.max(max_earlier_auto_steps) as u64;
        }
        let step = failing_imp.config.script.len() + usize::from(refused_call.is_some());
        RefinementDivergence {
            refinement: self.refinement.to_owned(),
            impl_machine: self.imp.machine.name.clone(),
            step,
            mismatched_field,
            reachability,
            witness,
            init_tapes: failing_imp.config.tapes.clone(),
            init_state: init_state_of(self.imp.machine, failing_imp),
            actions,
            resume_steps,
            expected_step_count: failing_imp.steps.len(),
            expected_final_tapes: failing_imp.session.tapes().clone(),
            expected_final_state: failing_imp.session.state().clone(),
            expected_end,
            limits,
            post_mortem: Some(post_mortem),
        }
    }

    fn build_post_mortem(
        &self,
        entry: &FrontierEntry<'a>,
        failing_imp: &Node<'a>,
        diverging_rule: &str,
        mismatched_field: &str,
        refused_call: Option<&Call>,
        dead_spec_candidates: Vec<DeadSpecCandidate>,
    ) -> DivergencePostMortem {
        let last_good_spec_states = snapshot_spec_frontier(self.spec.machine, &entry.specs);
        let mut lockstep = entry.lockstep.clone();
        let impl_step = failing_imp.config.script.len() + usize::from(refused_call.is_some());
        lockstep.push(LockstepEntry {
            impl_step,
            impl_rule: diverging_rule.to_owned(),
            impl_state: failing_imp.typestate(),
            matched: false,
            spec_frontier_size: 0,
            spec_frontier: Vec::new(),
            note: Some(format!("diverged: {mismatched_field}")),
        });
        DivergencePostMortem {
            spec_machine: self.spec.machine.name.clone(),
            map_fn: self.map.name.clone(),
            last_good_spec_states,
            dead_spec_candidates,
            lockstep,
        }
    }

    fn diagnose_dead_map_candidates(
        &self,
        entry: &FrontierEntry<'a>,
        failing_imp: &Node<'a>,
        spec_cands: &[(Node<'a>, usize, usize)],
        returns: bool,
    ) -> Vec<DeadSpecCandidate> {
        let imp_obs = self.imp.observed(
            failing_imp,
            entry.imp.config.script.len(),
            returns,
            &self.events,
        );
        let Some([i_param, s_param]) = self.map.params.get(0..2) else {
            return Vec::new();
        };
        let Some(imp_arg) = failing_imp.map_argument(self.imp.machine, &i_param.ty) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (s_cand, spec_steps, origin_len) in spec_cands.iter().take(MAX_POST_MORTEM_CANDIDATES) {
            let spec_state = snapshot_reached(self.spec.machine, s_cand);
            let Some(spec_arg) = s_cand.map_argument(self.spec.machine, &s_param.ty) else {
                continue;
            };
            let conjuncts = slicing::eval_conjuncts(
                self.core.program(),
                &self.map.name,
                &imp_arg,
                &spec_arg,
            )
            .unwrap_or_default();
            let reason = if !conjuncts.is_empty() && conjuncts.iter().all(|c| c.passed) {
                let spec_obs = self.spec.observed(s_cand, *origin_len, returns, &self.events);
                DeadCandidateReason::ObservedMismatch {
                    impl_observed: imp_obs.iter().map(itf_value).collect(),
                    spec_observed: spec_obs.iter().map(itf_value).collect(),
                }
            } else {
                DeadCandidateReason::MapConjunctsFailed { conjuncts }
            };
            out.push(DeadSpecCandidate {
                spec_state,
                spec_steps: *spec_steps,
                reason,
            });
        }
        out
    }

    fn record_observation(
        &self,
        run: &mut StutterRun,
        entry: &FrontierEntry<'a>,
        name: &str,
        reachability: Reachability,
        want: &EvalOutcome,
        have: &EvalOutcome,
    ) -> String {
        let case = format!("#{} `{name}`", run.observations.len());
        let witness = format!(
            "`{name}` from {} related by `{}` to {}: abstract outcome {want:?}, implementation outcome {have:?}",
            self.imp.show(&entry.imp),
            self.map.name,
            self.spec.show(&entry.specs[0])
        );
        run.failures
            .insert(case.clone(), (reachability, witness.clone()));
        run.observations.push(DiffObservation {
            case,
            spec: want.to_kayo_run(&mut run.interner),
            impl_legs: BTreeMap::from([(
                "CoreEval".to_owned(),
                have.to_kayo_run(&mut run.interner),
            )]),
        });
        witness
    }

    /// Checks `label` from a related `(imp, spec_frontier)` entry and returns the next frontier.
    fn check(
        &self,
        run: &mut StutterRun,
        entry: &FrontierEntry<'a>,
        label: &Label,
        reachability: Reachability,
    ) -> Option<FrontierEntry<'a>> {
        if self.config.max_frontier == 0 {
            let reason = "spec frontier cap (0) exhausted".to_owned();
            run.budget_reason.get_or_insert_with(|| reason.clone());
            let end = EvalOutcome::Incomplete { reason };
            let want = EvalOutcome::Finished(Val::Tuple(
                Box::new(Val::Bool(true)),
                Box::new(Val::List(Vec::new().into())),
            ));
            self.record_observation(run, entry, "frontier", reachability, &want, &end);
            return None;
        }
        match label {
            Label::Call(call) => self.check_call(run, entry, call, reachability),
            Label::Automatic => self.check_automatic(run, entry, reachability),
        }
    }

    #[expect(clippy::too_many_lines, reason = "handles matched frontier advance, undecided/budget stops, and divergence post-mortem")]
    fn finalize_match_outcome(
        &self,
        run: &mut StutterRun,
        res: MatchOutcome<'a>,
        ctx: FinalizeContext<'a, '_>,
    ) -> Option<FrontierEntry<'a>> {
        if res.fault.is_some() {
            return None;
        }
        if let Some(matched) = res.matched {
            *run.schedules.entry(matched.impl_steps).or_default() += 1;
            *run.spec_schedules.entry(matched.spec_steps).or_default() += 1;
            let shown = self.imp.observed(
                &matched.imp,
                ctx.entry.imp.config.script.len(),
                ctx.returns,
                &self.events,
            );
            let ok_val = seen_outcome(true, shown);
            if ctx.is_call {
                run.compared.insert(ctx.name.to_owned());
            }
            run.compared.extend(matched.shown_events);
            self.record_observation(run, ctx.entry, ctx.name, ctx.reachability, &ok_val, &ok_val);
            let mut lockstep = ctx.entry.lockstep.clone();
            let impl_rule = matched
                .imp
                .config
                .script
                .last()
                .map_or_else(|| ctx.name.to_owned(), |(r, _)| r.clone());
            lockstep.push(LockstepEntry {
                impl_step: matched.imp.config.script.len(),
                impl_rule,
                impl_state: matched.imp.typestate(),
                matched: true,
                spec_frontier_size: matched.specs.len(),
                spec_frontier: snapshot_spec_frontier(self.spec.machine, &matched.specs),
                note: Some(format!(
                    "{} impl stutter, {} spec step(s)",
                    matched.impl_steps, matched.spec_steps
                )),
            });
            return Some(FrontierEntry {
                imp: matched.imp,
                specs: matched.specs,
                depth: ctx.entry.depth + 1,
                frontier_truncated: ctx.entry.frontier_truncated || matched.truncated,
                lockstep,
            });
        }
        let want_obs = self
            .spec
            .observed(&ctx.ref_spec.0, ctx.ref_spec.2, ctx.returns, &self.events);
        let want = seen_outcome(true, want_obs);
        if let Some(end) = res.undecided {
            if let EvalOutcome::Incomplete { reason } = &end {
                run.budget_reason.get_or_insert_with(|| reason.clone());
            }
            self.record_observation(run, ctx.entry, ctx.name, ctx.reachability, &want, &end);
            return None;
        }
        if let Some(reason) = ctx.budget_hit.or_else(|| {
            ctx.entry
                .frontier_truncated
                .then(|| "spec frontier cap truncated candidate states".to_owned())
        }) {
            run.budget_reason.get_or_insert_with(|| reason.clone());
            let have = EvalOutcome::Incomplete { reason };
            self.record_observation(run, ctx.entry, ctx.name, ctx.reachability, &want, &have);
            return None;
        }
        let (have, failing_imp, mismatched_field) =
            if let Some((i_m, _s_m, imp_obs, spec_obs)) = res.first_obs_mismatch {
                let field = observed_mismatch_label(ctx.name, ctx.returns, &imp_obs, &spec_obs);
                (seen_outcome(true, imp_obs), i_m, field)
            } else {
                let fail_node = ctx.fallback_imp.unwrap_or(res.last_imp);
                let imp_obs = self.imp.observed(
                    &fail_node,
                    ctx.entry.imp.config.script.len(),
                    ctx.returns,
                    &self.events,
                );
                let field = diff_mismatched_field(
                    &fail_node,
                    &ctx.ref_spec.0,
                    &self.map.name,
                    ctx.name,
                );
                (seen_outcome(false, imp_obs), fail_node, field)
            };
        let witness =
            self.record_observation(run, ctx.entry, ctx.name, ctx.reachability, &want, &have);
        if run.first_divergence.is_none() {
            let dead = self.diagnose_dead_map_candidates(
                ctx.entry,
                &failing_imp,
                ctx.spec_cands,
                ctx.returns,
            );
            let diverging_rule = failing_imp
                .config
                .script
                .last()
                .map_or_else(|| ctx.name.to_owned(), |(r, _)| r.clone());
            let post_mortem = self.build_post_mortem(
                ctx.entry,
                &failing_imp,
                &diverging_rule,
                &mismatched_field,
                None,
                dead,
            );
            run.first_divergence = Some(self.build_divergence(
                &failing_imp,
                None,
                mismatched_field,
                ctx.reachability,
                witness,
                TraceEnd::Ok,
                post_mortem,
            ));
        }
        None
    }

    fn check_call(
        &self,
        run: &mut StutterRun,
        entry: &FrontierEntry<'a>,
        call: &Call,
        reachability: Reachability,
    ) -> Option<FrontierEntry<'a>> {
        let name = call.0.as_str();
        let returns = [&self.spec, &self.imp]
            .iter()
            .all(|side| side.rule(name).is_some_and(returns_value));
        let after_imp = self.imp.call(&entry.imp, call);
        let spec_cands = self.spec_candidates_for_call(&entry.specs, call);
        if spec_cands.fault.is_some() {
            return None;
        }
        let i0 = match after_imp {
            Ok(i0) => i0,
            Err(EvalOutcome::SoundnessFault { .. }) => return None,
            Err(end @ EvalOutcome::Incomplete { .. }) => {
                let want = seen_outcome(true, Vec::new());
                self.record_observation(run, entry, name, reachability, &want, &end);
                return None;
            }
            Err(imp_refused @ EvalOutcome::Refused(_)) => {
                self.handle_call_refusal(run, entry, call, &spec_cands, &imp_refused, reachability);
                return None;
            }
            Err(other) => {
                let want = seen_outcome(true, Vec::new());
                self.record_observation(run, entry, name, reachability, &want, &other);
                return None;
            }
        };
        if spec_cands.ok_states.is_empty() {
            self.handle_empty_spec_call(run, entry, call, &i0, spec_cands, reachability);
            return None;
        }
        let res = self.match_frontier(
            entry.imp.config.script.len(),
            &i0,
            &spec_cands.ok_states,
            0,
            self.config.max_impl_stutter,
            returns,
        );
        self.finalize_match_outcome(
            run,
            res,
            FinalizeContext {
                entry,
                name,
                returns,
                is_call: true,
                reachability,
                ref_spec: &spec_cands.ok_states[0],
                spec_cands: &spec_cands.ok_states,
                budget_hit: spec_cands.budget_hit,
                fallback_imp: None,
            },
        )
    }

    fn handle_call_refusal(
        &self,
        run: &mut StutterRun,
        entry: &FrontierEntry<'a>,
        call: &Call,
        spec_cands: &SpecCandidates<'a>,
        imp_refused: &EvalOutcome,
        reachability: Reachability,
    ) {
        let name = call.0.as_str();
        if spec_cands.refusals.iter().any(|r| r == imp_refused) {
            run.refused += 1;
            return;
        }
        if let Some(reason) = spec_cands.budget_hit.clone().or_else(|| {
            entry
                .frontier_truncated
                .then(|| "spec frontier cap truncated candidate states".to_owned())
        }) {
            run.budget_reason.get_or_insert_with(|| reason.clone());
            let want = seen_outcome(true, Vec::new());
            let have = EvalOutcome::Incomplete { reason };
            self.record_observation(run, entry, name, reachability, &want, &have);
            return;
        }
        let want = if !spec_cands.ok_states.is_empty() {
            seen_outcome(true, Vec::new())
        } else if let Some(spec_refused) = spec_cands.refusals.first() {
            spec_refused.clone()
        } else {
            seen_outcome(true, Vec::new())
        };
        let witness = self.record_observation(run, entry, name, reachability, &want, imp_refused);
        if run.first_divergence.is_none() {
            let mismatched_field = format!("refusal({name})");
            let dead: Vec<DeadSpecCandidate> = if spec_cands.ok_states.is_empty() {
                entry
                    .specs
                    .iter()
                    .take(MAX_POST_MORTEM_CANDIDATES)
                    .map(|s| DeadSpecCandidate {
                        spec_state: snapshot_reached(self.spec.machine, s),
                        spec_steps: 0,
                        reason: DeadCandidateReason::ImplRefused {
                            attempted_rule: name.to_owned(),
                            impl_refusal: format!("{imp_refused:?}"),
                        },
                    })
                    .collect()
            } else {
                spec_cands
                    .ok_states
                    .iter()
                    .take(MAX_POST_MORTEM_CANDIDATES)
                    .map(|(s, steps, _)| DeadSpecCandidate {
                        spec_state: snapshot_reached(self.spec.machine, s),
                        spec_steps: *steps,
                        reason: DeadCandidateReason::ImplRefused {
                            attempted_rule: name.to_owned(),
                            impl_refusal: format!("{imp_refused:?}"),
                        },
                    })
                    .collect()
            };
            let post_mortem = self.build_post_mortem(
                entry,
                &entry.imp,
                name,
                &mismatched_field,
                Some(call),
                dead,
            );
            run.first_divergence = Some(self.build_divergence(
                &entry.imp,
                Some(call),
                mismatched_field,
                reachability,
                witness,
                TraceEnd::from(imp_refused.clone()),
                post_mortem,
            ));
        }
    }

    fn handle_empty_spec_call(
        &self,
        run: &mut StutterRun,
        entry: &FrontierEntry<'a>,
        call: &Call,
        i0: &Node<'a>,
        spec_cands: SpecCandidates<'a>,
        reachability: Reachability,
    ) {
        let name = call.0.as_str();
        if let Some(reason) = spec_cands.budget_hit.or_else(|| {
            entry
                .frontier_truncated
                .then(|| "spec frontier cap truncated candidate states".to_owned())
        }) {
            run.budget_reason.get_or_insert_with(|| reason.clone());
            let want = seen_outcome(true, Vec::new());
            let have = EvalOutcome::Incomplete { reason };
            self.record_observation(run, entry, name, reachability, &want, &have);
            return;
        }
        let want = spec_cands
            .refusals
            .first()
            .cloned()
            .unwrap_or_else(|| EvalOutcome::Refused(STUCK_REFUSAL.to_owned()));
        let have = seen_outcome(true, Vec::new());
        let witness = self.record_observation(run, entry, name, reachability, &want, &have);
        if run.first_divergence.is_none() {
            let mismatched_field = format!("refusal({name})");
            let refusal_str = spec_cands.refusals.first().map(|r| format!("{r:?}"));
            let dead: Vec<DeadSpecCandidate> = entry
                .specs
                .iter()
                .take(MAX_POST_MORTEM_CANDIDATES)
                .map(|s| {
                    let why_not = slicing::why_not_rule_on_state(
                        self.core.program(),
                        &self.spec.machine.name,
                        s.session.tapes(),
                        s.session.state(),
                        name,
                        Some(&call.1),
                    )
                    .ok()
                    .map(Box::new);
                    DeadSpecCandidate {
                        spec_state: snapshot_reached(self.spec.machine, s),
                        spec_steps: 0,
                        reason: DeadCandidateReason::SpecStuckOrRefused {
                            attempted_rule: name.to_owned(),
                            refusal: refusal_str.clone(),
                            why_not,
                        },
                    }
                })
                .collect();
            let post_mortem = self.build_post_mortem(
                entry,
                i0,
                name,
                &mismatched_field,
                None,
                dead,
            );
            run.first_divergence = Some(self.build_divergence(
                i0,
                None,
                mismatched_field,
                reachability,
                witness,
                TraceEnd::Ok,
                post_mortem,
            ));
        }
    }

    fn handle_automatic_refusal(
        &self,
        run: &mut StutterRun,
        entry: &FrontierEntry<'a>,
        refused_rule: &str,
        imp_refused: EvalOutcome,
        reachability: Reachability,
    ) {
        let mut expansions = 0usize;
        let seeds: Vec<(Node<'a>, usize, usize)> = entry
            .specs
            .iter()
            .map(|s| (Rc::clone(s), 0, s.config.script.len()))
            .collect();
        let spec_cands =
            self.expand_spec_automatics(&seeds, self.config.max_spec_steps, &mut expansions);
        if spec_cands.fault.is_some() {
            return;
        }
        if spec_cands.refusals.iter().any(|r| r == &imp_refused) {
            run.refused += 1;
            return;
        }
        if let Some(reason) = spec_cands.budget_hit.or_else(|| {
            entry
                .frontier_truncated
                .then(|| "spec frontier cap truncated candidate states".to_owned())
        }) {
            run.budget_reason.get_or_insert_with(|| reason.clone());
            let want = seen_outcome(true, Vec::new());
            let have = EvalOutcome::Incomplete { reason };
            self.record_observation(run, entry, "automatic step", reachability, &want, &have);
            return;
        }
        let want = seen_outcome(true, Vec::new());
        let witness = self.record_observation(
            run,
            entry,
            "automatic step",
            reachability,
            &want,
            &imp_refused,
        );
        if run.first_divergence.is_none() {
            let refused_call = (refused_rule.to_owned(), Vec::new());
            let mismatched_field = "automatic refusal".to_owned();
            let dead: Vec<DeadSpecCandidate> = spec_cands
                .ok_states
                .iter()
                .take(MAX_POST_MORTEM_CANDIDATES)
                .map(|(s, steps, _)| DeadSpecCandidate {
                    spec_state: snapshot_reached(self.spec.machine, s),
                    spec_steps: *steps,
                    reason: DeadCandidateReason::ImplRefused {
                        attempted_rule: refused_rule.to_owned(),
                        impl_refusal: format!("{imp_refused:?}"),
                    },
                })
                .collect();
            let post_mortem = self.build_post_mortem(
                entry,
                &entry.imp,
                refused_rule,
                &mismatched_field,
                Some(&refused_call),
                dead,
            );
            run.first_divergence = Some(self.build_divergence(
                &entry.imp,
                Some(&refused_call),
                mismatched_field,
                reachability,
                witness,
                TraceEnd::from(imp_refused),
                post_mortem,
            ));
        }
    }

    fn check_automatic(
        &self,
        run: &mut StutterRun,
        entry: &FrontierEntry<'a>,
        reachability: Reachability,
    ) -> Option<FrontierEntry<'a>> {
        let i1 = match self.imp.automatic_with_rule(&entry.imp) {
            Ok(i1) => i1,
            Err((_, EvalOutcome::SoundnessFault { .. })) => return None,
            Err((_, end @ EvalOutcome::Incomplete { .. })) => {
                let want = seen_outcome(true, Vec::new());
                self.record_observation(run, entry, "automatic step", reachability, &want, &end);
                return None;
            }
            Err((_, EvalOutcome::Refused(code))) if code == STUCK_REFUSAL => {
                let any_spec_auto = entry
                    .specs
                    .iter()
                    .any(|s| !self.spec.all_automatics(s).is_empty());
                if !any_spec_auto {
                    run.refused += 1;
                }
                return None;
            }
            Err((refused_rule, imp_refused @ EvalOutcome::Refused(_))) => {
                self.handle_automatic_refusal(run, entry, &refused_rule, imp_refused, reachability);
                return None;
            }
            Err((_, other)) => {
                let want = seen_outcome(true, Vec::new());
                self.record_observation(run, entry, "automatic step", reachability, &want, &other);
                return None;
            }
        };
        let mut expansions = 0usize;
        let seeds: Vec<(Node<'a>, usize, usize)> = entry
            .specs
            .iter()
            .map(|s| (Rc::clone(s), 0, s.config.script.len()))
            .collect();
        let spec_cands =
            self.expand_spec_automatics(&seeds, self.config.max_spec_steps, &mut expansions);
        if spec_cands.fault.is_some() {
            return None;
        }
        let name = if spec_cands.ok_states.iter().all(|(_, d, _)| *d == 0) {
            "stutter"
        } else {
            "automatic step"
        };
        let res = self.match_frontier(
            entry.imp.config.script.len(),
            &i1,
            &spec_cands.ok_states,
            1,
            self.config.max_impl_stutter.max(1),
            false,
        );
        let ref_spec = spec_cands
            .ok_states
            .iter()
            .find(|(_, d, _)| *d > 0)
            .unwrap_or(&spec_cands.ok_states[0]);
        self.finalize_match_outcome(
            run,
            res,
            FinalizeContext {
                entry,
                name,
                returns: false,
                is_call: false,
                reachability,
                ref_spec,
                spec_cands: &spec_cands.ok_states,
                budget_hit: spec_cands.budget_hit,
                fallback_imp: Some(i1),
            },
        )
    }

    /// Labels to check, and why each entry of `observes` without one is not compared.
    fn labels(
        &self,
        observes: &[String],
        types: &TypeGen<'_>,
        tested: &[Call],
    ) -> (Vec<Label>, Vec<String>) {
        let mut labels = Vec::new();
        let mut unmatched = Vec::new();
        if self.imp.is_automatic() || self.spec.is_automatic() {
            labels.push(Label::Automatic);
        }
        for name in observes {
            let (i, s) = match (self.imp.rule(name), self.spec.rule(name)) {
                (Some(i), Some(s)) => (i, s),
                (None, None) if self.events.contains(name.as_str()) => continue,
                (i, _) => {
                    let side = if i.is_some() { &self.spec } else { &self.imp };
                    unmatched.push(format!(
                        "`{name}` is not a callable rule of `{}`",
                        side.machine.name
                    ));
                    continue;
                }
            };
            let params = |r: &RuleDecl| -> Vec<TypeExpr> {
                r.input
                    .iter()
                    .chain(&r.extra_inputs)
                    .map(|(_, ty)| ty.clone())
                    .collect()
            };
            if params(i) != params(s) {
                unmatched.push(format!(
                    "`{name}` takes different inputs in `{}` and `{}`",
                    self.imp.machine.name, self.spec.machine.name
                ));
                continue;
            }
            if (i.ret_expr.is_some() || s.ret_expr.is_some())
                && !(returns_value(i) && returns_value(s))
            {
                unmatched.push(format!(
                    "the return value of `{name}` is hidden by an event or missing on one side"
                ));
            }
            let columns: Vec<Vec<Val>> = params(s)
                .iter()
                .map(|ty| types.samples(ty, SAMPLE_DEPTH, SAMPLES_PER_TYPE))
                .collect();
            let mut calls: Vec<Call> = Vec::new();
            for call in tested.iter().filter(|c| &c.0 == name).cloned().chain(
                rows(&columns, MAX_ARG_ROWS)
                    .into_iter()
                    .map(|args| (name.clone(), args)),
            ) {
                if !calls.contains(&call) {
                    calls.push(call);
                }
            }
            if calls.is_empty() {
                unmatched.push(format!("`{name}` has an input type without sampled values"));
            }
            labels.extend(calls.into_iter().map(Label::Call));
        }
        (labels, unmatched)
    }

    /// Related starting frontiers of two sets of runs.
    fn related_starts(&self, imp_runs: &[Config], spec_runs: &[Config]) -> Frontier<'a> {
        let spec_starts = self.spec.starts(spec_runs);
        let mut out = Frontier::default();
        let trace_sensitive = self.trace_sensitive();
        for imp in self.imp.starts(imp_runs) {
            let mut specs = Vec::new();
            let mut seen = BTreeSet::new();
            let mut truncated = false;
            for spec in &spec_starts {
                if self.related(&imp, spec)
                    && seen.insert(state_dedup_key(spec, trace_sensitive))
                {
                    if specs.len() < self.config.max_frontier {
                        specs.push(Rc::clone(spec));
                    } else {
                        truncated = true;
                    }
                }
            }
            if !specs.is_empty() {
                let lockstep = vec![initial_lockstep_entry(&imp, self.spec.machine, &specs)];
                out.push(FrontierEntry {
                    imp,
                    specs,
                    depth: 0,
                    frontier_truncated: truncated,
                    lockstep,
                });
            }
        }
        out
    }

    /// Related start pairs that no run from a test is known to reach. A specification
    /// configuration also takes the values of the implementation tapes of the same name and type.
    /// The initial typestates of the implementation take turns, so each gets a share of the cap.
    fn sampled_pairs(&self, types: &TypeGen<'_>) -> Vec<FrontierEntry<'a>> {
        let spec_rows = self.spec.sampled(types);
        let mut by_start: Vec<VecDeque<FrontierEntry<'a>>> = Vec::new();
        for imp_start in 0..self.imp.programs.len() {
            let mut out = VecDeque::new();
            for i in self.imp.sampled(types) {
                let shared: Vec<&str> = self
                    .spec
                    .machine
                    .tapes
                    .iter()
                    .filter(|t| {
                        let mut own = self.imp.machine.tapes.iter();
                        own.any(|u| u.name == t.name && u.ty == t.ty)
                    })
                    .map(|t| t.name.as_str())
                    .collect();
                let mut candidates: Vec<Tapes> = Vec::new();
                for row in &spec_rows {
                    let mut copied = row.clone();
                    for name in &shared {
                        copied.insert((*name).to_owned(), i[*name].clone());
                    }
                    for c in [copied, row.clone()] {
                        if !candidates.contains(&c) {
                            candidates.push(c);
                        }
                    }
                }
                let Some(imp) = self.imp.start(imp_start, &i) else {
                    continue;
                };
                let mut partners = (0..self.spec.programs.len())
                    .flat_map(|start| candidates.iter().map(move |c| (start, c)))
                    .filter_map(|(start, c)| self.spec.start(start, c))
                    .filter(|spec| self.related(&imp, spec));
                let nearest = partners.next();
                let farthest = partners.next_back();
                out.extend(nearest.into_iter().chain(farthest).map(|spec| {
                    let specs = vec![spec];
                    let lockstep = vec![initial_lockstep_entry(&imp, self.spec.machine, &specs)];
                    FrontierEntry {
                        imp: Rc::clone(&imp),
                        specs,
                        depth: 0,
                        frontier_truncated: false,
                        lockstep,
                    }
                }));
            }
            by_start.push(out);
        }
        take_turns(by_start, MAX_PAIRS)
    }
}

/// Implementation state paired with its surviving candidate specification frontier and depth.
struct FrontierEntry<'a> {
    imp: Node<'a>,
    specs: Vec<Node<'a>>,
    depth: usize,
    frontier_truncated: bool,
    lockstep: Vec<LockstepEntry>,
}

/// Related frontiers to check, balanced by the typestates of both sides.
#[derive(Default)]
struct Frontier<'a>(BTreeMap<[String; 2], Waiting<'a>>);

/// Frontiers of one combination of typestates, with the number taken so far.
#[derive(Default)]
struct Waiting<'a> {
    taken: usize,
    entries: VecDeque<FrontierEntry<'a>>,
}

impl<'a> Frontier<'a> {
    fn push(&mut self, entry: FrontierEntry<'a>) {
        let spec_ts = entry
            .specs
            .first()
            .map_or_else(String::new, |s| s.typestate());
        let key = [entry.imp.typestate(), spec_ts];
        self.0.entry(key).or_default().entries.push_back(entry);
    }

    /// The oldest entry of the typestates with the fewest entries taken.
    fn pop(&mut self) -> Option<FrontierEntry<'a>> {
        let next = self
            .0
            .values_mut()
            .filter(|w| !w.entries.is_empty())
            .min_by_key(|w| w.taken)?;
        next.taken += 1;
        next.entries.pop_front()
    }
}

/// Up to `cap` items, one from each queue in turn.
fn take_turns<T>(mut queues: Vec<VecDeque<T>>, cap: usize) -> Vec<T> {
    let mut out = Vec::new();
    while out.len() < cap && queues.iter().any(|q| !q.is_empty()) {
        for q in &mut queues {
            out.extend(q.pop_front());
        }
    }
    out.truncate(cap);
    out
}

/// `D0` of `refinement`: bounded multi-step spec frontier search matching implementation steps
/// against `0..=max_spec_steps` abstract steps and `0..=max_impl_stutter` automatic impl steps.
///
/// Refinements declaring a `crash` clause never pass as explained (existing crash-clause contract):
/// crash-free bugs still surface as [`FrontierVerdict::Diverged`], while passing crash-free checks
/// return [`FrontierVerdict::Inconclusive`].
#[must_use]
pub fn d0_frontier_search(
    core: &CoreProgram,
    refinement: &str,
    config: FrontierConfig,
) -> FrontierOutcome {
    let has_crash = core
        .refinements
        .iter()
        .find(|r| r.name == refinement)
        .is_some_and(|r| r.crash.is_some());
    let outcome = d0_frontier_search_crash_free(core, refinement, config);
    if !has_crash {
        return outcome;
    }
    match outcome.gate {
        Err(failure) => FrontierOutcome {
            verdict: outcome.verdict,
            gate: Err(failure),
        },
        Ok(StageOutcome::Passed { evidence }) => {
            let reason = format!(
                "refinement `{refinement}` declares a `crash` clause, which stutter D0 does not check (crash-free check passed: {evidence}); run `kayo fuzz --crash-dst`"
            );
            FrontierOutcome {
                verdict: FrontierVerdict::Inconclusive {
                    reason: reason.clone(),
                },
                gate: Err(GateFailure::inconclusive(GateId::D0, reason)),
            }
        }
        Ok(StageOutcome::Skipped { reason }) => {
            let detail = format!(
                "refinement `{refinement}` declares a `crash` clause, which stutter D0 does not check ({reason}); run `kayo fuzz --crash-dst`"
            );
            FrontierOutcome {
                verdict: FrontierVerdict::Inconclusive {
                    reason: detail.clone(),
                },
                gate: Err(GateFailure::inconclusive(GateId::D0, detail)),
            }
        }
    }
}

/// `D0` of `refinement` with default [`FrontierConfig::with_stutter`] bounds.
#[cfg(test)]
fn d0_stutter(core: &CoreProgram, refinement: &str, max: usize) -> GateResult {
    d0_frontier_search(core, refinement, FrontierConfig::with_stutter(max)).gate
}

fn d0_frontier_search_crash_free(
    core: &CoreProgram,
    refinement: &str,
    config: FrontierConfig,
) -> FrontierOutcome {
    let skipped = |reason: String| FrontierOutcome {
        verdict: FrontierVerdict::Inconclusive {
            reason: reason.clone(),
        },
        gate: Ok(StageOutcome::Skipped { reason }),
    };
    let fail = |detail: String| FrontierOutcome {
        verdict: FrontierVerdict::Inconclusive {
            reason: detail.clone(),
        },
        gate: Err(GateFailure::new(GateId::D0, BlameTarget::Toolchain, detail)),
    };
    let Some(r) = core.refinements.iter().find(|r| r.name == refinement) else {
        return fail(format!("refinement `{refinement}` is not declared"));
    };
    let map = match &r.map_expr {
        Some(Expr::Const(name, _)) => core.fns.iter().find(|f| &f.name == name),
        _ => None,
    };
    let Some(map) = map else {
        return skipped(format!(
            "`{refinement}` has no executable `map` fn, so no pair of configurations can be related by execution"
        ));
    };
    let machine =
        |ty: &TypeExpr| machine_of(ty).and_then(|n| core.machines.iter().find(|m| m.name == n));
    let (Some(imp), Some(spec)) = (machine(&r.impl_ty), machine(&r.spec_ty)) else {
        return skipped(format!(
            "`{refinement}` relates generic instances, which D0 does not run"
        ));
    };
    if config.max_frontier == 0 {
        let reason = format!(
            "refinement `{refinement}` hit frontier budget cap (max_frontier = 0) before deciding"
        );
        return FrontierOutcome {
            verdict: FrontierVerdict::Inconclusive {
                reason: reason.clone(),
            },
            gate: Err(GateFailure::inconclusive(GateId::D0, reason)),
        };
    }
    let imp_programs = match callable_programs(core, imp) {
        Ok(p) => p,
        Err(e) => return fail(format!("D0 probe program does not seal: {e}")),
    };
    let spec_programs = match callable_programs(core, spec) {
        Ok(p) => p,
        Err(e) => return fail(format!("D0 probe program does not seal: {e}")),
    };
    run_frontier_core(
        core,
        refinement,
        &r.observes,
        map,
        imp,
        spec,
        &imp_programs,
        &spec_programs,
        config,
    )
}

#[expect(clippy::too_many_arguments, reason = "internal frontier driver over prepared slices")]
fn run_frontier_core(
    core: &CoreProgram,
    refinement: &str,
    observes: &[String],
    map: &FnDecl,
    imp: &CoreMachine,
    spec: &CoreMachine,
    imp_programs: &[CoreProgram],
    spec_programs: &[CoreProgram],
    config: FrontierConfig,
) -> FrontierOutcome {
    let imp_prepared: Vec<_> = imp_programs.iter().map(PreparedProgram::new).collect();
    let spec_prepared: Vec<_> = spec_programs.iter().map(PreparedProgram::new).collect();
    let faults = FaultCell::default();
    let imp_side = Side {
        machine: imp,
        programs: &imp_prepared,
        faults: &faults,
    };
    let spec_side = Side {
        machine: spec,
        programs: &spec_prepared,
        faults: &faults,
    };
    let prepared = PreparedProgram::new(core);
    let events = imp_side
        .event_variants(core)
        .into_iter()
        .chain(spec_side.event_variants(core))
        .filter(|v| observes.iter().any(|o| o == v))
        .collect();
    let stutter = Stutter {
        refinement,
        core: &prepared,
        map,
        imp: imp_side,
        spec: spec_side,
        events,
        config,
    };
    let types = TypeGen::new(core);
    let fault_outcome = |reason: String| FrontierOutcome {
        verdict: FrontierVerdict::Inconclusive {
            reason: format!("a run has a soundness fault: {reason}"),
        },
        gate: Err(d0_fault(&reason)),
    };
    let imp_runs = match test_runs(&prepared, imp) {
        Ok(runs) => runs,
        Err(reason) => return fault_outcome(reason),
    };
    let spec_runs = match test_runs(&prepared, spec) {
        Ok(runs) => runs,
        Err(reason) => return fault_outcome(reason),
    };
    let tested: Vec<Call> = imp_runs
        .iter()
        .chain(&spec_runs)
        .flat_map(|c| c.script.iter().cloned())
        .collect();
    let (labels, unmatched) = stutter.labels(observes, &types, &tested);
    let unexercised_impl_rules: Vec<String> = imp
        .rules
        .iter()
        .filter(|r| is_input_rule(r) && !observes.iter().any(|o| o == &r.name))
        .map(|r| r.name.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut reached = stutter.related_starts(&imp_runs, &spec_runs);
    let mut run = StutterRun {
        unmatched,
        unexercised_impl_rules,
        ..StutterRun::default()
    };
    run_stutter_exploration(&stutter, &types, &labels, &mut reached, &mut run);
    if let Err(failure) = faults.reject() {
        return FrontierOutcome {
            verdict: FrontierVerdict::Inconclusive {
                reason: failure.detail.clone(),
            },
            gate: Err(failure),
        };
    }
    for name in observes {
        let quoted = format!("`{name}`");
        if !run.compared.contains(name) && !run.unmatched.iter().any(|u| u.contains(&quoted)) {
            run.unmatched
                .push(format!("no step of {quoted} was compared"));
        }
    }
    grade_stutter(&run, config)
}

fn run_stutter_exploration<'a>(
    stutter: &Stutter<'a>,
    types: &TypeGen<'_>,
    labels: &[Label],
    reached: &mut Frontier<'a>,
    run: &mut StutterRun,
) {
    let faults = stutter.imp.faults;
    let trace_sensitive = stutter.trace_sensitive();
    let mut seen = BTreeSet::new();
    while run.pairs[0] < stutter.config.max_pairs && !faults.is_set() {
        let Some(entry) = reached.pop() else {
            break;
        };
        if !seen.insert(frontier_state_key(&entry, trace_sensitive)) {
            continue;
        }
        run.pairs[0] += 1;
        for label in labels {
            if let Some(next) = stutter.check(run, &entry, label, Reachability::Reached)
                && !seen.contains(&frontier_state_key(&next, trace_sensitive))
            {
                if next.depth <= stutter.config.max_depth {
                    reached.push(next);
                } else {
                    run.prefix_truncated = true;
                }
            }
        }
    }
    while let Some(entry) = reached.pop() {
        if !seen.contains(&frontier_state_key(&entry, trace_sensitive)) {
            run.prefix_truncated = true;
            break;
        }
    }
    if trace_sensitive && (run.pairs[0] > 0 || run.pairs[1] > 0) {
        run.prefix_truncated = true;
    }
    if faults.is_set() {
        return;
    }
    let sampled = stutter.sampled_pairs(types);
    if run.pairs[0] == 0 && sampled.len() >= MAX_PAIRS {
        run.prefix_truncated = true;
    }
    for entry in sampled {
        if faults.is_set() {
            return;
        }
        run.pairs[1] += 1;
        for label in labels {
            stutter.check(run, &entry, label, Reachability::Unreached);
        }
    }
}

fn format_schedule(map: &BTreeMap<usize, usize>) -> String {
    map.iter()
        .map(|(taken, n)| format!("{taken}:{n}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn grade_stutter_failure(
    run: &StutterRun,
    config: FrontierConfig,
    f: GateFailure,
) -> FrontierOutcome {
    let Some((reachability, witness)) =
        f.witness.as_ref().and_then(|case| run.failures.get(case))
    else {
        return FrontierOutcome {
            verdict: FrontierVerdict::Inconclusive {
                reason: f.detail.clone(),
            },
            gate: Err(f),
        };
    };
    let (label, blame) = match reachability {
        Reachability::Reached => (REACHABLE, BlameTarget::ImplCode),
        Reachability::Unreached => (INDUCTIVE_CEX, BlameTarget::RefinementMap),
    };
    let gate = Err(GateFailure::new(
        GateId::D0,
        blame,
        format!(
            "{label}: an implementation step has no matching explanation of 0..={} abstract steps and 0..={} automatic implementation steps ({})",
            config.max_spec_steps,
            config.max_impl_stutter,
            reachability.describe()
        ),
    )
    .with_witness(witness.clone()));
    let verdict = run.first_divergence.as_ref().map_or_else(
        || FrontierVerdict::Inconclusive {
            reason: witness.clone(),
        },
        |div| FrontierVerdict::Diverged(Box::new(div.clone())),
    );
    FrontierOutcome { verdict, gate }
}

/// [`d0_diff_fuzz`] of the observations, paired with the 4-valued [`FrontierVerdict`].
fn grade_stutter(run: &StutterRun, config: FrontierConfig) -> FrontierOutcome {
    let [reached, sampled] = run.pairs;
    let probes = format!(
        "{reached} reached and {sampled} sampled related pair(s), {} agreeing refusal(s)",
        run.refused
    );
    match d0_diff_fuzz(&run.observations) {
        Ok(StageOutcome::Passed { evidence }) if run.budget_reason.is_some() => {
            let reason = run
                .budget_reason
                .as_deref()
                .unwrap_or("frontier budget exhausted");
            let mut detail = format!("frontier budget exhausted ({reason}); {evidence}; {probes}");
            if !run.unmatched.is_empty() {
                let _ = write!(detail, "; not compared: {}", run.unmatched.join("; "));
            }
            FrontierOutcome {
                verdict: FrontierVerdict::Inconclusive {
                    reason: detail.clone(),
                },
                gate: Err(GateFailure::inconclusive(GateId::D0, detail)),
            }
        }
        Ok(StageOutcome::Passed { evidence }) if !run.unmatched.is_empty() => {
            let detail = format!(
                "`observes` is not compared in full: {}; {evidence}; {probes}",
                run.unmatched.join("; ")
            );
            FrontierOutcome {
                verdict: FrontierVerdict::Inconclusive {
                    reason: detail.clone(),
                },
                gate: Err(GateFailure::inconclusive(GateId::D0, detail)),
            }
        }
        Ok(StageOutcome::Passed { evidence }) => {
            let (verdict, tag) = if run.prefix_truncated {
                (FrontierVerdict::PrefixExplained, "prefix-explained")
            } else {
                (FrontierVerdict::Explained, "explained")
            };
            let mut full_evidence = format!(
                "{evidence}; {probes}; steps per stutter count {{{}}} of at most {}; spec steps {{{}}} of at most {} [{tag}]",
                format_schedule(&run.schedules),
                config.max_impl_stutter,
                format_schedule(&run.spec_schedules),
                config.max_spec_steps
            );
            if !run.unexercised_impl_rules.is_empty() {
                let _ = write!(
                    full_evidence,
                    "; unexercised impl input rules: {}",
                    run.unexercised_impl_rules.join(", ")
                );
            }
            FrontierOutcome {
                verdict,
                gate: Ok(StageOutcome::Passed {
                    evidence: full_evidence,
                }),
            }
        }
        Ok(StageOutcome::Skipped { reason }) => FrontierOutcome {
            verdict: FrontierVerdict::Inconclusive {
                reason: reason.clone(),
            },
            gate: Ok(StageOutcome::Skipped { reason }),
        },
        Err(mut f) if f.kind == FailureKind::Inconclusive => {
            f.detail = format!("{}; {probes}", f.detail);
            if let Some(budget) = &run.budget_reason {
                f.detail = format!("{}; budget: {budget}", f.detail);
            }
            if !run.unmatched.is_empty() {
                f.detail = format!("{}; not compared: {}", f.detail, run.unmatched.join("; "));
            }
            FrontierOutcome {
                verdict: FrontierVerdict::Inconclusive {
                    reason: f.detail.clone(),
                },
                gate: Err(f),
            }
        }
        Err(f) => grade_stutter_failure(run, config, f),
    }
}

/// Initial tapes and calls of every closed run of `machine` in the tests of `prepared`.
///
/// # Errors
/// Returns the first soundness fault of evaluating them.
pub(crate) fn test_runs(
    prepared: &PreparedProgram<'_>,
    machine: &CoreMachine,
) -> Result<Vec<Config>, String> {
    fn is_closed(e: &Expr) -> bool {
        match e {
            Expr::Var(..) => return false,
            Expr::MachineInit { hook_binds, .. } if !hook_binds.is_empty() => return false,
            Expr::MachineRun {
                hook_binds,
                handle_arms,
                ..
            } if !hook_binds.is_empty() || !handle_arms.is_empty() => return false,
            _ => {}
        }
        let mut closed = true;
        for_each_child(e, &mut |c| closed &= is_closed(c));
        closed
    }
    fn traces(e: &Expr, ty: &CoreTy, out: &mut Vec<Expr>) {
        if e.ty() == ty && is_closed(e) {
            out.push(e.clone());
        } else {
            for_each_child(e, &mut |c| traces(c, ty, out));
        }
    }
    let trace_ty = CoreTy::Trace(MachineRef::plain(machine.name.clone()));
    let mut bodies = Vec::new();
    for t in prepared.program().tests.iter().filter(|t| t.hook_binds.is_empty()) {
        traces(&t.body, &trace_ty, &mut bodies);
    }
    let evaluate = |body: &Expr| match prepared.eval_test_body(body, NormativeLimits::DEFAULT) {
        EvalOutcome::Finished(v) => Ok(Some(v)),
        EvalOutcome::Refused(_) | EvalOutcome::Incomplete { .. } => Ok(None),
        EvalOutcome::SoundnessFault { reason } => Err(reason),
    };
    let mut out = Vec::new();
    for body in &bodies {
        let mut calls = Vec::new();
        let mut cur = body;
        while let Expr::MethodCall {
            base, method, args, ..
        } = cur
        {
            calls.push((method, args));
            cur = base;
        }
        let (Expr::MachineInit { fields, .. } | Expr::MachineRun { fields, .. }) = cur else {
            continue;
        };
        let init = Expr::MachineInit {
            generic_args: Vec::new(),
            machine: machine.name.clone(),
            fields: fields.clone(),
            hook_binds: Vec::new(),
            result_ty: trace_ty.clone(),
        };
        let Some(Val::List(steps)) = evaluate(&init)? else {
            continue;
        };
        let Some(Val::Step(step)) = steps.first() else {
            continue;
        };
        let tapes = &step.tapes;
        let mut script = Vec::new();
        for (method, args) in calls.into_iter().rev() {
            let known = machine.rules.iter().any(|r| &r.name == method);
            let args = args.iter().map(evaluate).collect::<Result<Option<Vec<_>>, _>>()?;
            let Some(args) = args.filter(|_| known) else {
                break;
            };
            script.push((method.clone(), args));
        }
        out.push(Config {
            start: 0,
            tapes: tapes.clone(),
            script,
        });
    }
    Ok(out)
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

/// Outcome of the `kayo_plausible` search over the frozen goals.
#[derive(Clone, Debug, Serialize)]
pub struct PlausibleView {
    /// `passed`, `inconclusive`, or `falsified`.
    pub status: &'static str,
    /// Summary of the search.
    pub detail: String,
    /// Verdict per frozen goal.
    pub rows: Vec<OracleRow>,
}

impl PlausibleView {
    fn render(&self, out: &mut String) {
        let _ = writeln!(out, "  kayo_plausible: {} {}", self.status, self.detail);
        for row in &self.rows {
            let result = match &row.verdict {
                OracleVerdict::NoCounterexample { trials } => {
                    format!("no counterexample in {trials} trial(s)")
                }
                OracleVerdict::Counterexample { witness } => format!("falsified {witness}"),
                OracleVerdict::Unsupported { reason } => format!("not tested, {reason}"),
            };
            let _ = writeln!(out, "    {}: {result}", row.obligation);
        }
    }
}

/// Rich lockstep post-mortem view produced for `--debug-divergence`.
#[derive(Clone, Debug, Serialize)]
pub struct DivergenceDebugView {
    /// Refinement name.
    pub refinement: String,
    /// Implementation machine name.
    pub impl_machine: String,
    /// Specification machine name.
    pub spec_machine: String,
    /// Step index where divergence occurred.
    pub step: usize,
    /// Mismatched field or refusal summary.
    pub mismatched_field: String,
    /// Recorded D0 lockstep post-mortem.
    pub post_mortem: DivergencePostMortem,
    /// Optional dual-slice analysis linking failing `map` conjuncts to backward Impl thin slices.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dual_slice: Option<DualSliceResult>,
    /// `why_not_rule` hints for disabled spec rules at the last-good spec frontier state.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub dead_spec_why_not: Vec<WhyNotRuleResult>,
}

/// `kayo refine` report.
#[derive(Clone, Debug, Serialize)]
pub struct RefineReport {
    /// Schema identifier.
    pub schema: &'static str,
    /// `package`, `gate`, or `package+gate`.
    pub mode: &'static str,
    /// `accepted` (a comparator gate or `--verify-lean` accepted, nothing rejected),
    /// `rejected`, [`RECEIPT_STATUS`], `inconclusive` (a requested check has no verdict), or
    /// `elaborated` (nothing judged by Lean).
    pub verdict: &'static str,
    /// Package section.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub package: Option<PackageView>,
    /// Lean emission.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean: Option<LeanView>,
    /// `kayo_plausible` search, when `--plausible-tactic` ran.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub plausible: Option<PlausibleView>,
    /// Comparator run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub comparator: Option<Box<ComparatorRun>>,
    /// Premise upgrade status.
    pub premises: Vec<PremiseView>,
    /// `D0` stutter check and live `Q0`–`Q7` adequacy of every root refinement.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub adequacy: Vec<AdequacyView>,
    /// Z3 law `Q1` of the certified slice.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub law_q1: Option<LawQ1View>,
    /// Revocation reason when the judged certificate or verdict is revoked in the transparency
    /// log.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub revoked: Option<String>,
    /// ADR-015 ITF+Replay traces emitted for `D0` refinement divergences.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub divergence_itf: Vec<serde_json::Value>,
    /// Rich lockstep post-mortem analyses for `D0` divergences (populated with `--debug-divergence`).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub divergence_debug: Vec<DivergenceDebugView>,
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
        .filter(|r| {
            roots
                .iter()
                .any(|k| k.0 == DeclNamespace::Refinement && k.1 == r.name)
        })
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

/// First line of the checks in [`plausible_module`]; row `i` is on line `CHECKS_LINE + i`.
const CHECKS_LINE: usize = 7;

/// Lean module that runs `kayo_plausible` on each `(goal, statement)`.
///
/// It is not a `module`, so its imports expose the bodies that the search evaluates.
fn plausible_module(name: &str, goals: &[(String, String)], trials: u32) -> String {
    let mut out = format!(
        "import KayoPlausible\nimport {name}.Spec\nimport {name}.Impl\nimport {name}.Gen\nset_option autoImplicit false\nopen KayoSpec\n"
    );
    for (_, law) in goals {
        let _ = writeln!(
            out,
            "example : {law} := by unfold {law}; kayo_plausible {trials}; sorry"
        );
    }
    out
}

/// Verdict of each goal from the Lake log of the module [`plausible_module`] at `file`.
///
/// Lean reports `sorry` for a goal that `kayo_plausible` accepts. A goal without any message was
/// never tested, which is an error.
fn plausible_rows(
    log: &str,
    file: &str,
    goals: &[(String, String)],
    trials: u32,
) -> Result<Vec<OracleRow>, String> {
    let mut messages: Vec<(usize, bool, String)> = Vec::new();
    let mut open = false;
    for line in log.lines() {
        let located = ["error: ", "warning: "].into_iter().find_map(|level| {
            let rest = line
                .strip_prefix(level)?
                .strip_prefix(file)?
                .strip_prefix(':')?;
            let mut parts = rest.splitn(3, ':');
            let row = parts.next()?.parse::<usize>().ok()?;
            Some((row, level == "error: ", parts.nth(1)?.trim().to_owned()))
        });
        if let Some(message) = located {
            messages.push(message);
            open = true;
        } else if open && (line.starts_with(' ') || line.starts_with("false instance:")) {
            if let Some((_, _, text)) = messages.last_mut() {
                text.push(' ');
                text.push_str(line.trim());
            }
        } else {
            open = false;
        }
    }
    let mut rows = Vec::new();
    for (i, (goal, _)) in goals.iter().enumerate() {
        let mut own = messages.iter().filter(|(row, ..)| *row == CHECKS_LINE + i);
        let error = own
            .clone()
            .find(|(_, error, _)| *error)
            .map(|(_, _, text)| text);
        let verdict = match error {
            Some(text) if text.starts_with("kayo_plausible falsified") => {
                OracleVerdict::Counterexample {
                    witness: text.clone(),
                }
            }
            Some(text) if text.starts_with("kayo_plausible gave up") => {
                OracleVerdict::NoCounterexample { trials: 0 }
            }
            Some(text)
                if ["cannot test", "needs a goal", "could not evaluate"]
                    .iter()
                    .any(|why| text.starts_with(&format!("kayo_plausible {why}"))) =>
            {
                OracleVerdict::Unsupported {
                    reason: text.clone(),
                }
            }
            Some(text) => return Err(format!("`{goal}`: {text}")),
            None if own.any(|(_, _, text)| text.contains("sorry")) => {
                OracleVerdict::NoCounterexample {
                    trials: trials.into(),
                }
            }
            None => return Err(format!("`{goal}` was not tested: {log}")),
        };
        rows.push(OracleRow {
            obligation: goal.clone(),
            blame: BlameTarget::SpecContract,
            source: OracleSource::KayoPlausible,
            verdict,
        });
    }
    Ok(rows)
}

/// Runs `kayo_plausible` on the frozen goals of the package in a temporary `kayo2lean v2` emission.
fn plausible_search(
    args: &SubjectArgs,
    trials: u32,
) -> Result<(PackageView, PlausibleView), CliError> {
    if is_gate(&args.path) {
        return Err(CliError::InvalidArgument(
            "--plausible-tactic needs a .kayo package subject".to_owned(),
        ));
    }
    let pkg = load_package(&args.path)?;
    let roots = pkg.roots_for(args.refinement.as_deref(), args.law.as_deref())?;
    let pins: Vec<PinView> = pkg.import_pins(&roots).iter().map(PinView::from).collect();
    let name = lean_package_name(&pkg.name);
    let v2 = lean_v2_package(&pkg, &roots, &name)?;
    let mut goals = Vec::new();
    let mut rows = Vec::new();
    for (i, (goal, statement)) in v2.challenge_theorems()?.into_iter().enumerate() {
        let law = statement
            .strip_prefix(": ")
            .filter(|_| i >= v2.refinements.len());
        if let Some(law) = law {
            goals.push((goal, law.to_owned()));
        } else {
            rows.push(OracleRow {
                obligation: goal,
                blame: BlameTarget::RefinementMap,
                source: OracleSource::KayoPlausible,
                verdict: OracleVerdict::Unsupported {
                    reason: "a refinement goal has no decidable instance; D0 tests it".to_owned(),
                },
            });
        }
    }
    if !goals.is_empty() {
        let dir = tempfile::tempdir()?;
        let opts = v2_options()?;
        if opts.plausible_dir.is_none() {
            return Err(CliError::InvalidArgument(
                "--plausible-tactic cannot locate lean/kayo-plausible".to_owned(),
            ));
        }
        write_v2_package(&v2, &opts, dir.path())?;
        let file = format!("{name}/Sidecar/Plausible.lean");
        std::fs::create_dir_all(dir.path().join(&name).join("Sidecar"))?;
        std::fs::write(
            dir.path().join(&file),
            plausible_module(&name, &goals, trials),
        )?;
        let log = match build_v2_modules(dir.path(), &[format!("{name}.Sidecar.Plausible")]) {
            Ok(log) => log,
            Err(e) => e.to_string(),
        };
        rows.extend(plausible_rows(&log, &file, &goals, trials).map_err(|e| {
            CliError::PolicyViolation(format!(
                "--plausible-tactic: {}",
                scrub_paths(&e, dir.path())
            ))
        })?);
    }
    let (status, detail) = match d1_plausible_oracle(&rows) {
        Ok(StageOutcome::Passed { evidence }) => ("passed", evidence),
        Ok(StageOutcome::Skipped { reason }) => ("inconclusive", reason),
        Err(f) if f.kind == FailureKind::Inconclusive => ("inconclusive", f.detail),
        Err(f) => ("falsified", f.detail),
    };
    Ok((
        package_view(&pkg, &roots, &pins)?,
        PlausibleView {
            status,
            detail,
            rows,
        },
    ))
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
    v2.add_sidecars(keys)?;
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

/// Verdict of [`RefineReport`]. A rejection wins over a requested check without a verdict.
fn verdict_of(
    subject: &Subject,
    lean: Option<&LeanVerifyView>,
    plausible: Option<&PlausibleView>,
    revoked: Option<&str>,
) -> &'static str {
    let gate = subject.comparator.as_deref();
    let adequacy = &subject.adequacy;
    let law_q1 = subject.law_q1.as_ref();
    if revoked.is_some() {
        "rejected"
    } else if gate.is_some_and(|r| r.status == RECEIPT_STATUS) {
        RECEIPT_STATUS
    } else if gate.is_some_and(|r| !r.accepted)
        || lean.is_some_and(|v| !v.accepted)
        || adequacy.iter().any(|a| a.contract_violation)
        || law_q1.is_some_and(|q| !q.complete && q.has_definitive_failure())
    {
        "rejected"
    } else if plausible.is_some_and(|p| p.status != "passed")
        || adequacy.iter().any(|a| a.undecided().next().is_some())
        || law_q1.is_some_and(|q| !q.complete)
    {
        "inconclusive"
    } else if gate.is_some() || lean.is_some() {
        "accepted"
    } else {
        "elaborated"
    }
}

/// Builds the refine report.
///
/// # Errors
/// Returns [`CliError`] on elaboration, emission, or gate errors.
pub fn build(args: &RefineArgs) -> Result<RefineReport, CliError> {
    build_with(args, |receipt| {
        crate::cache_adapter::record_user_campaign_receipt(&args.subject.path, receipt);
    })
}

fn build_with(
    args: &RefineArgs,
    record: impl FnOnce(&kayo_dsl::lang::campaign::CampaignReceipt),
) -> Result<RefineReport, CliError> {
    let report = evaluate_report(args)?;
    if let Some(package) = &report.package {
        record(&refine_receipt(args, &package.world1_digest, &report));
    }
    Ok(report)
}

fn export_and_write_divergences(
    subject: &Subject,
    write_path: Option<&Path>,
) -> Result<Vec<serde_json::Value>, CliError> {
    let mut ktrc_blobs: Vec<Vec<u8>> = Vec::new();
    let mut divergence_itf: Vec<serde_json::Value> = Vec::new();
    if let Some(pkg) = &subject.package {
        for div in &subject.divergences {
            let write_input = build_refinement_divergence_ktrc(&pkg.core, div)?;
            let bytes = write_kayotrc_bytes(&write_input).map_err(|e| {
                CliError::InvalidArgument(format!("divergence ktrc encode failed: {e}"))
            })?;
            let mut reader = KayotrcReader::from_bytes(bytes.clone()).map_err(|e| {
                CliError::InvalidArgument(format!("divergence ktrc decode failed: {e}"))
            })?;
            let itf = export_ktrc_to_itf_json(&mut reader).map_err(|e| {
                CliError::InvalidArgument(format!("divergence ITF export failed: {e}"))
            })?;
            ktrc_blobs.push(bytes);
            divergence_itf.push(itf);
        }
    }
    if let (Some(path), Some(first_ktrc), Some(first_itf)) =
        (write_path, ktrc_blobs.first(), divergence_itf.first())
    {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent)?;
        }
        if path.to_string_lossy().ends_with(".itf.json") {
            let mut text = serde_json::to_string_pretty(first_itf)?;
            text.push('\n');
            std::fs::write(path, text)?;
        } else {
            std::fs::write(path, first_ktrc)?;
        }
    }
    Ok(divergence_itf)
}

fn build_divergence_debug_views(
    subject: &Subject,
    divergence_itf: &[serde_json::Value],
) -> Vec<DivergenceDebugView> {
    let Some(pkg) = &subject.package else {
        return Vec::new();
    };
    let mut views = Vec::new();
    for (idx, div) in subject.divergences.iter().enumerate() {
        let Some(pm) = div.post_mortem.clone() else {
            continue;
        };
        let dual_slice = divergence_itf.get(idx).and_then(|itf| {
            let mut engine = TraceEngine::from_itf_json(itf.clone()).ok()?;
            let total = usize::try_from(engine.total_steps()).unwrap_or(0);
            if total == 0 {
                return None;
            }
            let target_step = div.step.min(total - 1);
            let spec_cands: Vec<SpecStateSnapshot> = pm
                .dead_spec_candidates
                .iter()
                .filter(|c| matches!(c.reason, DeadCandidateReason::MapConjunctsFailed { .. }))
                .map(|c| c.spec_state.clone())
                .collect();
            slicing::dual_slice(
                &mut engine,
                &pkg.core,
                &div.refinement,
                target_step,
                &pm.lockstep,
                &spec_cands,
                &ThinSliceOptions::default(),
            )
            .ok()
        });
        let mut dead_spec_why_not: Vec<WhyNotRuleResult> = pm
            .dead_spec_candidates
            .iter()
            .filter_map(|c| match &c.reason {
                DeadCandidateReason::SpecStuckOrRefused {
                    why_not: Some(w), ..
                } => Some((**w).clone()),
                _ => None,
            })
            .collect();
        // If no stuck call why_not was already captured, inspect disabled autonomous rules on the
        // first last-good spec frontier state for actionable hints.
        if dead_spec_why_not.is_empty()
            && let Some(last_spec) = pm.last_good_spec_states.first()
            && let Some(spec_machine) = pkg.core.machines.iter().find(|m| m.name == pm.spec_machine)
            && let Some((tapes, state)) = decode_spec_snapshot_vals(&pkg.core, spec_machine, last_spec)
        {
            for rule in spec_machine.rules.iter().filter(|r| !is_input_rule(r)) {
                if let Ok(res) = slicing::why_not_rule_on_state(
                    &pkg.core,
                    &spec_machine.name,
                    &tapes,
                    &state,
                    &rule.name,
                    None,
                ) && !matches!(res.verdict, WhyNotRuleVerdict::RuleEnabled)
                {
                    dead_spec_why_not.push(res);
                }
            }
        }
        views.push(DivergenceDebugView {
            refinement: div.refinement.clone(),
            impl_machine: div.impl_machine.clone(),
            spec_machine: pm.spec_machine.clone(),
            step: div.step,
            mismatched_field: div.mismatched_field.clone(),
            post_mortem: pm,
            dual_slice,
            dead_spec_why_not,
        });
    }
    views
}

fn decode_spec_snapshot_vals(
    core: &CoreProgram,
    machine: &CoreMachine,
    snap: &SpecStateSnapshot,
) -> Option<(BTreeMap<String, Val>, Val)> {
    let mut tapes = BTreeMap::new();
    for tape in &machine.tapes {
        let raw = snap.tapes.get(&tape.name)?;
        let val = kayo_lang_verify::lang::itf_replay::decode_itf_value(core, &tape.ty, raw).ok()?;
        tapes.insert(tape.name.clone(), val);
    }
    let state = if machine.states.is_empty() {
        Val::Unit
    } else {
        let fallback = serde_json::json!({ "tag": snap.state, "value": { "#tup": [] } });
        let raw_st = snap.state_value.as_ref().unwrap_or(&fallback);
        kayo_lang_verify::lang::itf_replay::decode_itf_variant(
            core,
            &machine.name,
            &machine.states,
            (&[], &[]),
            raw_st,
        )
        .ok()?
    };
    Some((tapes, state))
}

fn render_divergence_debug(view: &DivergenceDebugView, out: &mut String) {
    let _ = writeln!(
        out,
        "  divergence post-mortem {} ({} => {}) at step {} [{}]:",
        view.refinement, view.impl_machine, view.spec_machine, view.step, view.mismatched_field
    );
    let _ = writeln!(
        out,
        "    last good spec frontier ({} state(s)):",
        view.post_mortem.last_good_spec_states.len()
    );
    for (idx, st) in view.post_mortem.last_good_spec_states.iter().enumerate() {
        let tag = if st.state.is_empty() {
            "stateless"
        } else {
            st.state.as_str()
        };
        let _ = writeln!(
            out,
            "      spec[{idx}] state={tag} tapes={} script={:?}",
            serde_json::to_string(&st.tapes).unwrap_or_default(),
            st.script
        );
    }
    if !view.post_mortem.lockstep.is_empty() {
        let _ = writeln!(
            out,
            "    lockstep alignment ({} step(s)):",
            view.post_mortem.lockstep.len()
        );
        for entry in &view.post_mortem.lockstep {
            let status = if entry.matched { "MATCH" } else { "DIVERGE" };
            let note = entry.note.as_deref().unwrap_or("");
            let _ = writeln!(
                out,
                "      step {:<3} [{status}] impl_rule={} spec_frontier={} {note}",
                entry.impl_step, entry.impl_rule, entry.spec_frontier_size
            );
        }
    }
    if !view.post_mortem.dead_spec_candidates.is_empty() {
        render_dead_spec_candidates(
            &view.post_mortem.map_fn,
            &view.post_mortem.dead_spec_candidates,
            out,
        );
    }
    if let Some(dual) = &view.dual_slice
        && !dual.impl_blame_slices.is_empty()
    {
        let _ = writeln!(out, "    thin-slice blame on diverging impl dims:");
        for blame in &dual.impl_blame_slices {
            let _ = writeln!(
                out,
                "      dim `{}` (from failing conjunct #{}: {}):",
                blame.dim, blame.conjunct_index, blame.conjunct_expr
            );
            for node in &blame.slice.nodes {
                let before = node
                    .before_value
                    .as_ref()
                    .map_or_else(|| "<init>".to_owned(), ToString::to_string);
                let after = node
                    .after_value
                    .as_ref()
                    .map_or_else(|| "null".to_owned(), ToString::to_string);
                let _ = writeln!(
                    out,
                    "        step {} [{}] {}: {} -> {} (prod_deps={:?})",
                    node.step, node.rule, node.dim, before, after, node.prod_deps
                );
            }
        }
    }
    if !view.dead_spec_why_not.is_empty() {
        let _ = writeln!(out, "    why-not-rule hints for dead spec transitions:");
        for wn in &view.dead_spec_why_not {
            render_why_not_hint(wn, out);
        }
    }
}

fn render_dead_spec_candidates(
    map_fn: &str,
    candidates: &[DeadSpecCandidate],
    out: &mut String,
) {
    let _ = writeln!(out, "    dead spec candidates ({}):", candidates.len());
    for (idx, cand) in candidates.iter().enumerate() {
        let tapes_str = serde_json::to_string(&cand.spec_state.tapes).unwrap_or_default();
        match &cand.reason {
            DeadCandidateReason::MapConjunctsFailed { conjuncts } => {
                let _ = writeln!(
                    out,
                    "      cand[{idx}] (+{} spec step(s), tapes={tapes_str}): map `{map_fn}` failed:",
                    cand.spec_steps
                );
                for c in conjuncts {
                    let mark = if c.passed { "PASS" } else { "FAIL" };
                    let _ = writeln!(out, "        [{mark}] #{}: {}", c.conjunct_index, c.expr);
                }
            }
            DeadCandidateReason::ObservedMismatch {
                impl_observed,
                spec_observed,
            } => {
                let _ = writeln!(
                    out,
                    "      cand[{idx}] (+{} spec step(s), tapes={tapes_str}): observed mismatch impl={} spec={}",
                    cand.spec_steps,
                    serde_json::to_string(impl_observed).unwrap_or_default(),
                    serde_json::to_string(spec_observed).unwrap_or_default(),
                );
            }
            DeadCandidateReason::SpecStuckOrRefused {
                attempted_rule,
                refusal,
                why_not,
            } => {
                let _ = writeln!(
                    out,
                    "      cand[{idx}] (tapes={tapes_str}): spec stuck/refused on `{attempted_rule}` ({})",
                    refusal.as_deref().unwrap_or("stuck")
                );
                if let Some(wn) = why_not {
                    render_why_not_hint(wn, out);
                }
            }
            DeadCandidateReason::ImplRefused {
                attempted_rule,
                impl_refusal,
            } => {
                let _ = writeln!(
                    out,
                    "      cand[{idx}] (+{} spec step(s), tapes={tapes_str}): impl refused `{attempted_rule}` ({impl_refusal})",
                    cand.spec_steps
                );
            }
        }
    }
}

fn render_why_not_hint(wn: &WhyNotRuleResult, out: &mut String) {
    match &wn.verdict {
        WhyNotRuleVerdict::StateMismatch {
            expected_state,
            actual_state,
        } => {
            let _ = writeln!(
                out,
                "        why_not {}::{}: state mismatch (expected {expected_state}, actual {actual_state})",
                wn.machine, wn.rule_name
            );
        }
        WhyNotRuleVerdict::TapePatternMismatch {
            tape,
            expected_pattern,
            actual_value,
        } => {
            let _ = writeln!(
                out,
                "        why_not {}::{}: tape `{tape}` pattern mismatch (expected {expected_pattern}, actual {actual_value})",
                wn.machine, wn.rule_name
            );
        }
        WhyNotRuleVerdict::GuardFalse {
            conjunct_index,
            expr,
            actual_bindings,
            ..
        } => {
            let _ = writeln!(
                out,
                "        why_not {}::{}: guard conjunct #{conjunct_index} false (`{expr}`) with bindings {}",
                wn.machine,
                wn.rule_name,
                serde_json::to_string(actual_bindings).unwrap_or_default()
            );
        }
        other => {
            let _ = writeln!(
                out,
                "        why_not {}::{}: {other:?}",
                wn.machine, wn.rule_name
            );
        }
    }
}

#[expect(clippy::too_many_lines, reason = "top-level refine report assembly across plausible, D0, and Lean stages")]
fn evaluate_report(args: &RefineArgs) -> Result<RefineReport, CliError> {
    let as_of = resolve_as_of_date(args.as_of.as_deref()).map_err(CliError::InvalidArgument)?;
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
    let plausible = match args.plausible_tactic {
        Some(trials) => Some(plausible_search(&args.subject, trials.get())?),
        None => None,
    };
    if let Some((package, view)) = &plausible
        && view.status == "falsified"
    {
        return Ok(RefineReport {
            schema: "kayo-v2-refine",
            mode: "package",
            verdict: "rejected",
            package: Some(package.clone()),
            lean: None,
            plausible: Some(view.clone()),
            comparator: None,
            premises: Vec::new(),
            adequacy: Vec::new(),
            law_q1: None,
            revoked: None,
            divergence_itf: Vec::new(),
            divergence_debug: Vec::new(),
        });
    }
    let subject = evaluate_with_spec_steps(
        &args.subject,
        EvaluateOptions {
            default_paranoid: false,
            harness_q7: false,
            as_of: Some(&as_of),
        },
        args.max_spec_steps,
    )?;
    let pins = subject.pin_views();
    let package = match &subject.package {
        Some(pkg) => Some(package_view(pkg, &subject.roots, &pins)?),
        None => None,
    };
    let divergence_itf = export_and_write_divergences(&subject, args.trace_out.as_deref())?;
    let divergence_debug = if args.debug_divergence {
        build_divergence_debug_views(&subject, &divergence_itf)
    } else {
        Vec::new()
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
    let mut revoked = None;
    if let Some(log) = crate::tlog_cmd::open_log_for_check(args.log.as_deref(), &args.subject.path)?
    {
        let ledger = build_ledger(&LedgerInputs {
            package: subject.package.as_deref(),
            roots: &subject.roots,
            comparator: subject.comparator.as_deref(),
            discharges: &subject.discharges,
            tie: subject.tie.as_ref(),
            anchors: &[],
        })?;
        if let Some(cert) = crate::signoff_cmd::edge_cert(&subject, &ledger)
            && log.is_cert_revoked(&cert)
        {
            revoked = Some(format!(
                "certificate blake3:{} (verdict blake3:{}) is permanently revoked in {}",
                cert.digest(),
                cert.verdict_digest(),
                log.path().display()
            ));
        } else if subject.comparator.is_none()
            && let Ok(active) = log.active_revocations()
            && let Some(first) = active.first()
        {
            revoked = Some(format!(
                "transparency log {} has active revocation for {:?} ({})",
                log.path().display(),
                first.scope,
                first.reason
            ));
        }
    }
    let lean_verify = lean.as_ref().and_then(|l| l.verify.as_ref());
    let verdict = verdict_of(
        &subject,
        lean_verify,
        plausible.as_ref().map(|(_, view)| view),
        revoked.as_deref(),
    );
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
        plausible: plausible.map(|(_, view)| view),
        comparator: subject.comparator,
        premises,
        adequacy: subject.adequacy,
        law_q1: subject.law_q1,
        revoked,
        divergence_itf,
        divergence_debug,
    })
}

fn refine_receipt(
    args: &RefineArgs,
    digest: &str,
    report: &RefineReport,
) -> kayo_dsl::lang::campaign::CampaignReceipt {
    let plausible: VecDeque<String> = report
        .plausible
        .iter()
        .flat_map(|p| &p.rows)
        .filter_map(|row| match &row.verdict {
            OracleVerdict::Counterexample { witness } => {
                Some(format!("kayo_plausible {}: {witness}", row.obligation))
            }
            _ => None,
        })
        .collect();
    let comparator: VecDeque<String> = report
        .comparator
        .iter()
        .filter(|run| !run.accepted)
        .flat_map(|run| {
            run.problems
                .iter()
                .map(move |problem| format!("comparator {}: {problem}", run.config))
        })
        .collect();
    let lean: VecDeque<String> = report
        .lean
        .iter()
        .filter_map(|l| l.verify.as_ref())
        .filter(|v| !v.accepted)
        .map(|v| format!("lean verify: {}", v.error.as_ref().unwrap_or(&v.judgement)))
        .collect();
    let adequacy: VecDeque<String> = report
        .adequacy
        .iter()
        .flat_map(|a| {
            a.gates
                .iter()
                .filter(|g| g.status == "failed")
                .map(move |g| format!("{} {}: {}", a.refinement, g.gate, g.detail))
        })
        .collect();
    let law_q1_failures: VecDeque<String> = report
        .law_q1
        .iter()
        .filter(|q| !q.complete)
        .flat_map(|q| q.failures.iter().map(|f| format!("law Q1: {f}")))
        .collect();
    let revocation: VecDeque<String> = report
        .revoked
        .iter()
        .map(|r| format!("revoked: {r}"))
        .collect();
    let undecided: VecDeque<String> = report
        .plausible
        .iter()
        .filter(|p| p.status == "inconclusive")
        .map(|p| format!("kayo_plausible: {}", p.detail))
        .collect();
    let failed_gates = adequacy.len();
    let findings = plausible.len()
        + comparator.len()
        + lean.len()
        + failed_gates
        + law_q1_failures.len()
        + revocation.len();
    let status = match report.verdict {
        "accepted" => kayo_dsl::lang::campaign::CampaignStatus::Clean,
        "elaborated" if findings == 0 => kayo_dsl::lang::campaign::CampaignStatus::Clean,
        "elaborated" | "rejected" => kayo_dsl::lang::campaign::CampaignStatus::Findings {
            count: findings.max(1),
        },
        _ => kayo_dsl::lang::campaign::CampaignStatus::Inconclusive,
    };
    let findings_preview = take_turns(
        vec![
            revocation,
            plausible,
            comparator,
            lean,
            adequacy,
            law_q1_failures,
            undecided,
        ],
        5,
    );
    kayo_dsl::lang::campaign::CampaignReceipt {
        schema: kayo_dsl::lang::campaign::CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
        kind: kayo_dsl::lang::campaign::CampaignKind::Refine,
        spec_world1_digest: digest.to_owned(),
        subject_or_adapter: Some(report.mode.to_owned()),
        status,
        trials: args.plausible_tactic.map(|n| n.get() as usize),
        steps: Some(args.subject.max_stutter),
        seed: None,
        max_exponent_tenths: None,
        crash_depth: None,
        summary: format!(
            "{} refinement(s), {} failed gate(s) [{}]",
            report.adequacy.len(),
            failed_gates,
            report.verdict
        ),
        findings_preview,
        recorded_at_unix: kayo_dsl::lang::campaign::now_unix_secs(),
    }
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
    if let Some(p) = &report.plausible {
        p.render(&mut out);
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
            let _ = writeln!(out, "  adequacy {} {}", a.refinement, g.line());
            if let Some(w) = &g.witness {
                let _ = writeln!(out, "    witness: {w}");
            }
        }
    }
    if let Some(q1) = &report.law_q1 {
        let _ = writeln!(
            out,
            "  law Q1: {} ({} laws){}",
            if q1.complete { "passed" } else { "failed" },
            q1.laws,
            if q1.failures.is_empty() {
                String::new()
            } else {
                format!(": {}", q1.failures.join("; "))
            }
        );
    }
    if let Some(rev) = &report.revoked {
        let _ = writeln!(out, "  revoked: {rev}");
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
    for dbg in &report.divergence_debug {
        render_divergence_debug(dbg, &mut out);
    }
    Ok((ok, out))
}

#[cfg(test)]
mod tests {
    use kayo_dsl::lang::campaign::{CampaignReceipt, CampaignStatus, normalize_world1_digest};

    use super::*;

    /// `Fast::bump` leaves `todo` extra increments to the automatic rule `drain`.
    fn counter_source(bump: &str, drain: &str, map: &str, tests: &str) -> String {
        format!(
            "pub abi CounterAbi {{ rule bump(); rule total() -> U64; }}
pub machine Base : CounterAbi {{
    tapes {{ n: U64 }}
    rule bump() {{ n: v => U64::wrapping_add(v, 2) }}
    rule total() -> U64 {{ n: v }} where {{ v }}
}}
pub machine Fast : CounterAbi {{
    tapes {{ n: U64, todo: U64 }}
    rule bump() {{ n: v => v, todo: 0 => {bump} }}
    rule drain {{ n: v => U64::wrapping_add(v, 1), todo: t => t - {drain} }} where {{ requires t > 0; }}
    rule total() -> U64 {{ n: v, todo: 0 }} where {{ v }}
}}
fn agree(i: Trace<Fast>, s: Trace<Base>) -> Bool {{ {map} }}
refinement FastRefinesBase : Fast => Base {{ map = agree; observes = {{ bump, total }}; }}
{tests}
"
        )
    }

    fn counter(bump: &str, drain: &str, map: &str, tests: &str) -> CoreProgram {
        kayo_dsl::lang::elaborate_spec(&counter_source(bump, drain, map, tests))
            .unwrap_or_else(|e| panic!("{e:?}"))
    }

    const EXACT: &str = "i.last.tapes.n == s.last.tapes.n && i.last.tapes.todo == 0";
    const TESTS: &str = "test s { Base::init({ n: 4 }).bump() }
test i { Fast::init({ n: 4, todo: 0 }).bump() }";

    fn d0(core: &CoreProgram, max: usize) -> GateResult {
        d0_stutter(core, "FastRefinesBase", max)
    }

    /// A machine, and a function that reads a constant that [`with_fault`] can corrupt.
    const FAULTY: &str = "machine Conn { tapes { n: U8 } states { Closed, Open }
    rule open(): Closed -> Open { n: x => x } }
const LIMIT: U8 = 7;
fn touch(x: U64) -> U64 { let limit = LIMIT; x }
";

    /// `core` with a constant outside its state set, so that `touch` has a soundness fault.
    fn with_fault(core: &kayo_dsl::lang::core_ir::CoreProgram) -> kayo_dsl::lang::core_ir::CoreProgram {
        use kayo_dsl::lang::core_ir::{CoreTy, CtorOwner, Expr, IntWidth, TypeExpr};
        core.try_reseal(|d| {
            let c = d.consts.iter_mut().find(|c| c.name == "LIMIT").expect("`LIMIT`");
            let state = Expr::CtorStruct {
                enum_name: "Conn__State".to_owned(),
                owner: CtorOwner::Enum,
                variant: "Closed".to_owned(),
                fields: Vec::new(),
                result_ty: CoreTy::Unit,
            };
            c.value = Expr::StructLit {
                name: "Conn__Inst".to_owned(),
                base: None,
                fields: vec![
                    ("n".to_owned(), Expr::Int(1, CoreTy::Int(IntWidth::U8))),
                    ("__state".to_owned(), state),
                ],
                result_ty: CoreTy::Unit,
            };
            let conn = TypeExpr::Named("Conn".to_owned(), Vec::new());
            c.ty = TypeExpr::MachineStates(Box::new(conn), std::iter::once("Open".to_owned()).collect());
        })
        .expect("a state set is not checked again when a program is sealed")
    }

    #[test]
    fn a_fault_is_a_defect_of_the_toolchain_and_never_undecided() {
        for tests in [TESTS, ""] {
            let core = counter("touch(2)", "1", EXACT, &format!("{tests}\n{FAULTY}"));
            assert!(d0(&core, 8).is_ok());
            let f = d0(&with_fault(&core), 8).expect_err("a fault");
            assert_eq!(f.blame, BlameTarget::Toolchain, "{f}");
            assert_ne!(f.kind, FailureKind::Inconclusive, "{f}");
            assert!(f.detail.contains("soundness fault"), "{f}");
        }
    }

    #[test]
    fn d0_matches_one_abstract_step_with_stutter_steps() {
        let core = counter("2", "1", EXACT, TESTS);
        let Ok(StageOutcome::Passed { evidence }) = d0(&core, 8) else {
            panic!("{:?}", d0(&core, 8));
        };
        assert!(
            evidence.contains(", 2:"),
            "bump needs two steps: {evidence}"
        );
        let f = d0(&core, 1).expect_err("one stutter step does not finish the bump");
        assert!(f.detail.starts_with("reachable: "), "{f}");
    }

    #[test]
    fn d0_labels_a_broken_step_reachable_or_inductive_cex() {
        for (tests, label, blame) in [
            (TESTS, REACHABLE, BlameTarget::ImplCode),
            ("", INDUCTIVE_CEX, BlameTarget::RefinementMap),
        ] {
            let f = d0(&counter("3", "1", EXACT, tests), 8).expect_err("three increments for two");
            assert_eq!(
                (f.gate, f.kind, f.blame),
                (GateId::D0, FailureKind::Violation, blame)
            );
            assert!(f.detail.starts_with(&format!("{label}: ")), "{f}");
            assert!(
                f.witness.as_ref().is_some_and(|w| w.contains("`bump`")),
                "{f}"
            );
        }
    }

    #[test]
    fn d0_blames_a_map_that_only_fails_off_the_tested_runs() {
        let weak =
            "i.last.tapes.n == s.last.tapes.n && (i.last.tapes.todo == 0 || i.last.tapes.n == 0)";
        let f = d0(&counter("2", "1", weak, TESTS), 8).expect_err("the map relates pending work");
        assert!(f.detail.starts_with("inductive-cex: "), "{f}");
        assert_eq!(f.blame, BlameTarget::RefinementMap);
    }

    #[test]
    fn d0_compares_returned_values() {
        let core = counter("2", "1", "i.last.tapes.todo == 0", TESTS);
        let f = d0(&core, 8).expect_err("unrelated counters return different totals");
        assert!(
            f.witness.as_ref().is_some_and(|w| w.contains("`total`")),
            "{f}"
        );
    }

    #[test]
    fn d0_budget_exhaustion_is_never_a_violation() {
        let spin = "partial fn spin(n: U64) -> U64 { spin(U64::wrapping_add(n, 1)) }";
        let looping_step = r"
pub abi TotalAbi { rule total() -> U64; }
pub machine Base : TotalAbi {
    tapes { n: U64 }
    rule total() -> U64 { n: v } where { v }
}
pub machine Fast : TotalAbi {
    tapes { n: U64 }
    rule drain { n: v => spin(v) }
    rule total() -> U64 { n: v } where { U64::wrapping_add(v, 1) }
}
fn agree(i: Trace<Fast>, s: Trace<Base>) -> Bool { i.last.tapes.n == s.last.tapes.n }
refinement FastRefinesBase : Fast => Base { map = agree; observes = { total }; }
test s { Base::init({ n: 4 }).total() }
test i { Fast::init({ n: 4 }).total() }
";
        let core = kayo_dsl::lang::elaborate_spec(&format!("{spin}{looping_step}"))
            .unwrap_or_else(|e| panic!("{e:?}"));
        let f = d0(&core, 8).expect_err("the schedule search runs out of budget");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");

        let map = "if (i.last.tapes.todo == 0) { i.last.tapes.n == s.last.tapes.n } else { spin(0) == 0 }";
        let core = |bump: &str| counter(bump, "1", map, &format!("{TESTS}\n{spin}"));
        let matched = d0(&core("2"), 8);
        let Ok(StageOutcome::Passed { evidence }) = &matched else {
            panic!("{matched:?}");
        };
        assert!(
            evidence.contains(" 0 exhausted") && evidence.contains(", 2:"),
            "a later schedule still matches: {evidence}"
        );
        let f = d0(&core("1"), 8).expect_err("only `total` is compared");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
        assert!(
            f.detail.contains("no step of `bump` was compared"),
            "a map without an outcome is not compared: {f}"
        );
    }

    #[test]
    fn d0_refused_step_after_an_undecided_map_is_inconclusive() {
        let spin = "partial fn spin(n: U64) -> U64 { spin(U64::wrapping_add(n, 1)) }";
        let map = "if (i.last.tapes.todo == 1) { spin(0) == 0 } else { i.last.tapes.n == s.last.tapes.n && i.last.tapes.todo == 0 }";
        let core = counter("1", "2", map, &format!("{TESTS}\n{spin}"));
        let f = d0(&core, 8).expect_err("`bump` is not compared");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
    }

    #[test]
    fn d0_without_a_compared_step_never_passes() {
        let f = d0(&counter("2", "1", "false", TESTS), 8).expect_err("no pair is related");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
    }

    #[test]
    fn d0_with_crash_clause_is_inconclusive() {
        let src = r"
abi Kv { rule get() -> U8; }
machine Disk {
    tapes { d: U8, }
    rule read() -> U8 { d: v, } where { v }
    rule power_loss(f: U8) { d: _ => f, }
    rule faults() -> List<U8> { d: v, } where { [v] }
    rule sync() { d: v => v, }
}
machine Spec : Kv {
    tapes { v: U8, }
    rule get() -> U8 { v: x, } where { x }
}
machine Impl : Kv {
    tapes { disk: Disk, }
    rule get() -> U8 { disk: d => d1, } where { let (d1, res) = d.read(); res }
}
fn m(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.disk.d == s.last.tapes.v
}
refinement R : Impl => Spec {
    map = m;
    observes = { get };
    crash = {
        persist = disk.power_loss;
        faults = disk.faults;
        barrier = disk.sync;
    };
}
";
        let core = kayo_dsl::lang::elaborate_spec(src).expect("elaborate");
        let f = d0_stutter(&core, "R", 8).expect_err("crash refinement must not pass D0");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
        assert!(f.detail.contains("crash"), "{f}");

        let buggy_src = format!(
            "{}\ntest s0 {{ Spec::init({{ v: 0 }}) }}\ntest s1 {{ Spec::init({{ v: 1 }}).get() }}\ntest i0 {{ Impl::init({{ disk: Disk::init({{ d: 0 }}) }}).get() }}\n",
            src.replace("let (d1, res) = d.read(); res", "let (d1, _) = d.read(); 77")
        );
        let buggy_core = kayo_dsl::lang::elaborate_spec(&buggy_src).expect("elaborate buggy");
        let v = d0_stutter(&buggy_core, "R", 8).expect_err("crash-free bug must still fail D0");
        assert_eq!(
            v.kind,
            FailureKind::Violation,
            "crash clause must not discard a real crash-free D0 counterexample: {v}"
        );
    }

    #[test]
    fn refine_law_flag_slices_single_law_and_records_campaign_receipt() {
        let src = r#"
pub enum Tok { Word(Str) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    WordTok: Str = "[a-z]+",
}
pub grammar G : Lex <-> Tok {
    Tok { WordTok(w) <-> Tok::Word(w); }
}
pub transparent fn parse_ok(s: Str) -> Bool {
    match G_parse_str(s) { Option::Some(_) => true, Option::None => false }
}
pub transparent fn inc(x: U64) -> U64 { U64::wrapping_add(x, 1) }
law inc_eq: forall x: U64. inc(x) == U64::wrapping_add(x, 1);
law_group Arith@"1.0" {
    law add_zero: forall x: U64. U64::wrapping_add(x, 0) == x;
    law inc_self: forall x: U64. inc(x) == inc(x);
}
pub abi NopAbi { rule nop(); }
pub machine M : NopAbi { tapes { v: U64 } rule nop() { v: x => x } }
refinement SelfRef : M => M { observes = { nop }; }
"#;
        let tmp = tempfile::tempdir().expect("tempdir");
        let path = tmp.path().join("pkg.kayo");
        let out = tmp.path().join("lean_out");
        let out_grp = tmp.path().join("lean_grp");
        std::fs::write(&path, src).expect("write");

        let mut recorded = false;
        let args = refine_args(
            &path,
            &["--law", "inc_eq", "--emit-lean", out.to_str().expect("utf8")],
        );
        let report = build_with(&args, |_| recorded = true).expect("law slice emits cleanly");
        assert!(recorded, "filtered --law slice must record a campaign receipt");
        assert!(report.lean.is_some(), "expected Lean emission for grammar-free law slice");
        assert!(
            report
                .package
                .as_ref()
                .expect("pkg")
                .refinements
                .is_empty(),
            "--law slice must not report unrelated refinements"
        );

        let grp_args = refine_args(
            &path,
            &["--law", "Arith", "--emit-lean", out_grp.to_str().expect("utf8")],
        );
        let grp_report = build_with(&grp_args, |_| ()).expect("law_group slice emits cleanly");
        assert_eq!(
            grp_report.lean.as_ref().expect("lean").theorems.len(),
            2,
            "expected both theorems of Arith group"
        );

        let member_args = refine_args(&path, &["--law", "Arith::add_zero"]);
        let err = build_with(&member_args, |_| ())
            .expect_err("group::member must fail closed instead of silently widening")
            .to_string();
        assert!(err.contains("pass `--law Arith`"), "{err}");

        let bad_args = refine_args(&path, &["--law", "missing_law"]);
        let err = build_with(&bad_args, |_| ()).expect_err("unknown law must fail");
        assert!(err.to_string().contains("unknown law `missing_law`"), "{err}");

        let dep_dir = tmp.path().join("dep");
        let app_dir = tmp.path().join("app");
        std::fs::create_dir_all(&dep_dir).expect("mkdir dep");
        std::fs::create_dir_all(&app_dir).expect("mkdir app");
        std::fs::write(
            dep_dir.join("kayo.toml"),
            "[package]\nname = \"dep-pkg\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
        )
        .expect("dep manifest");
        std::fs::write(
            dep_dir.join("main.kayo"),
            "pub transparent fn inc(x: U64) -> U64 { U64::wrapping_add(x, 1) }\nlaw dep_false: forall x: U64. inc(x) == x;\n",
        )
        .expect("dep main");
        std::fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"app-pkg\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[dependencies]\ndep-pkg = { path = \"../dep\" }\n",
        )
        .expect("app manifest");
        std::fs::write(
            app_dir.join("main.kayo"),
            "import dep_pkg::main::{inc};\npub transparent fn f(x: U64) -> U64 { inc(x) }\n",
        )
        .expect("app main");
        let dep_law_args = refine_args(&app_dir.join("kayo.toml"), &["--law", "dep_false"]);
        let dep_err = build_with(&dep_law_args, |_| ())
            .expect_err("dependency law must be rejected by --law")
            .to_string();
        assert!(
            dep_err.contains("belongs to dependency package"),
            "{dep_err}"
        );
    }

    fn refine_args(path: &Path, extra: &[&str]) -> RefineArgs {
        #[derive(clap::Parser)]
        struct Cli {
            #[command(flatten)]
            args: RefineArgs,
        }
        let argv = ["refine", path.to_str().expect("utf-8")];
        <Cli as clap::Parser>::parse_from(argv.iter().chain(extra)).args
    }

    fn refine(source: &str, extra: &[&str], json: bool) -> (bool, String) {
        let tmp = tempfile::tempdir().expect("tempdir");
        let path = tmp.path().join("pkg.kayo");
        std::fs::write(&path, source).expect("write");
        run(&refine_args(&path, extra), json).expect("refine")
    }

    #[test]
    fn refine_plausible_log_needs_a_message_for_every_goal() {
        let goals = ["a", "b", "c"].map(|g| (format!("law_{g}"), format!("P.Laws.law_{g}")));
        let module = plausible_module("P", &goals, 9);
        for (i, (_, law)) in goals.iter().enumerate() {
            let line = module.lines().nth(CHECKS_LINE + i - 1).expect("check");
            assert!(line.starts_with(&format!("example : {law} ")), "{line}");
        }
        let file = "P/Sidecar/Plausible.lean";
        let log = format!(
            "error: {file}:7:5: kayo_plausible falsified the goal on trial 2 after 0 shrinks\n  b := 77\nfalse instance:\n  f 77 = 77\nwarning: {file}:8:0: declaration uses `sorry`\nerror: {file}:9:5: kayo_plausible gave up: no trial passed\nerror: build failed\n"
        );
        let rows = plausible_rows(&log, file, &goals, 9).expect("rows");
        let OracleVerdict::Counterexample { witness } = &rows[0].verdict else {
            panic!("{rows:?}");
        };
        assert!(
            witness.ends_with("b := 77 false instance: f 77 = 77"),
            "{witness}"
        );
        assert_eq!(
            rows[1].verdict,
            OracleVerdict::NoCounterexample { trials: 9 }
        );
        assert_eq!(
            rows[2].verdict,
            OracleVerdict::NoCounterexample { trials: 0 }
        );

        for bad in [
            String::new(),
            format!("warning: {file}:7:0: declaration uses `sorry`\n"),
            log.replace("kayo_plausible gave up", "unknown identifier"),
        ] {
            assert!(plausible_rows(&bad, file, &goals, 9).is_err(), "{bad}");
        }
    }

    #[test]
    fn refine_plausible_tactic_rejects_a_false_law_before_other_checks() {
        if !kayo_lang_verify::lang::compare::lean_toolchain_available() {
            return;
        }
        let source = |body: &str| {
            format!(
                "pub transparent fn id(b: U8) -> U8 {{ {body} }}\nlaw same: forall b: U8. id(b) == b;\ntest t {{ id(3) }}\n"
            )
        };
        let trap = source("if b == 77 { 0 } else { b }");
        let (clean, out) = refine(&trap, &["--plausible-tactic=2000"], true);
        let report: serde_json::Value = serde_json::from_str(&out).expect("json");
        assert!(!clean, "{report:#}");
        assert_eq!(report["verdict"], "rejected", "{report:#}");
        assert_eq!(report["plausible"]["status"], "falsified", "{report:#}");
        assert!(out.contains("b := 77"), "{report:#}");

        let (clean, text) = refine(&source("b"), &["--plausible-tactic"], false);
        assert!(clean, "{text}");
        assert!(
            text.contains("law_same: no counterexample in 100 trial(s)"),
            "{text}"
        );
        assert!(text.starts_with("refine [package]: ELABORATED"), "{text}");
    }

    fn refine_receipts(
        source: &str,
        extra: &[&str],
    ) -> (RefineReport, Vec<CampaignReceipt>, String) {
        let tmp = tempfile::tempdir().expect("tempdir");
        let path = tmp.path().join("pkg.kayo");
        std::fs::write(&path, source).expect("write");
        let args = refine_args(&path, extra);
        let mut receipts = Vec::new();
        let report = build_with(&args, |r| receipts.push(r.clone())).expect("refine");
        let digest = load_package(&path).expect("package").core.semantic_digest.clone();
        (report, receipts, digest)
    }

    #[test]
    fn refine_receipt_of_a_falsified_law_is_not_clean() {
        if !kayo_lang_verify::lang::compare::lean_toolchain_available() {
            return;
        }
        let trap = "pub transparent fn id(b: U8) -> U8 { if b == 77 { 0 } else { b } }
law same: forall b: U8. id(b) == b;
test t { id(3) }
";
        let (report, receipts, digest) = refine_receipts(trap, &["--plausible-tactic=2000"]);
        assert_eq!(report.verdict, "rejected");
        let [receipt] = &receipts[..] else {
            panic!("{receipts:?}");
        };
        assert_eq!(receipt.status, CampaignStatus::Findings { count: 1 });
        assert_eq!(
            normalize_world1_digest(&receipt.spec_world1_digest),
            normalize_world1_digest(&digest)
        );
        assert!(
            receipt.findings_preview.iter().any(|f| f.contains("b := 77")),
            "{receipt:?}"
        );
    }

    #[test]
    fn refine_receipt_is_recorded_with_and_without_filter() {
        let (_, receipts, digest) = refine_receipts(&negated(""), &[]);
        assert_eq!(receipts.len(), 1);
        assert_eq!(
            normalize_world1_digest(&receipts[0].spec_world1_digest),
            normalize_world1_digest(&digest)
        );
        let (_, filtered, _) =
            refine_receipts(&negated(""), &["--refinement", "NegRefinesBase"]);
        assert_eq!(filtered.len(), 1, "{filtered:?}");
        assert_eq!(
            normalize_world1_digest(&filtered[0].spec_world1_digest),
            normalize_world1_digest(&digest)
        );
    }

    #[test]
    fn refine_receipt_maps_clean_elaborated_and_accepted_passes() {
        let (mut report, receipts, digest) = refine_receipts(&negated(""), &[]);
        assert_eq!(report.verdict, "elaborated");
        assert_eq!(receipts[0].status, CampaignStatus::Clean);
        assert!(receipts[0].findings_preview.is_empty(), "{receipts:?}");

        report.verdict = "accepted";
        let args = refine_args(Path::new("pkg.kayo"), &[]);
        let receipt = refine_receipt(&args, &digest, &report);
        assert_eq!(receipt.status, CampaignStatus::Clean);
        assert!(receipt.findings_preview.is_empty(), "{receipt:?}");
    }

    #[test]
    fn refine_receipt_previews_every_kind_of_failure() {
        let (mut report, _, digest) =
            refine_receipts(&counter_source("3", "1", EXACT, TESTS), &[]);
        assert!(report.adequacy[0].gates.iter().any(|g| g.status == "failed"));
        let tmp = tempfile::tempdir().expect("tempdir");
        let gate = tmp.path().join("gate.json");
        std::fs::write(&gate, r#"{"judgement": "rejected", "report": {}}"#).expect("write");
        let mut run = run_gate(&gate, false).expect("gate");
        run.status = "rejected";
        run.problems = (0..9).map(|i| format!("gate problem {i}")).collect();
        report.comparator = Some(run);
        report.lean = Some(LeanView {
            package: "Pkg".to_owned(),
            files_written: 0,
            theorems: Vec::new(),
            verify: Some(LeanVerifyView {
                accepted: false,
                judgement: "rejected".to_owned(),
                sandboxed: true,
                paranoid: false,
                kernels: Vec::new(),
                six_tuple: None,
                premises: BTreeMap::new(),
                error: Some("lean problem".to_owned()),
            }),
        });
        report.plausible = Some(PlausibleView {
            status: "inconclusive",
            detail: "no goal was tested".to_owned(),
            rows: Vec::new(),
        });
        report.verdict = "rejected";
        let args = refine_args(Path::new("pkg.kayo"), &[]);
        let receipt = refine_receipt(&args, &digest, &report);
        assert_eq!(receipt.findings_preview.len(), 5);
        for part in ["gate problem 0", "lean problem", "no goal was tested", "D0"] {
            assert!(
                receipt.findings_preview.iter().any(|f| f.contains(part)),
                "{part}: {receipt:?}"
            );
        }
    }

    #[test]
    fn refine_gate_subject_rejects_every_package_option() {
        for extra in [
            &["--refinement", "R"][..],
            &["--law", "L"],
            &["--secret", "key"],
            &["--comparator", "other.json"],
            &["--discharge", "p=t"],
        ] {
            let args = refine_args(Path::new("absent.json"), extra);
            let err = build_with(&args, |_| panic!("receipt"))
                .expect_err("package option")
                .to_string();
            assert!(err.contains(extra[0]), "{extra:?}: {err}");
        }
    }

    fn vault(check: &str) -> String {
        format!(
            "pub struct Vault {{ key: U64, nonce: U64 }}
pub transparent fn disclosed(s: Vault) -> U64 {{ s.nonce }}
pub abi CheckAbi {{ rule check(); }}
pub machine Spec : CheckAbi {{
    tapes {{ key: U64, guess: U64, ok: Bool }}
    rule check() {{ key: k, guess: g, ok: _ => k == g }}
}}
pub machine Impl : CheckAbi {{
    tapes {{ key: U64, guess: U64, ok: Bool }}
    rule check() {{ key: k, guess: g, ok: _ => {check} }}
}}
fn same(i: Trace<Impl>, s: Trace<Spec>) -> Bool {{
    let a = i.last.tapes;
    let b = s.last.tapes;
    a.key == b.key && a.guess == b.guess && a.ok == b.ok
}}
refinement ImplRefinesSpec : Impl => Spec {{ map = same; observes = {{ check }}; }}
test s {{ Spec::init({{ key: 1, guess: 7, ok: false }}).check() }}
test i {{ Impl::init({{ key: 1, guess: 7, ok: false }}).check() }}
"
        )
    }

    #[test]
    fn refine_reports_the_stutter_check_and_the_secret_branch() {
        if !kayo_dsl::lang::prove::z3_available() {
            return;
        }
        let gate = |report: &serde_json::Value, id: &str| {
            let gates = report["adequacy"][0]["gates"].as_array().expect("gates");
            gates
                .iter()
                .find(|g| g["gate"] == id)
                .expect("gate")
                .clone()
        };
        let leaky = vault("if (k == g) { true } else { false }");
        let (clean, out) = refine(&leaky, &["--secret", "key"], true);
        let report: serde_json::Value = serde_json::from_str(&out).expect("json");
        assert!(!clean, "{report:#}");
        assert_eq!(report["verdict"], "rejected", "{report:#}");
        assert_eq!(gate(&report, "D0")["status"], "passed", "{report:#}");
        let q6 = gate(&report, "Q6");
        assert_eq!(q6["status"], "failed", "{q6:#}");
        assert_eq!(q6["reachability"], REACHABLE, "{q6:#}");
        let (_, text) = refine(&leaky, &["--secret", "key"], false);
        assert!(text.contains("Q6: failed [reachable]"), "{text}");

        let (_, out) = refine(&vault("k == g"), &["--secret", "key"], true);
        let report: serde_json::Value = serde_json::from_str(&out).expect("json");
        assert_eq!(gate(&report, "Q6")["status"], "passed", "{report:#}");

        let (clean, text) = refine(&vault("k != g"), &[], false);
        assert!(!clean, "{text}");
        assert!(text.contains("D0: failed [reachable]"), "{text}");
    }

    /// `Till::pay` emits `Paid(spec)` in the specification and `Paid(imp)` in the implementation.
    fn till(spec: &str, imp: &str, observes: &str) -> CoreProgram {
        kayo_dsl::lang::elaborate_spec(&format!(
            "pub enum TillEvent {{ Paid(U64), Idle }}
pub abi TillAbi {{ rule pay(); }}
pub machine Till : TillAbi emits TillEvent {{
    tapes {{ n: U64 }}
    rule pay() {{ n: v => U64::wrapping_add(v, 1) }} where {{ emit TillEvent::Paid({spec}); }}
}}
pub machine FastTill : TillAbi emits TillEvent {{
    tapes {{ n: U64 }}
    rule pay() {{ n: v => U64::wrapping_add(v, 1) }} where {{ emit TillEvent::Paid({imp}); }}
}}
fn agree(i: Trace<FastTill>, s: Trace<Till>) -> Bool {{ i.last.tapes.n == s.last.tapes.n }}
refinement FastRefinesBase : FastTill => Till {{ map = agree; observes = {{ {observes} }}; }}
test s {{ Till::init({{ n: 4 }}).pay() }}
test i {{ FastTill::init({{ n: 4 }}).pay() }}
"
        ))
        .unwrap_or_else(|e| panic!("{e:?}"))
    }

    #[test]
    fn d0_compares_the_payload_of_an_observed_event() {
        let f = d0(&till("1", "2", "pay, Paid"), 8).expect_err("Paid(1) vs Paid(2)");
        assert_eq!(f.kind, FailureKind::Violation, "{f}");
        assert!(
            f.witness.as_ref().is_some_and(|w| w.contains("Paid")),
            "{f}"
        );
        for (imp, observes) in [("1", "pay, Paid"), ("2", "pay")] {
            let same = d0(&till("1", imp, observes), 8);
            assert!(
                matches!(same, Ok(StageOutcome::Passed { .. })),
                "{imp} {observes}: {same:?}"
            );
        }
        let f = d0(&till("1", "1", "pay, Idle"), 8).expect_err("`Idle` is never emitted");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
        assert!(f.detail.contains("no step of `Idle` was compared"), "{f}");
    }

    #[test]
    fn d0_accepts_an_observed_event_from_a_later_automatic_step() {
        let core = |payload: &str| {
            kayo_dsl::lang::elaborate_spec(&format!(
                "pub enum TillEvent {{ Paid(U64), Idle }}
pub abi TillAbi {{ rule pay(); }}
pub machine Till : TillAbi emits TillEvent {{
    tapes {{ n: U64 }}
    rule pay() {{ n: v => U64::wrapping_add(v, 1) }} where {{ emit TillEvent::Paid(1); }}
}}
pub machine FastTill : TillAbi emits TillEvent {{
    tapes {{ n: U64, due: Bool }}
    rule pay() {{ n: v => U64::wrapping_add(v, 1), due: false => true }}
    rule bill {{ due: true => false }} where {{ emit TillEvent::Paid({payload}); }}
}}
fn agree(i: Trace<FastTill>, s: Trace<Till>) -> Bool {{
    i.last.tapes.n == s.last.tapes.n && !i.last.tapes.due
}}
refinement FastRefinesBase : FastTill => Till {{ map = agree; observes = {{ pay, Paid }}; }}
"
            ))
            .unwrap_or_else(|e| panic!("{e:?}"))
        };
        assert!(d0(&core("1"), 8).is_ok(), "{:?}", d0(&core("1"), 8));
        let f = d0(&core("2"), 8).expect_err("the later event has another payload");
        assert_eq!(f.kind, FailureKind::Violation, "{f}");
    }

    #[test]
    fn d0_with_an_unmatched_observes_entry_is_inconclusive() {
        let core = kayo_dsl::lang::elaborate_spec(
            "pub abi BaseAbi { rule bump(); rule extra(); }
pub abi FastAbi { rule bump(); }
pub machine Base : BaseAbi {
    tapes { n: U64 }
    rule bump() { n: v => U64::wrapping_add(v, 1) }
    rule extra() { n: v => v }
}
pub machine Fast : FastAbi {
    tapes { n: U64 }
    rule bump() { n: v => U64::wrapping_add(v, 1) }
}
fn agree(i: Trace<Fast>, s: Trace<Base>) -> Bool { i.last.tapes.n == s.last.tapes.n }
refinement FastRefinesBase : Fast => Base { map = agree; observes = { bump, extra }; }
",
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
        let f = d0(&core, 8).expect_err("`extra` is not compared");
        assert_eq!(f.kind, FailureKind::Inconclusive, "{f}");
        assert!(
            f.detail
                .contains("`extra` is not a callable rule of `Fast`"),
            "{f}"
        );
    }

    /// The implementation adds `on` in its second typestate. The unshared tape `log` gives every
    /// implementation sample two partners, so the first typestate alone can use the whole cap.
    fn switch(on: &str) -> CoreProgram {
        kayo_dsl::lang::elaborate_spec(&format!(
            "pub machine Base {{
    tapes {{ a: U64, b: U64, c: U64, log: U64 }}
    rule tick {{ a: v => U64::wrapping_add(v, 1) }}
}}
pub machine Fast {{
    states {{ Off, On }}
    tapes {{ a: U64, b: U64, c: U64 }}
    rule tick_off: Off -> Off {{ a: v => U64::wrapping_add(v, 1) }}
    rule tick_on: On -> On {{ a: v => U64::wrapping_add(v, {on}) }}
}}
fn agree(i: Trace<Fast>, s: Trace<Base>) -> Bool {{
    i.last.tapes.a == s.last.tapes.a && i.last.tapes.b == s.last.tapes.b && i.last.tapes.c == s.last.tapes.c
}}
refinement FastRefinesBase : Fast => Base {{ map = agree; }}
"
        ))
        .unwrap_or_else(|e| panic!("{e:?}"))
    }

    #[test]
    fn d0_samples_every_typestate() {
        let Ok(StageOutcome::Passed { evidence }) = d0(&switch("1"), 8) else {
            panic!("{:?}", d0(&switch("1"), 8));
        };
        assert!(
            evidence.contains(&format!("{MAX_PAIRS} sampled related pair(s)")),
            "{evidence}"
        );
        let f = d0(&switch("3"), 8).expect_err("the second typestate steps by three");
        assert_eq!(f.kind, FailureKind::Violation, "{f}");
        assert!(f.witness.as_ref().is_some_and(|w| w.contains("\"On\"")), "{f}");
    }

    #[test]
    fn take_turns_shares_the_cap() {
        let queues = vec![(0..9).collect(), VecDeque::from([10]), (20..29).collect()];
        assert_eq!(take_turns(queues, 6), [0, 10, 20, 1, 21, 2]);
    }

    /// A package that passes every gate a run without a comparator can decide.
    fn negated(map: &str) -> String {
        format!(
            "pub struct Vault {{ x: Int, pin: Int }}
pub fn disclosed(s: Vault) -> Int {{ s.pin }}
pub abi CounterAbi {{ rule bump(); rule total() -> Int; }}
pub machine Base : CounterAbi {{
    tapes {{ x: Int }}
    rule bump() {{ x: n => n + 1 }}
    rule total() -> Int {{ x: n }} where {{ n }}
}}
machine Neg : CounterAbi {{
    tapes {{ y: Int }}
    rule bump() {{ y: n => n - 1 }}
    rule total() -> Int {{ y: n }} where {{ -n }}
}}
fn agree(i: Trace<Neg>, s: Trace<Base>) -> Bool {{ i.last.tapes.y + s.last.tapes.x == 0 }}
refinement NegRefinesBase : Neg => Base {{ {map} observes = {{ total, bump }}; }}
test b0 {{ Base::init({{ x: 0 }}).total() }}
test b1 {{ Base::init({{ x: 0 }}).bump().total() }}
test b2 {{ Base::init({{ x: 5 }}).bump().bump().total() }}
test n0 {{ Neg::init({{ y: 0 }}).total() }}
test n1 {{ Neg::init({{ y: 0 }}).bump().total() }}
test n2 {{ Neg::init({{ y: 5 }}).bump().bump().total() }}
test related {{ agree(Neg::init({{ y: 0 }}).bump(), Base::init({{ x: 0 }}).bump()) }}
"
        )
    }

    fn verdict(source: &str, extra: &[&str]) -> (bool, serde_json::Value) {
        let (clean, out) = refine(source, extra, true);
        (clean, serde_json::from_str(&out).expect("json"))
    }

    #[test]
    fn a_requested_check_without_a_verdict_is_not_clean() {
        let (clean, report) = verdict(&negated(""), &[]);
        assert!(clean, "{report:#}");
        assert_eq!(report["verdict"], "elaborated", "{report:#}");

        let mapped = negated("map = agree;");
        let (clean, report) = verdict(&mapped, &[]);
        assert!(clean, "{report:#}");
        let unmatched = mapped
            .replace("machine Base : CounterAbi", "machine Base : BaseAbi")
            .replace("{ x: n } where { n }", "{ x: n } where { n }\n    rule peek() { x: n }")
            .replace("observes = { total, bump }", "observes = { total, bump, peek }")
            + "pub abi BaseAbi { rule bump(); rule total() -> Int; rule peek(); }\ntest p { Base::init({ x: 0 }).peek() }\n";
        for (what, source, extra) in [
            ("Q6", negated(""), &["--secret", "y"][..]),
            ("D0", unmatched, &[]),
        ] {
            let (clean, report) = verdict(&source, extra);
            assert!(!clean, "{what}: {report:#}");
            assert_eq!(report["verdict"], "inconclusive", "{what}: {report:#}");
        }
        let (clean, text) = refine(&negated(""), &["--secret", "y"], false);
        assert!(!clean, "{text}");
        assert!(text.starts_with("refine [package]: INCONCLUSIVE"), "{text}");
    }

    #[test]
    fn an_inconclusive_plausible_search_is_not_clean() {
        let (clean, report) = verdict(&negated(""), &["--plausible-tactic"]);
        assert!(!clean, "{report:#}");
        assert_eq!(report["plausible"]["status"], "inconclusive", "{report:#}");
        assert_eq!(report["verdict"], "inconclusive", "{report:#}");
    }

    fn batched_wal_source(batch_add: &str, cap_guard: &str) -> String {
        format!(
            "pub abi WalAbi {{
    rule enqueue();
    rule committed() -> U64;
}}
pub machine Spec : WalAbi {{
    tapes {{ committed: U64, pending: U64 }}
    rule enqueue() {{
        committed: c => c,
        pending: p => U64::wrapping_add(p, 1),
    }} {cap_guard}
    rule apply {{
        committed: c => U64::wrapping_add(c, 1),
        pending: p => p - 1,
    }} where {{ requires p > 0; }}
    rule committed() -> U64 {{ committed: c, pending: p }} where {{ c }}
}}
pub machine Impl : WalAbi {{
    tapes {{ committed: U64, pending: U64 }}
    rule enqueue() {{
        committed: c => c,
        pending: p => U64::wrapping_add(p, 1),
    }} {cap_guard}
    rule flush_batch {{
        committed: c => U64::wrapping_add(c, {batch_add}),
        pending: p => p - 2,
    }} where {{ requires p >= 2; }}
    rule flush_one {{
        committed: c => U64::wrapping_add(c, 1),
        pending: p => p - 1,
    }} where {{ requires p == 1; }}
    rule committed() -> U64 {{ committed: c, pending: p }} where {{ c }}
}}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {{
    i.last.tapes.committed == s.last.tapes.committed && i.last.tapes.pending == s.last.tapes.pending
}}
refinement WalRefinesSpec : Impl => Spec {{ map = agree; observes = {{ enqueue, committed }}; }}
test s0 {{ Spec::init({{ committed: 0, pending: 0 }}) }}
test i0 {{ Impl::init({{ committed: 0, pending: 0 }}) }}
"
        )
    }

    #[test]
    fn d0_frontier_batched_flush_explains_one_impl_step_with_two_spec_steps() {
        let src = batched_wal_source("2", "where { requires U64::wrapping_add(c, p) < 2; }");
        let core = kayo_dsl::lang::elaborate_spec(&src).expect("elaborate");

        let one_step = d0_frontier_search(
            &core,
            "WalRefinesSpec",
            FrontierConfig {
                max_spec_steps: 1,
                ..FrontierConfig::default()
            },
        );
        assert!(
            matches!(one_step.verdict, FrontierVerdict::Diverged(_)),
            "1-step spec bound must fail to explain a 2-item batched flush: {:?}",
            one_step.verdict
        );

        let two_step = d0_frontier_search(&core, "WalRefinesSpec", FrontierConfig::default());
        assert_eq!(
            two_step.verdict,
            FrontierVerdict::Explained,
            "2-step spec bound must explain the finite batched-flush refinement: {:?}",
            two_step.gate
        );
        let Ok(StageOutcome::Passed { evidence }) = &two_step.gate else {
            panic!("expected Passed gate: {:?}", two_step.gate);
        };
        assert!(
            evidence.contains("2:") && evidence.contains("[explained]"),
            "expected 2-step spec explanation in evidence: {evidence}"
        );

        let unbounded_src = batched_wal_source("2", "");
        let unbounded_core = kayo_dsl::lang::elaborate_spec(&unbounded_src).expect("elaborate");
        let prefix = d0_frontier_search(
            &unbounded_core,
            "WalRefinesSpec",
            FrontierConfig {
                max_depth: 3,
                ..FrontierConfig::default()
            },
        );
        assert_eq!(prefix.verdict, FrontierVerdict::PrefixExplained);
        assert!(prefix.gate.is_ok(), "{:?}", prefix.gate);
    }

    #[test]
    fn d0_frontier_callable_batched_flush_explains_with_two_spec_apply_steps() {
        let src = "pub abi BufAbi {
    rule write();
    rule flush();
    rule committed() -> U64;
}
pub machine Spec : BufAbi {
    tapes { committed: U64, pending: U64 }
    rule write() {
        committed: c => c,
        pending: p => U64::wrapping_add(p, 1),
    } where { requires p < 2 && c < 2; }
    rule apply {
        committed: c => U64::wrapping_add(c, 1),
        pending: p => p - 1,
    } where { requires p > 0; }
    rule flush() {
        committed: c => c,
        pending: 0 => 0,
    }
    rule committed() -> U64 { committed: c, pending: p } where { c }
}
pub machine Impl : BufAbi {
    tapes { committed: U64, pending: U64 }
    rule write() {
        committed: c => c,
        pending: p => U64::wrapping_add(p, 1),
    } where { requires p < 2 && c < 2; }
    rule flush() {
        committed: c => U64::wrapping_add(c, p),
        pending: p => 0,
    }
    rule committed() -> U64 { committed: c, pending: p } where { c }
}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.committed == s.last.tapes.committed
        && i.last.tapes.pending == s.last.tapes.pending
        && i.last.tapes.pending <= 2
}
refinement BufRefinesSpec : Impl => Spec { map = agree; observes = { write, flush, committed }; }
test s0 { Spec::init({ committed: 0, pending: 0 }) }
test i0 { Impl::init({ committed: 0, pending: 0 }) }
";
        let core = kayo_dsl::lang::elaborate_spec(src).expect("elaborate");
        let outcome = d0_frontier_search(&core, "BufRefinesSpec", FrontierConfig::default());
        assert_eq!(outcome.verdict, FrontierVerdict::Explained, "{:?}", outcome.gate);
    }

    #[test]
    fn d0_frontier_divergence_emits_valid_replayable_adr015_itf() {
        use kayo_lang_verify::lang::itf_replay::replay_itf_trace;

        let buggy_src = batched_wal_source("3", "where { requires U64::wrapping_add(c, p) < 2; }");
        let core = kayo_dsl::lang::elaborate_spec(&buggy_src).expect("elaborate");
        let outcome = d0_frontier_search(&core, "WalRefinesSpec", FrontierConfig::default());
        let FrontierVerdict::Diverged(div) = outcome.verdict else {
            panic!("expected Diverged, got {:?}", outcome.verdict);
        };
        assert_eq!(div.refinement, "WalRefinesSpec");
        assert!(div.mismatched_field.contains("committed"), "{div:?}");

        let itf = export_refinement_divergence_itf(&core, &div).expect("export divergence itf");
        assert_eq!(itf["#meta"]["format"], "ITF");
        assert_eq!(
            itf["#meta"]["format-description"],
            "https://apalache-mc.org/docs/adr/015adr-trace.html"
        );
        assert!(itf["vars"].is_array(), "{itf:#}");
        assert!(
            itf["states"].as_array().is_some_and(|s| !s.is_empty()),
            "{itf:#}"
        );
        let ref_meta = &itf["#meta"]["kayo"]["refinement"];
        assert_eq!(ref_meta["name"], "WalRefinesSpec");
        assert_eq!(ref_meta["verdict"], "Diverged");
        assert_eq!(ref_meta["step"], div.step);
        assert_eq!(ref_meta["mismatched_field"], div.mismatched_field);

        let replayed = replay_itf_trace(&core, &itf, None).expect("replay divergence itf");
        assert_eq!(
            replayed.steps().len(),
            itf["states"].as_array().expect("states").len()
        );

        let tmp = tempfile::tempdir().expect("tempdir");
        let pkg_path = tmp.path().join("wal.kayo");
        let ktrc_path = tmp.path().join("out/divergence.ktrc");
        let itf_path = tmp.path().join("out/divergence.itf.json");
        std::fs::write(&pkg_path, &buggy_src).expect("write pkg");

        // Default `.ktrc` output via `--trace-out`:
        let (clean, out) = run(
            &refine_args(&pkg_path, &["--trace-out", ktrc_path.to_str().expect("utf8")]),
            true,
        )
        .expect("refine ktrc");
        assert!(!clean, "{out}");
        let report: serde_json::Value = serde_json::from_str(&out).expect("json");
        assert_eq!(
            report["divergence_itf"][0]["#meta"]["kayo"]["refinement"]["verdict"],
            "Diverged"
        );
        let engine = TraceEngine::open(&ktrc_path).expect("TraceEngine::open divergence .ktrc");
        assert_eq!(engine.source_kind(), "ktrc");
        let rm = engine.refinement_meta().expect("refinement_meta");
        assert_eq!(rm.name, "WalRefinesSpec");
        assert_eq!(rm.verdict, "Diverged");
        assert_eq!(rm.step, div.step as u64);
        assert_eq!(rm.mismatched_field, div.mismatched_field);
        assert!(!rm.lockstep.is_empty());
        assert!(!rm.last_good_spec_states.is_empty());
        assert!(!rm.dead_spec_candidates_json.is_empty());
        let mut ktrc_reader = KayotrcReader::open(&ktrc_path).expect("open ktrc reader");
        kayo_lang_verify::lang::kayotrc::verify_ktrc_replay(
            &mut ktrc_reader,
            &core,
            &BTreeMap::new(),
            None,
        )
        .expect("verify divergence .ktrc replay");

        // Explicit `.itf.json` export via `--trace-out`:
        let (clean_itf, out_itf) = run(
            &refine_args(&pkg_path, &["--trace-out", itf_path.to_str().expect("utf8")]),
            true,
        )
        .expect("refine itf");
        assert!(!clean_itf, "{out_itf}");
        let written: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&itf_path).expect("read itf"))
                .expect("parse written itf");
        assert_eq!(written["#meta"]["kayo"]["refinement"]["verdict"], "Diverged");
        replay_itf_trace(&core, &written, None).expect("replay written divergence itf");

        let switch_core = switch("3");
        let switch_out =
            d0_frontier_search(&switch_core, "FastRefinesBase", FrontierConfig::default());
        let FrontierVerdict::Diverged(switch_div) = switch_out.verdict else {
            panic!("expected switch(3) Diverged, got {:?}", switch_out.verdict);
        };
        let switch_itf =
            export_refinement_divergence_itf(&switch_core, &switch_div).expect("switch itf");
        assert_eq!(
            switch_itf["#meta"]["kayo"]["refinement"]["verdict"],
            "Diverged"
        );
        replay_itf_trace(&switch_core, &switch_itf, None).expect("replay stateful switch itf");
    }

    #[test]
    fn d0_frontier_budget_caps_return_inconclusive() {
        let src = batched_wal_source("2", "where { requires U64::wrapping_add(c, p) < 2; }");
        let core = kayo_dsl::lang::elaborate_spec(&src).expect("elaborate");

        let exp_capped = d0_frontier_search(
            &core,
            "WalRefinesSpec",
            FrontierConfig {
                max_spec_expansions: 1,
                ..FrontierConfig::default()
            },
        );
        assert!(
            matches!(exp_capped.verdict, FrontierVerdict::Inconclusive { .. }),
            "expansion cap hit must be Inconclusive, not Diverged: {:?}",
            exp_capped.verdict
        );
        assert_eq!(
            exp_capped.gate.expect_err("inconclusive gate").kind,
            FailureKind::Inconclusive
        );

        let frontier_capped = d0_frontier_search(
            &core,
            "WalRefinesSpec",
            FrontierConfig {
                max_frontier: 0,
                ..FrontierConfig::default()
            },
        );
        assert!(
            matches!(frontier_capped.verdict, FrontierVerdict::Inconclusive { .. }),
            "frontier cap 0 must be Inconclusive: {:?}",
            frontier_capped.verdict
        );
    }

    #[test]
    fn d0_trace_dependent_map_diverges_on_cyclic_machine_and_caps_at_prefix_explained() {
        let make_src = |limit: &str| {
            format!(
                r"
abi FlipAbi {{
    rule flip();
}}
machine Spec : FlipAbi {{
    tapes {{ b: Bool }}
    rule flip() {{ b: v => !v }}
}}
machine Impl : FlipAbi {{
    tapes {{ b: Bool }}
    rule flip() {{ b: v => !v }}
}}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {{
    i.last.tapes.b == s.last.tapes.b && List::len(i) < {limit}
}}
refinement FlipRefines : Impl => Spec {{ map = agree; observes = {{ flip }}; }}
test s0 {{ Spec::init({{ b: false }}) }}
test i0 {{ Impl::init({{ b: false }}) }}
"
            )
        };
        let core_div = kayo_dsl::lang::elaborate_spec(&make_src("6")).expect("elaborate < 6");
        let out_div = d0_frontier_search(&core_div, "FlipRefines", FrontierConfig::default());
        assert!(
            matches!(out_div.verdict, FrontierVerdict::Diverged(_)),
            "trace-dependent map `List::len(i) < 6` on cyclic Bool flip MUST diverge, got {:?}",
            out_div.verdict
        );

        let core_ok = kayo_dsl::lang::elaborate_spec(&make_src("1000")).expect("elaborate < 1000");
        let out_ok = d0_frontier_search(
            &core_ok,
            "FlipRefines",
            FrontierConfig {
                max_depth: 4,
                ..FrontierConfig::default()
            },
        );
        assert_eq!(
            out_ok.verdict,
            FrontierVerdict::PrefixExplained,
            "trace-dependent map MUST NOT claim Explained: {:?}",
            out_ok.verdict
        );
    }

    #[test]
    fn d0_divergence_itf_preserves_intermediate_resume_step_count() {
        let src = r"
abi PokeAbi {
    rule poke();
}
machine Spec : PokeAbi {
    tapes { n: U64, k: U64 }
    rule tick { n: v => v + 1 } where { requires v < 3; }
    rule poke() { k: _ => 1 }
}
machine Impl : PokeAbi {
    tapes { n: U64, k: U64 }
    rule tick { n: v => v + 1 } where { requires v < 3; }
    rule poke() { k: _ => if n == 1 { 50 } else { 1 } }
}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.n == s.last.tapes.n && i.last.tapes.k == s.last.tapes.k
}
refinement TickPokeRefines : Impl => Spec { map = agree; observes = { poke }; }
test s0 { Spec::init({ n: 0, k: 0 }) }
test i0 { Impl::init({ n: 0, k: 0 }) }
";
        let core = kayo_dsl::lang::elaborate_spec(src).expect("elaborate tick/poke");
        let outcome = d0_frontier_search(&core, "TickPokeRefines", FrontierConfig::default());
        let FrontierVerdict::Diverged(div) = outcome.verdict else {
            panic!("expected Diverged, got {:?}", outcome.verdict);
        };
        let itf = export_refinement_divergence_itf(&core, &div).expect("export exact itf");
        let states = itf["states"].as_array().expect("states array");
        assert!(
            states.len() >= 3,
            "expected [init(n=0), tick(n=1), poke(n=1,k=50), ...], got {itf:#}"
        );
        assert_eq!(states[1]["kayo::rule"], "tick", "step 1 must be tick: {itf:#}");
        assert_eq!(states[1]["n"]["#bigint"], "1", "step 1 must stop at n=1: {itf:#}");
        assert_eq!(states[2]["kayo::rule"], "poke", "step 2 must be poke: {itf:#}");
        assert_eq!(states[2]["n"]["#bigint"], "1", "poke must run at n=1: {itf:#}");
        assert_eq!(
            states[2]["k"]["#bigint"], "50",
            "poke at n=1 must reproduce diverging k=50 (not passing k=1): {itf:#}"
        );
        let final_state = states.last().expect("final state");
        assert_eq!(final_state["k"]["#bigint"], "50", "final k must stay 50: {itf:#}");
        assert_eq!(
            itf["#meta"]["kayo"]["replay"]["actions"][0]["max_steps"], 1,
            "first resume action must record exact max_steps=1: {itf:#}"
        );
        assert_eq!(
            itf["#meta"]["kayo"]["replay"]["schema"],
            kayo_lang_verify::lang::itf_replay::REPLAY_SCHEMA_V2,
            "bounded resume ITF must use schema v2: {itf:#}"
        );
        let replayed = kayo_lang_verify::lang::itf_replay::replay_itf_trace(&core, &itf, None)
            .expect("exported intermediate-resume divergence ITF must replay cleanly");
        assert_eq!(
            replayed.steps().len(),
            states.len(),
            "replayed step count must match exported states"
        );
    }

    #[test]
    fn d0_non_history_spec_dedup_preserves_distinct_last_events_regardless_of_rule_order() {
        let mk_spec = |ra_first: bool| {
            let spec_rules = if ra_first {
                "    rule ra { x: v => v + 1 } where { requires v == 0; emit Ev::A; }\n\
                 rule rb { x: v => v + 1 } where { requires v == 0; emit Ev::B; }"
            } else {
                "    rule rb { x: v => v + 1 } where { requires v == 0; emit Ev::B; }\n\
                 rule ra { x: v => v + 1 } where { requires v == 0; emit Ev::A; }"
            };
            format!(
                r"
pub enum Ev {{ A, B }}
machine Spec emits Ev {{
    tapes {{ x: U64 }}
{spec_rules}
}}
machine Impl emits Ev {{
    tapes {{ x: U64 }}
    rule rb {{ x: v => v + 1 }} where {{ requires v == 0; emit Ev::B; }}
}}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {{
    i.last.tapes.x == s.last.tapes.x && i.last.event == s.last.event
}}
refinement EvRefines : Impl => Spec {{ map = agree; observes = {{}}; }}
test s0 {{ Spec::init({{ x: 0 }}) }}
test i0 {{ Impl::init({{ x: 0 }}) }}
"
            )
        };
        for (label, ra_first) in [("ra_first", true), ("rb_first", false)] {
            let src = mk_spec(ra_first);
            let core = kayo_dsl::lang::elaborate_spec(&src).expect("elaborate event order spec");
            let outcome = d0_frontier_search(&core, "EvRefines", FrontierConfig::default());
            assert!(
                matches!(outcome.verdict, FrontierVerdict::Explained),
                "{label}: D0 must explain Impl regardless of Spec rule order, got {:?}",
                outcome.verdict
            );
        }
    }

    #[test]
    fn d0_automatic_refusals_search_spec_automatics_and_export_refusal_itf() {
        let matching_src = r"
machine Spec {
    tapes { stage: U64, x: U64 }
    rule warm { stage: s => 1 } where { requires s == 0 && x == 0; }
    rule boom { x: v => v - 1 } where { requires stage == 1 && v == 0; }
}
machine Impl {
    tapes { stage: U64, x: U64 }
    rule boom { x: v => v - 1 } where { requires stage == 0 && v == 0; }
}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.x == s.last.tapes.x && i.last.tapes.stage == s.last.tapes.stage
}
refinement AutoRefusalRefines : Impl => Spec { map = agree; observes = {}; }
test s0 { Spec::init({ stage: 0, x: 0 }) }
test i0 { Impl::init({ stage: 0, x: 0 }) }
";
        let core = kayo_dsl::lang::elaborate_spec(matching_src).expect("elaborate auto refusal");
        let outcome = d0_frontier_search(&core, "AutoRefusalRefines", FrontierConfig::default());
        assert!(
            !matches!(outcome.verdict, FrontierVerdict::Diverged(_)),
            "matching spec automatic refusal within max_spec_steps MUST NOT diverge: {:?}",
            outcome.verdict
        );

        let diverging_src = r"
machine Spec {
    tapes { x: U64 }
    rule ok_step { x: v => v + 1 } where { requires v < 1; }
}
machine Impl {
    tapes { x: U64 }
    rule boom { x: v => v - 1 } where { requires v == 0; }
}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.x == s.last.tapes.x
}
refinement BadAutoRefusal : Impl => Spec { map = agree; observes = {}; }
test s0 { Spec::init({ x: 0 }) }
test i0 { Impl::init({ x: 0 }) }
";
        let core2 =
            kayo_dsl::lang::elaborate_spec(diverging_src).expect("elaborate bad auto refusal");
        let out2 = d0_frontier_search(&core2, "BadAutoRefusal", FrontierConfig::default());
        let FrontierVerdict::Diverged(div) = out2.verdict else {
            panic!("expected Diverged, got {:?}", out2.verdict);
        };
        let itf = export_refinement_divergence_itf(&core2, &div).expect("export auto refusal itf");
        assert_eq!(
            itf["#meta"]["kayo"]["end"]["kind"], "refused",
            "exported ITF for automatic refusal MUST record refused end, not ok: {itf:#}"
        );
        assert!(
            !div.actions.is_empty(),
            "automatic refusal divergence MUST include Resume action: {div:?}"
        );
    }

    #[test]
    fn d0_gate_evidence_lists_unexercised_impl_input_rules() {
        let src = r"
abi IncAbi {
    rule inc();
}
machine Spec : IncAbi {
    tapes { n: U64 }
    rule inc() { n: v => v + 1 } where { requires v < 2; }
}
machine Impl : IncAbi {
    tapes { n: U64 }
    rule inc() { n: v => v + 1 } where { requires v < 2; }
    rule hack() { n: _ => 77 }
}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.n == s.last.tapes.n
}
refinement ExtraRuleRefines : Impl => Spec { map = agree; observes = { inc }; }
test s0 { Spec::init({ n: 0 }) }
test i0 { Impl::init({ n: 0 }) }
";
        let core = kayo_dsl::lang::elaborate_spec(src).expect("elaborate extra rule");
        let outcome = d0_frontier_search(&core, "ExtraRuleRefines", FrontierConfig::default());
        let Ok(StageOutcome::Passed { evidence }) = outcome.gate else {
            panic!("expected Passed gate with unexercised rule note, got {:?}", outcome.gate);
        };
        assert!(
            evidence.contains("unexercised impl input rules: hack"),
            "gate evidence MUST mention unexercised input rule `hack`: {evidence}"
        );
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end post-mortem, ITF lockstep, and --debug-divergence test")]
    fn d0_divergence_captures_post_mortem_lockstep_itf_and_debug_divergence_output() {
        let src = r"
pub abi BankAbi {
    rule deposit(amt: U64);
    rule close();
}
pub machine Spec : BankAbi {
    tapes { bal: U64, open: Bool }
    rule deposit(amt: U64) {
        bal: b => U64::wrapping_add(b, amt),
    } where {
        requires open && amt > 0;
    }
    rule close() {
        open: true => false,
    }
}
pub machine BuggyImpl : BankAbi {
    tapes { bal: U64, fee: U64, open: Bool }
    rule deposit(amt: U64) {
        bal: b => U64::wrapping_add(U64::wrapping_add(b, amt), fee),
        fee: f => f,
    } where {
        requires open && amt > 0;
    }
    rule close() {
        open: true => false,
    }
}
fn agree(i: Trace<BuggyImpl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.open == s.last.tapes.open && i.last.tapes.bal == s.last.tapes.bal
}
refinement BankRefines : BuggyImpl => Spec {
    map = agree;
    observes = { deposit, close };
}
test s0 { Spec::init({ bal: 10, open: true }) }
test i0 { BuggyImpl::init({ bal: 10, fee: 1, open: true }) }
";
        let core = kayo_dsl::lang::elaborate_spec(src).expect("elaborate bank spec");
        let outcome = d0_frontier_search(&core, "BankRefines", FrontierConfig::default());
        let FrontierVerdict::Diverged(div) = outcome.verdict else {
            panic!("expected Diverged, got {:?}", outcome.verdict);
        };
        let pm = div
            .post_mortem
            .as_ref()
            .expect("post_mortem must be populated on divergence");
        assert_eq!(pm.spec_machine, "Spec");
        assert_eq!(pm.map_fn, "agree");
        assert!(
            !pm.last_good_spec_states.is_empty(),
            "last_good_spec_states must capture surviving spec frontier before divergence"
        );
        assert!(
            pm.lockstep.len() >= 2,
            "lockstep must include matching prefix and diverging step: {:?}",
            pm.lockstep
        );
        assert!(pm.lockstep[0].matched);
        assert!(!pm.lockstep.last().expect("last").matched);

        // Verify failing map conjunct #1 (`bal == bal`) was pinpointed while conjunct #0 (`open == open`) passed!
        let map_fail = pm
            .dead_spec_candidates
            .iter()
            .find_map(|c| match &c.reason {
                DeadCandidateReason::MapConjunctsFailed { conjuncts } => Some(conjuncts),
                _ => None,
            })
            .expect("dead candidate must report MapConjunctsFailed");
        assert_eq!(map_fail.len(), 2);
        assert!(map_fail[0].passed, "conjunct 0 (`open`) should pass: {map_fail:?}");
        assert!(!map_fail[1].passed, "conjunct 1 (`bal`) should fail: {map_fail:?}");

        // Verify `#meta.kayo.refinement.lockstep` is emitted into exported ITF JSON.
        let itf = export_refinement_divergence_itf(&core, &div).expect("export itf");
        let lockstep_json = &itf["#meta"]["kayo"]["refinement"]["lockstep"];
        assert!(
            lockstep_json.as_array().is_some_and(|a| a.len() >= 2),
            "exported ITF must contain `#meta.kayo.refinement.lockstep`: {itf:#}"
        );
        assert!(
            itf["#meta"]["kayo"]["refinement"]["last_good_spec_states"]
                .as_array()
                .is_some_and(|a| !a.is_empty()),
            "exported ITF must contain `last_good_spec_states`: {itf:#}"
        );

        // Verify `--debug-divergence` CLI text and JSON output.
        let (ok_text, text_out) = refine(src, &["--debug-divergence"], false);
        assert!(!ok_text, "buggy refinement must be rejected");
        assert!(
            text_out.contains("divergence post-mortem BankRefines"),
            "missing post-mortem header:\n{text_out}"
        );
        assert!(
            text_out.contains("last good spec frontier"),
            "missing last good spec frontier:\n{text_out}"
        );
        assert!(
            text_out.contains("[PASS] #0:") && text_out.contains("[FAIL] #1:"),
            "missing conjunct breakdown:\n{text_out}"
        );
        assert!(
            text_out.contains("thin-slice blame on diverging impl dims:")
                && text_out.contains("dim `bal`"),
            "missing thin-slice blame on `bal`:\n{text_out}"
        );

        let (ok_json, json_out) = refine(src, &["--debug-divergence"], true);
        assert!(!ok_json);
        let parsed: serde_json::Value = serde_json::from_str(&json_out).expect("parse json");
        assert!(
            parsed["divergence_debug"]
                .as_array()
                .is_some_and(|a| !a.is_empty()),
            "JSON report with --debug-divergence must populate `divergence_debug`: {json_out}"
        );
    }

    #[test]
    fn d0_divergence_stuck_spec_reports_why_not_rule_hint() {
        let src = r"
pub abi GateAbi { rule go(); }
pub machine Spec : GateAbi {
    tapes { ready: Bool, x: U64 }
    rule go() { x: v => v + 1 } where { requires ready && v < 10; }
}
pub machine Impl : GateAbi {
    tapes { ready: Bool, x: U64 }
    rule go() { x: v => v + 1 } where { requires v < 10; }
}
fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.tapes.ready == s.last.tapes.ready && i.last.tapes.x == s.last.tapes.x
}
refinement GateRefines : Impl => Spec { map = agree; observes = { go }; }
test s0 { Spec::init({ ready: false, x: 0 }) }
test i0 { Impl::init({ ready: false, x: 0 }) }
";
        let core = kayo_dsl::lang::elaborate_spec(src).expect("elaborate gate spec");
        let outcome = d0_frontier_search(&core, "GateRefines", FrontierConfig::default());
        let FrontierVerdict::Diverged(div) = outcome.verdict else {
            panic!("expected Diverged, got {:?}", outcome.verdict);
        };
        let pm = div.post_mortem.as_ref().expect("post_mortem");
        let why_not = pm
            .dead_spec_candidates
            .iter()
            .find_map(|c| match &c.reason {
                DeadCandidateReason::SpecStuckOrRefused {
                    why_not: Some(w), ..
                } => Some(w.as_ref()),
                _ => None,
            })
            .expect("stuck spec candidate must include why_not_rule hint");
        assert!(
            matches!(
                &why_not.verdict,
                WhyNotRuleVerdict::GuardFalse { conjunct_index: 0, .. }
            ),
            "expected GuardFalse on conjunct 0 (`ready`), got {:?}",
            why_not.verdict
        );

        let (ok, text_out) = refine(src, &["--debug-divergence"], false);
        assert!(!ok);
        assert!(
            text_out.contains("why_not Spec::go: guard conjunct #0 false"),
            "missing why_not_rule hint in --debug-divergence output:\n{text_out}"
        );
    }
}
