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
use kayo_cas_core::v2::ObligationKey;
use kayo_dsl::lang::backend::lean::audit::{
    PARANOID_CHECKERS, build_v2_modules, verify_refine_challenge,
};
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
use kayo_lang_verify::lang::funnel_v2::{
    BlameTarget, DiffObservation, FailureKind, GateFailure, GateId, GateResult, OracleRow,
    OracleSource, OracleVerdict, StageOutcome, d0_diff_fuzz, d1_plausible_oracle,
};
use serde::Serialize;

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

/// Subject selection shared by `kayo refine` and `kayo sign-off`.
#[derive(Debug, Clone, Args)]
pub struct SubjectArgs {
    /// `.kayo` file, package directory, `kayo.toml`, or Lean v2 comparator JSON.
    pub path: PathBuf,
    /// Restrict the slice roots to one refinement.
    #[arg(long, conflicts_with = "law")]
    pub refinement: Option<String>,
    /// Restrict the slice roots to one standalone `law` or `law_group` by name.
    #[arg(long, conflicts_with = "refinement")]
    pub law: Option<String>,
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
    /// Secret tape or field of the implementation machine of every root refinement, checked by
    /// `Q6` in addition to `secret_tapes` of the `hillclimb.toml` beside the package.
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
    /// Search a counterexample of every frozen law with the Lean tactic `kayo_plausible` before
    /// `--comparator` or `--verify-lean` runs. A pass is evidence, not a proof.
    #[arg(long, value_name = "TRIALS", num_args = 0..=1, require_equals = true, default_missing_value = "100")]
    pub plausible_tactic: Option<std::num::NonZeroU32>,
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
        law_q1: None,
        obligation: ObligationKey::Generic,
    })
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
    let mut adequacy = run_adequacy(&package, &roots, &refinements, &ct, &source);
    for a in &mut adequacy {
        let d0 = d0_stutter(&package.core, &a.refinement, args.max_stutter);
        a.prepend(GateId::D0, &d0);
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

    /// The first enabled automatic rule, in declaration order.
    fn automatic(&self, c: &Node<'a>) -> Result<Node<'a>, EvalOutcome> {
        let stuck = EvalOutcome::Refused(STUCK_REFUSAL.to_owned());
        for r in self.machine.rules.iter().filter(|r| !is_input_rule(r)) {
            match self.call(c, &(r.name.clone(), Vec::new())) {
                Err(e) if e == stuck => {}
                other => return other,
            }
        }
        Err(stuck)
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

/// Result of searching the schedules of one abstract step.
enum Search<'a> {
    /// The `map` holds again and the observations agree after this many automatic
    /// implementation steps.
    Matched(usize, Node<'a>),
    /// The `map` holds again, but no schedule shows the abstract observations. The configuration
    /// is the first related one.
    Diverged(Node<'a>),
    /// No schedule restores the `map`.
    Unmatched,
    /// An implementation step ended without a configuration, or no schedule
    /// matched and the `map` ran out of budget on one of them.
    Ended(EvalOutcome),
}

struct Stutter<'a> {
    core: &'a PreparedProgram<'a>,
    map: &'a FnDecl,
    imp: Side<'a>,
    spec: Side<'a>,
    /// Event variants in `observes`.
    events: BTreeSet<&'a str>,
    max: usize,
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
    /// Entries of `observes` that an agreeing step shows.
    compared: BTreeSet<String>,
    refused: usize,
    schedules: BTreeMap<usize, usize>,
}

impl<'a> Stutter<'a> {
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

    /// Looks for a schedule of `first..=max` automatic steps from `imp` that relates it to `spec`
    /// and is accepted by `agrees`.
    fn search(
        &self,
        imp: &Node<'a>,
        spec: &Node<'a>,
        first: usize,
        agrees: impl Fn(&Node<'a>) -> bool,
    ) -> Search<'a> {
        let mut cur = Rc::clone(imp);
        let mut diverged = None;
        let mut undecided = None;
        for taken in 0..=self.max {
            if taken >= first {
                match self.map_outcome(&cur, spec) {
                    Some(EvalOutcome::Finished(Val::Bool(true))) => {
                        if agrees(&cur) {
                            return Search::Matched(taken, cur);
                        }
                        diverged.get_or_insert_with(|| Rc::clone(&cur));
                    }
                    Some(end @ EvalOutcome::SoundnessFault { .. }) => return Search::Ended(end),
                    Some(end @ EvalOutcome::Incomplete { .. }) => {
                        undecided.get_or_insert(end);
                    }
                    Some(EvalOutcome::Finished(_) | EvalOutcome::Refused(_)) | None => {}
                }
            }
            if taken == self.max {
                break;
            }
            match self.imp.automatic(&cur) {
                Ok(next) => cur = next,
                Err(EvalOutcome::Refused(code)) if code == STUCK_REFUSAL => break,
                Err(end @ (EvalOutcome::Incomplete { .. } | EvalOutcome::SoundnessFault { .. })) => {
                    return Search::Ended(end);
                }
                Err(_) if diverged.is_some() || undecided.is_some() => break,
                Err(end) => return Search::Ended(end),
            }
        }
        if let Some(end) = undecided {
            return Search::Ended(end);
        }
        diverged.map_or(Search::Unmatched, Search::Diverged)
    }

    /// Checks `label` from a related pair and returns the related pair after it.
    fn check(
        &self,
        run: &mut StutterRun,
        (imp, spec): &Pair<'a>,
        label: &Label,
        reachability: Reachability,
    ) -> Option<Pair<'a>> {
        let (after_spec, after_imp, name, first) = match label {
            Label::Call(call) => (
                self.spec.call(spec, call),
                self.imp.call(imp, call),
                call.0.as_str(),
                0,
            ),
            Label::Automatic => match (self.spec.automatic(spec), self.imp.automatic(imp)) {
                (Err(EvalOutcome::Refused(s)), after_imp) if s == STUCK_REFUSAL => {
                    after_imp.as_ref().ok()?;
                    (Ok(Rc::clone(spec)), Ok(Rc::clone(imp)), "stutter", 1)
                }
                (after_spec, _) => (after_spec, Ok(Rc::clone(imp)), "automatic step", 0),
            },
        };
        let returns = matches!(label, Label::Call(_))
            && [&self.spec, &self.imp]
                .iter()
                .all(|side| side.rule(name).is_some_and(returns_value));
        let seen = |related: bool, shown: Vec<Val>| {
            EvalOutcome::Finished(Val::Tuple(
                Box::new(Val::Bool(related)),
                Box::new(Val::List(shown.into())),
            ))
        };
        let shown_by_imp =
            |c: &Reached<'_>| self.imp.observed(c, imp.config.script.len(), returns, &self.events);
        let mut next = None;
        let mut shown_events = Vec::new();
        let (want, have) = match (after_spec, after_imp) {
            (Ok(s), Ok(i)) => {
                let shown = self
                    .spec
                    .observed(&s, spec.config.script.len(), returns, &self.events);
                shown_events = self
                    .spec
                    .observed(&s, spec.config.script.len(), false, &self.events)
                    .into_iter()
                    .filter_map(|event| Some(event.variant_path()?.1.to_owned()))
                    .filter(|variant| self.spec.rule(variant).is_none())
                    .collect();
                let have = match self.search(&i, &s, first, |c| shown_by_imp(c) == shown) {
                    Search::Matched(taken, i) => {
                        *run.schedules.entry(taken).or_default() += 1;
                        let have = seen(true, shown_by_imp(&i));
                        next = Some((i, s));
                        have
                    }
                    Search::Diverged(i) => seen(true, shown_by_imp(&i)),
                    Search::Unmatched => seen(false, shown_by_imp(&i)),
                    Search::Ended(end) => end,
                };
                (seen(true, shown), have)
            }
            (Err(s), Ok(i)) => {
                let have = match label {
                    Label::Automatic => self.ending(&i),
                    Label::Call(_) => seen(true, Vec::new()),
                };
                (s, have)
            }
            (Ok(_), Err(i)) => (seen(true, Vec::new()), i),
            (Err(s), Err(i)) => (s, i),
        };
        if want == have && matches!(want, EvalOutcome::Refused(_)) {
            run.refused += 1;
            return None;
        }
        if want == have && matches!(want, EvalOutcome::Finished(_)) {
            if matches!(label, Label::Call(_)) {
                run.compared.insert(name.to_owned());
            }
            run.compared.extend(shown_events);
        }
        let case = format!("#{} `{name}`", run.observations.len());
        run.failures.insert(
            case.clone(),
            (
                reachability,
                format!(
                    "`{name}` from {} related by `{}` to {}: abstract outcome {want:?}, implementation outcome {have:?}",
                    self.imp.show(imp),
                    self.map.name,
                    self.spec.show(spec)
                ),
            ),
        );
        run.observations.push(DiffObservation {
            case,
            spec: want.to_kayo_run(&mut run.interner),
            impl_legs: BTreeMap::from([(
                "CoreEval".to_owned(),
                have.to_kayo_run(&mut run.interner),
            )]),
        });
        next.filter(|_| want == have)
    }

    /// Outcome that ends the automatic steps of `imp` within the bound.
    fn ending(&self, imp: &Node<'a>) -> EvalOutcome {
        let mut cur = Rc::clone(imp);
        for _ in 0..=self.max {
            match self.imp.automatic(&cur) {
                Ok(next) => cur = next,
                Err(end) => return end,
            }
        }
        EvalOutcome::Finished(Val::Unit)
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

    /// Related pairs of the starts of two sets of runs.
    fn related_starts(&self, imp_runs: &[Config], spec_runs: &[Config]) -> Frontier<'a> {
        let spec_starts = self.spec.starts(spec_runs);
        let mut out = Frontier::default();
        for imp in self.imp.starts(imp_runs) {
            for spec in &spec_starts {
                if self.related(&imp, spec) {
                    out.push((Rc::clone(&imp), Rc::clone(spec)));
                }
            }
        }
        out
    }

    /// Related start pairs that no run from a test is known to reach. A specification
    /// configuration also takes the values of the implementation tapes of the same name and type.
    /// The initial typestates of the implementation take turns, so each gets a share of the cap.
    fn sampled_pairs(&self, types: &TypeGen<'_>) -> Vec<Pair<'a>> {
        let spec_rows = self.spec.sampled(types);
        let mut by_start: Vec<VecDeque<Pair<'a>>> = Vec::new();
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
                out.extend(
                    nearest
                        .into_iter()
                        .chain(farthest)
                        .map(|spec| (Rc::clone(&imp), spec)),
                );
            }
            by_start.push(out);
        }
        take_turns(by_start, MAX_PAIRS)
    }
}

/// Related pairs to check, by the typestates of both sides.
#[derive(Default)]
struct Frontier<'a>(BTreeMap<[String; 2], Waiting<'a>>);

/// An implementation and a specification configuration.
type Pair<'a> = (Node<'a>, Node<'a>);

/// Pairs of one combination of typestates, with the number taken so far.
#[derive(Default)]
struct Waiting<'a> {
    taken: usize,
    pairs: VecDeque<Pair<'a>>,
}

impl<'a> Frontier<'a> {
    fn push(&mut self, pair: Pair<'a>) {
        let key = [pair.0.typestate(), pair.1.typestate()];
        self.0.entry(key).or_default().pairs.push_back(pair);
    }

    /// The oldest pair of the typestates with the fewest pairs taken.
    fn pop(&mut self) -> Option<Pair<'a>> {
        let next = self
            .0
            .values_mut()
            .filter(|w| !w.pairs.is_empty())
            .min_by_key(|w| w.taken)?;
        next.taken += 1;
        next.pairs.pop_front()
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

/// `D0` of `refinement`: every abstract step from a pair of configurations related by the
/// refinement `map` is matched by `0..=max` automatic implementation steps (after the
/// implementation's own call, for a callable rule).
///
/// Pairs reached from the package's tests are checked before sampled ones, so a counterexample is
/// `reachable` when a run shows it. An `inductive-cex` starts from a sampled pair that the `map`
/// relates: the `map` admits a pair it does not preserve, so it is blamed.
fn d0_stutter(core: &CoreProgram, refinement: &str, max: usize) -> GateResult {
    let has_crash = core
        .refinements
        .iter()
        .find(|r| r.name == refinement)
        .is_some_and(|r| r.crash.is_some());
    match d0_stutter_crash_free(core, refinement, max) {
        Err(failure) => Err(failure),
        Ok(StageOutcome::Passed { evidence }) if has_crash => Err(GateFailure::inconclusive(
            GateId::D0,
            format!(
                "refinement `{refinement}` declares a `crash` clause, which stutter D0 does not check (crash-free check passed: {evidence}); run `kayo fuzz --crash-dst`"
            ),
        )),
        Ok(StageOutcome::Skipped { reason }) if has_crash => Err(GateFailure::inconclusive(
            GateId::D0,
            format!(
                "refinement `{refinement}` declares a `crash` clause, which stutter D0 does not check ({reason}); run `kayo fuzz --crash-dst`"
            ),
        )),
        ok => ok,
    }
}

fn d0_stutter_crash_free(core: &CoreProgram, refinement: &str, max: usize) -> GateResult {
    let skipped = |reason: String| Ok(StageOutcome::Skipped { reason });
    let fail = |detail: String| GateFailure::new(GateId::D0, BlameTarget::Toolchain, detail);
    let Some(r) = core.refinements.iter().find(|r| r.name == refinement) else {
        return Err(fail(format!("refinement `{refinement}` is not declared")));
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
    let programs = |m| {
        callable_programs(core, m)
            .map_err(|e| fail(format!("D0 probe program does not seal: {e}")))
    };
    let (imp_programs, spec_programs) = (programs(imp)?, programs(spec)?);
    let imp_programs: Vec<_> = imp_programs.iter().map(PreparedProgram::new).collect();
    let spec_programs: Vec<_> = spec_programs.iter().map(PreparedProgram::new).collect();
    let faults = FaultCell::default();
    let imp_side = Side {
        machine: imp,
        programs: &imp_programs,
        faults: &faults,
    };
    let spec_side = Side {
        machine: spec,
        programs: &spec_programs,
        faults: &faults,
    };
    let prepared = PreparedProgram::new(core);
    let events = imp_side
        .event_variants(core)
        .into_iter()
        .chain(spec_side.event_variants(core))
        .filter(|v| r.observes.iter().any(|o| o == v))
        .collect();
    let stutter = Stutter {
        core: &prepared,
        map,
        imp: imp_side,
        spec: spec_side,
        events,
        max,
    };
    let types = TypeGen::new(core);
    let runs = |machine| test_runs(&prepared, machine).map_err(|reason| d0_fault(&reason));
    let (imp_runs, spec_runs) = (runs(imp)?, runs(spec)?);
    let tested: Vec<Call> = imp_runs
        .iter()
        .chain(&spec_runs)
        .flat_map(|c| c.script.iter().cloned())
        .collect();
    let (labels, unmatched) = stutter.labels(&r.observes, &types, &tested);
    let mut reached = stutter.related_starts(&imp_runs, &spec_runs);
    let mut run = StutterRun {
        unmatched,
        ..StutterRun::default()
    };
    run_stutter_exploration(&stutter, &types, &labels, &mut reached, &mut run);
    faults.reject()?;
    for name in &r.observes {
        let quoted = format!("`{name}`");
        if !run.compared.contains(name) && !run.unmatched.iter().any(|u| u.contains(&quoted)) {
            run.unmatched
                .push(format!("no step of {quoted} was compared"));
        }
    }
    grade_stutter(&run, max)
}

fn run_stutter_exploration<'a>(
    stutter: &Stutter<'a>,
    types: &TypeGen<'_>,
    labels: &[Label],
    reached: &mut Frontier<'a>,
    run: &mut StutterRun,
) {
    let faults = stutter.imp.faults;
    let mut seen = BTreeSet::new();
    while run.pairs[0] < MAX_PAIRS && !faults.is_set() {
        let Some(pair) = reached.pop() else {
            break;
        };
        let ends = [pair.0.steps.last(), pair.1.steps.last()];
        if !seen.insert(format!("{ends:?}")) {
            continue;
        }
        run.pairs[0] += 1;
        for label in labels {
            if let Some(next) = stutter.check(run, &pair, label, Reachability::Reached) {
                reached.push(next);
            }
        }
    }
    if faults.is_set() {
        return;
    }
    for pair in stutter.sampled_pairs(types) {
        if faults.is_set() {
            return;
        }
        run.pairs[1] += 1;
        for label in labels {
            stutter.check(run, &pair, label, Reachability::Unreached);
        }
    }
}

/// [`d0_diff_fuzz`] of the observations, with the reachability of the counterexample.
fn grade_stutter(run: &StutterRun, max: usize) -> GateResult {
    let [reached, sampled] = run.pairs;
    let probes = format!(
        "{reached} reached and {sampled} sampled related pair(s), {} agreeing refusal(s)",
        run.refused
    );
    match d0_diff_fuzz(&run.observations) {
        Ok(StageOutcome::Passed { evidence }) if !run.unmatched.is_empty() => {
            Err(GateFailure::inconclusive(
                GateId::D0,
                format!(
                    "`observes` is not compared in full: {}; {evidence}; {probes}",
                    run.unmatched.join("; ")
                ),
            ))
        }
        Ok(StageOutcome::Passed { evidence }) => {
            let schedules: Vec<String> = run
                .schedules
                .iter()
                .map(|(taken, n)| format!("{taken}:{n}"))
                .collect();
            Ok(StageOutcome::Passed {
                evidence: format!(
                    "{evidence}; {probes}; steps per stutter count {{{}}} of at most {max}",
                    schedules.join(", ")
                ),
            })
        }
        Ok(skipped @ StageOutcome::Skipped { .. }) => Ok(skipped),
        Err(mut f) if f.kind == FailureKind::Inconclusive => {
            f.detail = format!("{}; {probes}", f.detail);
            if !run.unmatched.is_empty() {
                f.detail = format!("{}; not compared: {}", f.detail, run.unmatched.join("; "));
            }
            Err(f)
        }
        Err(f) => {
            let Some((reachability, witness)) =
                f.witness.as_ref().and_then(|case| run.failures.get(case))
            else {
                return Err(f);
            };
            let (label, blame) = match reachability {
                Reachability::Reached => (REACHABLE, BlameTarget::ImplCode),
                Reachability::Unreached => (INDUCTIVE_CEX, BlameTarget::RefinementMap),
            };
            Err(GateFailure::new(
                GateId::D0,
                blame,
                format!(
                    "{label}: an abstract step has no matching schedule of 0..={max} automatic implementation steps ({})",
                    reachability.describe()
                ),
            )
            .with_witness(witness.clone()))
        }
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
) -> &'static str {
    let gate = subject.comparator.as_deref();
    let adequacy = &subject.adequacy;
    if gate.is_some_and(|r| r.status == RECEIPT_STATUS) {
        RECEIPT_STATUS
    } else if gate.is_some_and(|r| !r.accepted)
        || lean.is_some_and(|v| !v.accepted)
        || adequacy.iter().any(|a| a.contract_violation)
    {
        "rejected"
    } else if plausible.is_some_and(|p| p.status != "passed")
        || adequacy.iter().any(|a| a.undecided().next().is_some())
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
    if args.subject.refinement.is_none()
        && args.subject.law.is_none()
        && let Some(package) = &report.package
    {
        record(&refine_receipt(args, &package.world1_digest, &report));
    }
    Ok(report)
}

fn evaluate_report(args: &RefineArgs) -> Result<RefineReport, CliError> {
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
        });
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
    let verdict = verdict_of(
        &subject,
        lean_verify,
        plausible.as_ref().map(|(_, view)| view),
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
    let mut undecided: VecDeque<String> = report
        .plausible
        .iter()
        .filter(|p| p.status == "inconclusive")
        .map(|p| format!("kayo_plausible: {}", p.detail))
        .collect();
    if report.verdict == "elaborated" {
        undecided.push_back(
            "no Lean check ran; pass --comparator, or --emit-lean <dir> --verify-lean".to_owned(),
        );
    }
    let failed_gates = adequacy.len();
    let findings = plausible.len() + comparator.len() + lean.len() + failed_gates;
    let status = match report.verdict {
        "accepted" => kayo_dsl::lang::campaign::CampaignStatus::Clean,
        "rejected" => kayo_dsl::lang::campaign::CampaignStatus::Findings {
            count: findings.max(1),
        },
        _ => kayo_dsl::lang::campaign::CampaignStatus::Inconclusive,
    };
    let findings_preview = take_turns(vec![plausible, comparator, lean, adequacy, undecided], 5);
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
    fn refine_law_flag_slices_single_law_and_skips_campaign_receipt() {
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
        assert!(!recorded, "single-law slice must not record a whole-package receipt");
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
    fn refine_receipt_needs_the_whole_package() {
        let (_, receipts, digest) = refine_receipts(&negated(""), &[]);
        assert_eq!(receipts.len(), 1);
        assert_eq!(
            normalize_world1_digest(&receipts[0].spec_world1_digest),
            normalize_world1_digest(&digest)
        );
        let (_, receipts, _) =
            refine_receipts(&negated(""), &["--refinement", "NegRefinesBase"]);
        assert!(receipts.is_empty(), "{receipts:?}");
    }

    #[test]
    fn refine_receipt_is_clean_only_after_a_lean_verdict() {
        let (mut report, receipts, digest) = refine_receipts(&negated(""), &[]);
        assert_eq!(report.verdict, "elaborated");
        assert_eq!(receipts[0].status, CampaignStatus::Inconclusive);
        assert!(
            receipts[0].findings_preview[0].contains("--verify-lean"),
            "{receipts:?}"
        );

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
    rule total() -> Int {{ y: n }} where {{ 0 - n }}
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
}
