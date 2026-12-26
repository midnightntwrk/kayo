//! Pinned Lean 4.37 builds, `lake check` kernel audits, and `lake comparator` verification.

use crate::CliError;
use crate::adequacy_cmd::{INDUCTIVE_CEX, REACHABLE};
use kayo_dsl::lang::audit::audit_lean_package;
use kayo_dsl::lang::backend::lean::audit::{self, AuditPolicy, Mode};
use kayo_dsl::lang::backend::lean::{
    LeanBackend, MetaConfig, MetaKind, MetaVerdict, SpecRoot, emit_meta_module,
};
use kayo_dsl::lang::elaborate_project_or_path;
use kayo_lang_verify::lang::backend::lean::meta::Reachability;
use serde::Serialize;
use std::{
    path::{Path, PathBuf},
    time::Instant,
};

/// Machine property and proof package options.
#[derive(Debug, clap::Args)]
pub struct MetaArgs {
    /// Source file or kayo.toml project.
    file: PathBuf,
    /// Sealed machine or compose name.
    #[arg(long)]
    machine: String,
    /// One of determinism, invariant, confluence, noninterference.
    #[arg(long, value_parser = parse_kind)]
    kind: MetaKind,
    /// Pinned Lake package directory.
    #[arg(long)]
    out: PathBuf,
    /// Comma-separated public tapes.
    #[arg(long, value_delimiter = ',')]
    public: Vec<String>,
    /// Optional complement of the public tapes.
    #[arg(long, value_delimiter = ',')]
    secret: Vec<String>,
    /// Public Bool tape authorizing disclosure.
    #[arg(long)]
    disclosure: Option<String>,
    /// Kayo predicate over tape names. Defaults to a conserved sum from a step law.
    #[arg(long)]
    invariant: Option<String>,
    /// Kayo predicate for final states.
    #[arg(long = "final")]
    final_predicate: Option<String>,
    /// Check the generated module with Lean.
    #[arg(long)]
    build: bool,
    /// Build and audit via `lake check --json` and `leanexport`.
    #[arg(long)]
    audit: bool,
}

/// `kayo lean meta --json` report.
#[derive(Debug, Serialize)]
struct MetaReport {
    schema: &'static str,
    machine: String,
    kind: String,
    /// Generated Lean module.
    module: String,
    path: PathBuf,
    /// `proof`, `counterexample`, or `inconclusive`.
    verdict: &'static str,
    /// `reachable` or `inductive-cex` for an invariant or noninterference counterexample.
    #[serde(skip_serializing_if = "Option::is_none")]
    reachability: Option<&'static str>,
    /// Whether Lean accepted the module, when `--build` or `--audit` ran.
    #[serde(skip_serializing_if = "Option::is_none")]
    checked: Option<bool>,
}

const fn verdict_label(verdict: MetaVerdict) -> &'static str {
    match verdict {
        MetaVerdict::Proof => "proof",
        MetaVerdict::Counterexample => "counterexample",
        MetaVerdict::Inconclusive => "inconclusive",
    }
}

const fn reachability_label(reachability: Reachability) -> &'static str {
    match reachability {
        Reachability::Reached => REACHABLE,
        Reachability::Unreached => INDUCTIVE_CEX,
    }
}

fn reachability_line(reachability: Reachability) -> String {
    format!(
        "Reachability: {} ({})",
        reachability_label(reachability),
        reachability.describe()
    )
}

fn parse_kind(s: &str) -> Result<MetaKind, String> {
    match s {
        "determinism" => Ok(MetaKind::Determinism),
        "invariant" => Ok(MetaKind::InvariantProgress),
        "confluence" => Ok(MetaKind::Confluence),
        "noninterference" => Ok(MetaKind::NonInterference),
        _ => Err("expected determinism, invariant, confluence or noninterference".to_owned()),
    }
}

fn meta(args: &MetaArgs, json: bool) -> Result<bool, CliError> {
    let core = elaborate_project_or_path(&args.file)?;
    let cfg = MetaConfig {
        public_tapes: args.public.clone(),
        secret_tapes: args.secret.clone(),
        disclosure: args.disclosure.clone(),
        invariant: args.invariant.clone(),
        final_predicate: args.final_predicate.clone(),
    };
    let module = emit_meta_module(&core, &args.machine, args.kind, &cfg)?;
    let prelude = kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
        .ok_or_else(|| {
            CliError::InvalidArgument(
                "cannot locate lean/kayo-prelude (set KAYO_PRELUDE_DIR or KAYO_REPO_ROOT)".into(),
            )
        })?;
    let lakefile_path = args.out.join("lakefile.lean");
    let preserved_libs: Vec<String> = std::fs::read_to_string(&lakefile_path)
        .ok()
        .map(|s| {
            s.lines()
                .filter(|l| l.trim_start().starts_with("@[default_target] lean_lib "))
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default();
    LeanBackend::write_modular_project(&core, &args.out, &prelude)?;
    let mod_name = meta_module_name(&args.machine, args.kind, module.verdict);
    let path = args.out.join(format!("{mod_name}.lean"));
    std::fs::write(&path, &module.source)?;
    if let Ok(mut lakefile) = std::fs::read_to_string(&lakefile_path) {
        let mut changed = false;
        for line in preserved_libs
            .into_iter()
            .chain(std::iter::once(format!("@[default_target] lean_lib {mod_name}")))
        {
            if !lakefile.contains(&line) {
                lakefile.push('\n');
                lakefile.push_str(&line);
                lakefile.push('\n');
                changed = true;
            }
        }
        if changed {
            std::fs::write(&lakefile_path, lakefile)?;
        }
    }
    if !json {
        println!("Wrote {}", path.display());
        if let Some(r) = module.reachability {
            println!("{}", reachability_line(r));
        }
        if let Some(report) = verdict_report(args.kind, module.verdict) {
            eprintln!("{report}");
        }
    }
    let mode = if args.audit {
        Some(Mode::Audit { paranoid: false })
    } else {
        args.build.then_some(Mode::Build(false))
    };
    let checked = mode.map(|mode| lake_step(&args.out, mode, &AuditPolicy::default(), json).ok);
    if json {
        let report = MetaReport {
            schema: "kayo-lean-meta",
            machine: args.machine.clone(),
            kind: format!("{:?}", args.kind),
            module: mod_name,
            path,
            verdict: verdict_label(module.verdict),
            reachability: module.reachability.map(reachability_label),
            checked,
        };
        println!("{}", serde_json::to_string_pretty(&report)?);
    }
    Ok(checked != Some(false) && module.verdict == MetaVerdict::Proof)
}

struct LakeStepResult {
    ok: bool,
    wall_ms: u64,
    summary: String,
}

/// Runs one Lake step, printing its log only when `quiet` is `false`.
fn lake_step(dir: &Path, mode: Mode<'_>, policy: &AuditPolicy, quiet: bool) -> LakeStepResult {
    let start = Instant::now();
    let result = if let Mode::Audit { paranoid } = mode {
        let cache = crate::inspect_cmd::open_default_artifact_cache();
        audit_lean_package(dir, paranoid, &policy.allow_kore_lean_roots, cache.as_deref()).map(
            |(mut summary, cached)| {
                if cached {
                    summary.summary_line.push_str(" (cached verdict for unchanged inputs)");
                }
                summary
            },
        )
    } else {
        audit::run_with_policy(dir, mode, policy).map_err(|e| e.to_string())
    };
    let elapsed = start.elapsed();
    let wall_ms = u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX);
    let took = format!("Lake step took {:.3}s", elapsed.as_secs_f64());
    let (log, ok) = match result {
        Ok(summary) => (summary.summary_line, true),
        Err(e) => (e, false),
    };
    if !quiet {
        println!("{took}");
        if ok {
            println!("{log}");
        } else {
            eprintln!("{log}");
        }
    }
    LakeStepResult {
        ok,
        wall_ms,
        summary: log,
    }
}

fn meta_module_name(machine: &str, kind: MetaKind, verdict: MetaVerdict) -> String {
    format!("{machine}Meta{kind:?}{}", verdict.module_suffix())
}

/// Status line for a module that does not prove the requested property.
/// Only a proof exits zero: a counterexample refutes the property and an inconclusive
/// module leaves it open.
fn verdict_report(kind: MetaKind, verdict: MetaVerdict) -> Option<String> {
    match verdict {
        MetaVerdict::Proof => None,
        MetaVerdict::Counterexample => Some(format!(
            "{kind:?} refuted: the module states a counterexample"
        )),
        MetaVerdict::Inconclusive => Some(format!(
            "{kind:?} inconclusive: a pair of rules does not commute in one step, \
             which neither proves nor refutes the property"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_proof_is_reported_as_success_and_each_verdict_names_its_module() {
        let kind = MetaKind::Confluence;
        assert_eq!(
            meta_module_name("Bank", kind, MetaVerdict::Proof),
            "BankMetaConfluence"
        );
        assert_eq!(
            meta_module_name("Bank", kind, MetaVerdict::Counterexample),
            "BankMetaConfluenceCounterexample"
        );
        assert_eq!(
            meta_module_name("Bank", kind, MetaVerdict::Inconclusive),
            "BankMetaConfluenceInconclusive"
        );
        assert!(verdict_report(kind, MetaVerdict::Proof).is_none());
        let refuted = verdict_report(kind, MetaVerdict::Counterexample).expect("refuted");
        assert!(refuted.contains("refuted"), "{refuted}");
        let open = verdict_report(kind, MetaVerdict::Inconclusive).expect("inconclusive");
        assert!(open.contains("inconclusive") && !open.contains("refuted"), "{open}");
    }

    #[test]
    fn json_is_accepted_before_and_after_the_subcommand() {
        let tail = "prove lean meta a.kayo --machine M --kind invariant --out o";
        for (line, want) in [
            (format!("kayo {tail}"), false),
            (format!("kayo {tail} --json"), true),
            (format!("kayo --json {tail}"), true),
        ] {
            let cli = <crate::Cli as clap::Parser>::parse_from(line.split(' '));
            assert!(
                matches!(
                    cli.command,
                    crate::Command::Prove(crate::ProveCommand::Lean(LeanCommand::Meta(_)))
                ),
                "{line}"
            );
            assert_eq!(cli.json, want, "{line}");
        }
    }

    #[test]
    fn audit_axioms_long_flag_alias_is_removed() {
        assert!(
            <crate::Cli as clap::Parser>::try_parse_from([
                "kayo",
                "prove",
                "lean",
                "--audit-axioms",
                "d"
            ])
            .is_err(),
            "legacy --audit-axioms subcommand alias must not parse"
        );
    }

    #[test]
    fn audit_takes_repeated_kore_lean_roots() {
        let roots = |line: &str| {
            let cli = <crate::Cli as clap::Parser>::parse_from(line.split(' '));
            let crate::Command::Prove(crate::ProveCommand::Lean(LeanCommand::Audit {
                allow_kore_lean_roots,
                ..
            })) = cli.command
            else {
                panic!("{line}");
            };
            allow_kore_lean_roots
        };
        assert!(roots("kayo prove lean audit d").is_empty());
        assert_eq!(
            roots(
                "kayo prove lean audit d --allow-kore-lean-root Equiv --allow-kore-lean-root Link.Kore"
            ),
            ["Equiv", "Link.Kore"]
        );
    }

    #[test]
    fn a_counterexample_is_labelled_with_its_reachability() {
        let source = |test: &str| {
            format!(
                "machine Count {{\n    tapes {{ n: Int }}\n    rule inc {{ n: v => v + 1 }} where {{ requires v < 3; }}\n}}\n{test}"
            )
        };
        let run = "test t { Count::init({ n: 0 }).resume() }";
        for (test, invariant, want) in [
            (run, "n <= 1", Some(REACHABLE)),
            ("", "n <= 1", Some(INDUCTIVE_CEX)),
            (run, "n <= 3", None),
        ] {
            let core = kayo_dsl::lang::elaborate_spec(&source(test)).expect("elaborate");
            let cfg = MetaConfig {
                invariant: Some(invariant.to_owned()),
                ..MetaConfig::default()
            };
            let module = emit_meta_module(&core, "Count", MetaKind::InvariantProgress, &cfg)
                .expect("module");
            assert_eq!(
                module.reachability.map(reachability_label),
                want,
                "{test} {invariant}"
            );
            if let (Some(r), Some(label)) = (module.reachability, want) {
                let line = reachability_line(r);
                assert!(line.starts_with(&format!("Reachability: {label} (")), "{line}");
            }
        }
    }
}

/// Operations on a generated Lake package (`kayo prove lean`).
#[derive(Debug, clap::Subcommand)]
pub enum LeanCommand {
    /// Generate a determinism, invariant, confluence or noninterference proof or counterexample.
    Meta(Box<MetaArgs>),
    /// Emit typed statements and executable `KayoPlausible` checks for unresolved laws.
    Obligations {
        /// Source file or kayo.toml project.
        file: PathBuf,
        /// Directory to create or update.
        #[arg(long)]
        out: PathBuf,
    },
    /// Generate a Lake package, preserving unchanged files.
    Emit {
        /// Source file or kayo.toml project.
        file: PathBuf,
        /// Directory to create or update.
        #[arg(long)]
        out: PathBuf,
        /// Root module of the generated library. A root `R` other than `Spec` declares into the
        /// namespace `KayoSpec.R`, so packages with distinct roots can be imported together.
        #[arg(long, value_name = "MODULE_ROOT", default_value = "Spec")]
        root: String,
        /// Write only the library sources into the existing Lake package at `--out`, and import
        /// each Kayo dependency whose generated Lean package its Lake configuration requires.
        #[arg(long)]
        sources_only: bool,
    },
    /// Build the project with its pinned toolchain.
    Build {
        /// Lake project directory.
        dir: PathBuf,
        /// Report Lean profiler output for generated modules.
        #[arg(long)]
        heartbeats: bool,
    },
    /// Verify kernel proofs, axioms, and totality policy via `lake check --json` and `leanexport`.
    Audit {
        /// Lake project directory.
        dir: PathBuf,
        /// Also run all bundled external kernels (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
        #[arg(long)]
        paranoid: bool,
        /// Library root of the package whose modules may import `KoreLean` (repeatable).
        /// The specification and proof roots are refused.
        #[arg(long = "allow-kore-lean-root", value_name = "MODULE_ROOT")]
        allow_kore_lean_roots: Vec<String>,
    },
    /// Verify theorem statement preservation via `lake comparator --config <json> --json`.
    Compare {
        /// Lake project directory.
        dir: PathBuf,
        /// Path to a `comparator.json` manifest.
        #[arg(long)]
        config: PathBuf,
        /// Also run all bundled external kernels.
        #[arg(long)]
        paranoid: bool,
    },
}

pub(super) fn run(cmd: &LeanCommand, json: bool) -> Result<bool, CliError> {
    let dir = match cmd {
        LeanCommand::Meta(args) => return meta(args, json),
        LeanCommand::Obligations { file, out } => {
            let core = kayo_dsl::lang::elaborate_project_or_path(file)?;
            let report = kayo_dsl::lang::prove::prove_core_laws_with_z3(&core)?;
            let emitted = kayo_dsl::lang::backend::lean::obligations::write(&core, &report, out)?;
            if json {
                let payload = serde_json::json!({
                    "schema": "kayo-lean-obligations/1",
                    "file": file,
                    "out": out,
                    "pending_laws": emitted,
                });
                println!("{}", serde_json::to_string_pretty(&payload)?);
            } else {
                println!(
                    "Wrote {emitted} pending law(s) in {}",
                    out.display()
                );
            }
            return Ok(true);
        }
        LeanCommand::Emit {
            file,
            out,
            root,
            sources_only,
        } => {
            let root_name = root.clone();
            let root = SpecRoot::new(root)?;
            let count = if *sources_only {
                let core = elaborate_project_or_path(file)?;
                LeanBackend::write_library(&core, root, out)?
            } else {
                let prelude =
                    kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
                        .ok_or_else(|| {
                            CliError::InvalidArgument(
                                "cannot locate lean/kayo-prelude (set KAYO_PRELUDE_DIR or KAYO_REPO_ROOT)".into(),
                            )
                        })?;
                let core = elaborate_project_or_path(file)?;
                LeanBackend::write_package(&core, &root, out, &prelude)?
            };
            if json {
                let payload = serde_json::json!({
                    "schema": "kayo-lean-emit/1",
                    "file": file,
                    "out": out,
                    "root": root_name,
                    "sources_only": sources_only,
                    "changed_files": count,
                });
                println!("{}", serde_json::to_string_pretty(&payload)?);
            } else {
                println!("Wrote {count} changed files in {}", out.display());
            }
            return Ok(true);
        }
        LeanCommand::Build { dir, .. }
        | LeanCommand::Audit { dir, .. }
        | LeanCommand::Compare { dir, .. } => dir,
    };
    let mode = match cmd {
        LeanCommand::Build { heartbeats, .. } => Mode::Build(*heartbeats),
        LeanCommand::Audit { paranoid, .. } => Mode::Audit {
            paranoid: *paranoid,
        },
        LeanCommand::Compare {
            config, paranoid, ..
        } => Mode::Compare {
            config,
            paranoid: *paranoid,
        },
        _ => unreachable!(),
    };
    let policy = match cmd {
        LeanCommand::Audit {
            allow_kore_lean_roots,
            ..
        } => AuditPolicy {
            allow_kore_lean: false,
            allow_kore_lean_roots: allow_kore_lean_roots.clone(),
        },
        _ => AuditPolicy::default(),
    };
    let step = lake_step(dir, mode, &policy, json);
    if json {
        let payload = match cmd {
            LeanCommand::Build { heartbeats, .. } => serde_json::json!({
                "schema": "kayo-lean-build/1",
                "dir": dir,
                "heartbeats": heartbeats,
                "ok": step.ok,
                "wall_ms": step.wall_ms,
                "summary": step.summary,
            }),
            LeanCommand::Audit { paranoid, .. } => serde_json::json!({
                "schema": "kayo-lean-audit/1",
                "dir": dir,
                "paranoid": paranoid,
                "ok": step.ok,
                "wall_ms": step.wall_ms,
                "summary": step.summary,
            }),
            LeanCommand::Compare {
                config, paranoid, ..
            } => serde_json::json!({
                "schema": "kayo-lean-compare/1",
                "dir": dir,
                "config": config,
                "paranoid": paranoid,
                "ok": step.ok,
                "wall_ms": step.wall_ms,
                "summary": step.summary,
            }),
            _ => unreachable!(),
        };
        println!("{}", serde_json::to_string_pretty(&payload)?);
    }
    Ok(step.ok)
}
