//! `kayo kore` KORE-in-K corpus maintenance verbs (`transform`, `census`, `corpus-boundary`,
//! `coherence`, `rulings`, `expect`) delegating to `kayo-kore-corpus`.

#[cfg(feature = "legacy-kore-k")]
use std::path::Path;
use std::path::PathBuf;

use clap::Args;
#[cfg(feature = "legacy-kore-k")]
use kayo_kore_corpus::commands::{
    BoundaryCommandOptions, CoherenceCommandOptions, ExpectCommandOptions, RulingsCommandOptions,
};

use crate::CliError;

/// Command-line arguments for `kayo kore transform`.
#[derive(Debug, Args)]
pub struct TransformArgs {
    /// Path to the textual `.kore` definition file.
    pub file: PathBuf,
    /// Transform to apply (`reprint`, `alpha-rename`, `reorder-sentences`, ..., or `all`).
    #[arg(long, default_value = "all")]
    pub transform: String,
    /// Deterministic seed controlling transform choices.
    #[arg(long, default_value_t = 0)]
    pub seed: u64,
}

/// Command-line arguments for `kayo kore census`.
#[derive(Debug, Args)]
pub struct CensusArgs {
    /// Path to a textual `.kore` definition file or corpus directory.
    pub file: PathBuf,
    /// Optional path to a start `.kore` pattern file (single-file mode only).
    #[arg(long)]
    pub start: Option<PathBuf>,
    /// Optional main module name override for boundary repair extraction.
    #[arg(long)]
    pub main_module: Option<String>,
}

/// Command-line arguments for `kayo kore corpus-boundary`.
#[derive(Debug, Args)]
pub struct CorpusBoundaryArgs {
    /// Root directory of the KORE semantics corpus.
    pub corpus_root: PathBuf,
    /// Optional content-addressed cache directory for per-program boundary evaluations.
    #[arg(long)]
    pub cas_dir: Option<PathBuf>,
    /// Optional output path to write the computed boundary snapshot (JSON, or TOML if `.toml`).
    #[arg(long)]
    pub write_snapshot: Option<PathBuf>,
    /// Optional previous boundary snapshot path (JSON or TOML) to diff against.
    #[arg(long)]
    pub diff_against: Option<PathBuf>,
    /// Text entry directory name under `texts/` excluded from boundary indexing (repeatable).
    #[arg(long = "exclude-text")]
    pub exclude_texts: Vec<String>,
    /// Ticket identifier marking an inadmissible reading block to skip.
    #[arg(long, default_value = "unsupported:readings-inadmissible")]
    pub inadmissible_ticket: String,
    /// Exclude committed `cases/` programs from the derived boundary snapshot.
    #[arg(long)]
    pub no_cases: bool,
    /// Exit non-zero when `--diff-against` detects any verdict, owed, or ruled change.
    #[arg(long)]
    pub fail_on_change: bool,
}

/// Command-line arguments for `kayo kore coherence`.
#[derive(Debug, Args)]
pub struct CoherenceArgs {
    /// Root directory of the corpus containing `(native/)controls/*` and/or `malformed/*`.
    pub corpus_root: PathBuf,
    /// Optional policy file (`.toml` or `.json`) providing a coherence policy.
    #[arg(long)]
    pub policy: Option<PathBuf>,
    /// Optional explicit path to `READINGS.toml` (auto-detected when omitted).
    #[arg(long)]
    pub readings: Option<PathBuf>,
    /// Ruling ID required on every `refused` end when `module_absent = true`.
    #[arg(long)]
    pub module_absent_id: Option<String>,
    /// Exact entry string required in `undetermined = { entry = "..." }`.
    #[arg(long)]
    pub undetermined_id: Option<String>,
    /// Ticket name required in `unsupported = "..."` when readings are inadmissible.
    #[arg(long)]
    pub inadmissible_ticket: Option<String>,
    /// Ruling ID for unfixed constructor value counts.
    #[arg(long)]
    pub ctor_functional_id: Option<String>,
    /// Ruling ID for the `functional` attribute on counted symbols.
    #[arg(long)]
    pub functional_attr_id: Option<String>,
    /// Ruling ID for the `injective` attribute on counted symbols.
    #[arg(long)]
    pub injective_attr_id: Option<String>,
    /// Ruling ID for an applied rewrite rule blocking on an undefined right-hand side.
    #[arg(long)]
    pub applied_rule_blocks_id: Option<String>,
    /// Control ID exempt from counted-symbol openness failures (`ID` or `ID=REASON`, repeatable).
    #[arg(long = "exempt-control", value_name = "ID[=REASON]")]
    pub exempt_controls: Vec<String>,
    /// Decided naming-only parameter mapping (`PARAM=READING`, repeatable).
    #[arg(long = "unnamed-naming-parameter", value_name = "PARAM=READING")]
    pub unnamed_naming_parameters: Vec<String>,
    /// Require naming-only held-start controls to use open IDs rather than exact strict plus `[default_end]`.
    #[arg(long)]
    pub naming_parts: bool,
    /// Treat written one-value stated-fact axioms as not fixing a symbol's value count.
    #[arg(long)]
    pub no_written_fixes: bool,
    /// Maximum number of IDs permitted in a no-model evidence record.
    #[arg(long)]
    pub max_no_model_evidence_ids: Option<usize>,
}

/// Command-line arguments for `kayo kore rulings`.
#[derive(Debug, Args)]
pub struct RulingsArgs {
    /// Root directory of the ruling catalogue corpus (`cases/`, `texts/`, etc.).
    pub corpus_root: PathBuf,
    /// Citation prefix used by the catalogue and citing artefacts.
    #[arg(long, default_value = "kk:")]
    pub citation_prefix: String,
    /// Directory of `.k` source files to scan for ruling citations (auto-detected when omitted).
    #[arg(long)]
    pub spec_dir: Option<PathBuf>,
    /// Entry `.k` specification file compiled on the fly to verify rule labels in `DEFAULTS.toml` / `STAMPS.toml`.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Main semantic module name paired with `--spec` (or used to qualify bare compiled rule labels).
    #[arg(long)]
    pub main_module: Option<String>,
    /// Optional syntax module name paired with `--spec`.
    #[arg(long)]
    pub syntax_module: Option<String>,
    /// Additional include directories searched for `requires` directives when compiling `--spec` (repeatable).
    #[arg(short = 'I', long = "include")]
    pub include_dirs: Vec<PathBuf>,
    /// Pre-compiled textual `.kore` definition file used to verify rule labels without recompiling `--spec`.
    #[arg(long)]
    pub definition: Option<PathBuf>,
    /// Optional path to `open-points.toml` (auto-detected at `<corpus-root>/open-points.toml` if present).
    #[arg(long)]
    pub open_points: Option<PathBuf>,
    /// Optional path to a flow manifest (`FLOW.toml` / `kayo.toml`) for waiver checks (repeatable).
    #[arg(long = "flow")]
    pub flow_files: Vec<PathBuf>,
    /// Optional path to `MUTATIONS.toml` (auto-detected when omitted).
    #[arg(long)]
    pub mutations: Option<PathBuf>,
    /// Optional path to `PREMISES.toml` (auto-detected when omitted).
    #[arg(long)]
    pub premises: Option<PathBuf>,
    /// Optional path to `DEFAULTS.toml` (auto-detected when omitted).
    #[arg(long)]
    pub defaults: Option<PathBuf>,
    /// Optional path to `STAMPS.toml` (auto-detected when omitted).
    #[arg(long)]
    pub stamps: Option<PathBuf>,
    /// Optional expected `decided_by` authority string for default tables.
    #[arg(long)]
    pub expected_decided_by: Option<String>,
    /// Optional repository root used to verify source-code stamp paths and items.
    #[arg(long)]
    pub repo_root: Option<PathBuf>,
    /// Optional output path to write the current ruling digest snapshot JSON.
    #[arg(long)]
    pub write_digests: Option<PathBuf>,
    /// Optional previous ruling digest snapshot JSON to diff for stale citing artefacts.
    #[arg(long)]
    pub diff_digests: Option<PathBuf>,
    /// Fail with a non-zero exit code when stale evidence or stale stamps are detected.
    #[arg(long)]
    pub fail_on_stale: bool,
}

/// Command-line arguments for `kayo kore expect`.
#[derive(Debug, Args)]
pub struct ExpectArgs {
    /// Control directory, `controls/` directory, corpus root, or `end.toml` / `kore-k*.toml` file.
    pub path: PathBuf,
    /// Check mode: report any file whose regeneration would change it without modifying disk,
    /// and exit non-zero if any file is out of date.
    #[arg(long)]
    pub check: bool,
    /// Also create missing `kore-k*.toml` files when scanning a `controls/` or corpus root directory.
    #[arg(long)]
    pub create_missing: bool,
}

#[cfg(feature = "legacy-kore-k")]
fn corpus_err(err: kayo_kore_corpus::CorpusCommandError) -> CliError {
    CliError::Corpus(Box::new(err))
}

#[cfg(not(feature = "legacy-kore-k"))]
fn legacy_kore_k_required(verb: &str) -> CliError {
    CliError::InvalidArgument(format!(
        "`kayo kore {verb}` requires building kayo-cli with `--features legacy-kore-k`"
    ))
}

/// Executes `kayo kore transform`.
///
/// # Errors
/// Returns [`CliError`] when `legacy-kore-k` is disabled or on I/O, parse, transform, or JSON
/// serialization failures.
#[cfg(feature = "legacy-kore-k")]
pub fn run_transform(args: &TransformArgs, json_output: bool) -> Result<(bool, String), CliError> {
    kayo_kore_corpus::commands::run_kore_transform(
        &args.file,
        &args.transform,
        args.seed,
        json_output,
    )
    .map(|out| (true, out))
    .map_err(corpus_err)
}

/// Executes `kayo kore transform`.
///
/// # Errors
/// Always returns [`CliError::InvalidArgument`] when built without `--features legacy-kore-k`.
#[cfg(not(feature = "legacy-kore-k"))]
pub fn run_transform(_args: &TransformArgs, _json_output: bool) -> Result<(bool, String), CliError> {
    Err(legacy_kore_k_required("transform"))
}

/// Executes `kayo kore census`.
///
/// # Errors
/// Returns [`CliError`] when `legacy-kore-k` is disabled or on I/O, KORE parsing, or JSON
/// serialization failures.
#[cfg(feature = "legacy-kore-k")]
pub fn run_census(args: &CensusArgs, json_output: bool) -> Result<(bool, String), CliError> {
    census(&args.file, args.start.as_deref(), args.main_module.as_deref(), json_output)
        .map(|out| (true, out))
}

/// Executes `kayo kore census`.
///
/// # Errors
/// Always returns [`CliError::InvalidArgument`] when built without `--features legacy-kore-k`.
#[cfg(not(feature = "legacy-kore-k"))]
pub fn run_census(_args: &CensusArgs, _json_output: bool) -> Result<(bool, String), CliError> {
    Err(legacy_kore_k_required("census"))
}

#[cfg(feature = "legacy-kore-k")]
fn census(
    file: &Path,
    start: Option<&Path>,
    main_module: Option<&str>,
    json_output: bool,
) -> Result<String, CliError> {
    kayo_kore_corpus::commands::run_kore_census(file, start, main_module, json_output)
        .map_err(corpus_err)
}

/// Executes `kayo kore corpus-boundary`.
///
/// # Errors
/// Returns [`CliError`] when `legacy-kore-k` is disabled or on I/O, TOML/JSON decoding, or
/// boundary computation failures.
#[cfg(feature = "legacy-kore-k")]
pub fn run_corpus_boundary(
    args: &CorpusBoundaryArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let opts = BoundaryCommandOptions {
        corpus_root: args.corpus_root.clone(),
        cas_dir: args.cas_dir.clone(),
        write_snapshot: args.write_snapshot.clone(),
        diff_against: args.diff_against.clone(),
        exclude_texts: args.exclude_texts.clone(),
        inadmissible_ticket: args.inadmissible_ticket.clone(),
        no_cases: args.no_cases,
        fail_on_change: args.fail_on_change,
    };
    kayo_kore_corpus::commands::run_boundary(&opts, json_output).map_err(corpus_err)
}

/// Executes `kayo kore corpus-boundary`.
///
/// # Errors
/// Always returns [`CliError::InvalidArgument`] when built without `--features legacy-kore-k`.
#[cfg(not(feature = "legacy-kore-k"))]
pub fn run_corpus_boundary(
    _args: &CorpusBoundaryArgs,
    _json_output: bool,
) -> Result<(bool, String), CliError> {
    Err(legacy_kore_k_required("corpus-boundary"))
}

/// Executes `kayo kore coherence`.
///
/// # Errors
/// Returns [`CliError`] when `legacy-kore-k` is disabled or on I/O, policy parsing, or coherence
/// evaluation failures.
#[cfg(feature = "legacy-kore-k")]
pub fn run_coherence(args: &CoherenceArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let opts = CoherenceCommandOptions {
        corpus_root: args.corpus_root.clone(),
        policy: args.policy.clone(),
        readings: args.readings.clone(),
        module_absent_id: args.module_absent_id.clone(),
        undetermined_id: args.undetermined_id.clone(),
        inadmissible_ticket: args.inadmissible_ticket.clone(),
        ctor_functional_id: args.ctor_functional_id.clone(),
        functional_attr_id: args.functional_attr_id.clone(),
        injective_attr_id: args.injective_attr_id.clone(),
        applied_rule_blocks_id: args.applied_rule_blocks_id.clone(),
        exempt_controls: args.exempt_controls.clone(),
        unnamed_naming_parameters: args.unnamed_naming_parameters.clone(),
        naming_parts: args.naming_parts,
        no_written_fixes: args.no_written_fixes,
        max_no_model_evidence_ids: args.max_no_model_evidence_ids,
    };
    kayo_kore_corpus::commands::run_coherence(&opts, json_output).map_err(corpus_err)
}

/// Executes `kayo kore coherence`.
///
/// # Errors
/// Always returns [`CliError::InvalidArgument`] when built without `--features legacy-kore-k`.
#[cfg(not(feature = "legacy-kore-k"))]
pub fn run_coherence(_args: &CoherenceArgs, _json_output: bool) -> Result<(bool, String), CliError> {
    Err(legacy_kore_k_required("coherence"))
}

/// Executes `kayo kore rulings`.
///
/// # Errors
/// Returns [`CliError`] when `legacy-kore-k` is disabled or on I/O, JSON/TOML decode, or ruling
/// index failures.
#[cfg(feature = "legacy-kore-k")]
pub fn run_rulings(args: &RulingsArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let opts = RulingsCommandOptions {
        corpus_root: args.corpus_root.clone(),
        citation_prefix: args.citation_prefix.clone(),
        spec_dir: args.spec_dir.clone(),
        spec: args.spec.clone(),
        main_module: args.main_module.clone(),
        syntax_module: args.syntax_module.clone(),
        include_dirs: args.include_dirs.clone(),
        definition: args.definition.clone(),
        open_points: args.open_points.clone(),
        flow_files: args.flow_files.clone(),
        mutations: args.mutations.clone(),
        premises: args.premises.clone(),
        defaults: args.defaults.clone(),
        stamps: args.stamps.clone(),
        expected_decided_by: args.expected_decided_by.clone(),
        repo_root: args.repo_root.clone(),
        write_digests: args.write_digests.clone(),
        diff_digests: args.diff_digests.clone(),
        fail_on_stale: args.fail_on_stale,
    };
    kayo_kore_corpus::commands::run_rulings(&opts, json_output).map_err(corpus_err)
}

/// Executes `kayo kore rulings`.
///
/// # Errors
/// Always returns [`CliError::InvalidArgument`] when built without `--features legacy-kore-k`.
#[cfg(not(feature = "legacy-kore-k"))]
pub fn run_rulings(_args: &RulingsArgs, _json_output: bool) -> Result<(bool, String), CliError> {
    Err(legacy_kore_k_required("rulings"))
}

/// Executes `kayo kore expect`.
///
/// # Errors
/// Returns [`CliError`] when `legacy-kore-k` is disabled or on I/O, TOML, KORE derivation, or
/// serialization failures.
#[cfg(feature = "legacy-kore-k")]
pub fn run_expect(args: &ExpectArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let opts = ExpectCommandOptions {
        path: args.path.clone(),
        check: args.check,
        create_missing: args.create_missing,
    };
    kayo_kore_corpus::commands::run_expect(&opts, json_output).map_err(corpus_err)
}

/// Executes `kayo kore expect`.
///
/// # Errors
/// Always returns [`CliError::InvalidArgument`] when built without `--features legacy-kore-k`.
#[cfg(not(feature = "legacy-kore-k"))]
pub fn run_expect(_args: &ExpectArgs, _json_output: bool) -> Result<(bool, String), CliError> {
    Err(legacy_kore_k_required("expect"))
}

#[cfg(all(test, feature = "legacy-kore-k"))]
mod tests {
    use std::fs;
    use std::path::Path;

    use clap::Parser;
    use serde_json::Value as JsonValue;
    use tempfile::TempDir;

    use crate::{Cli, Command, KoreAction, dispatch_kore};

    use super::{
        CoherenceArgs, CorpusBoundaryArgs, ExpectArgs, RulingsArgs, TransformArgs, census,
        run_coherence, run_corpus_boundary, run_expect, run_rulings, run_transform,
    };

    const SAMPLE_KORE_DEF: &str = r"[]
module MAIN
  sort SortS{} []
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol op{}(SortS{}, SortS{}) : SortS{} [assoc{}(), comm{}(), function{}()]
  axiom{} \rewrites{SortS{}}(op{}(X:SortS{}, Y:SortS{}), X:SortS{}) []
endmodule []
";

    fn write_file(path: &Path, content: &str) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(path, content).expect("write test file");
    }

    fn kore_action(argv: &[&str]) -> (bool, KoreAction) {
        let mut full = vec!["kayo"];
        full.extend_from_slice(argv);
        let cli = Cli::try_parse_from(full).expect("kayo kore parses");
        match cli.command {
            Command::Kore(kore) => (cli.json, kore.action),
            other => panic!("expected Command::Kore, got {other:?}"),
        }
    }

    fn boundary_args(argv: &[&str]) -> Box<CorpusBoundaryArgs> {
        match kore_action(argv).1 {
            KoreAction::CorpusBoundary(parsed) => parsed,
            other => panic!("expected corpus-boundary, got {other:?}"),
        }
    }

    fn coherence_args(argv: &[&str]) -> Box<CoherenceArgs> {
        match kore_action(argv).1 {
            KoreAction::Coherence(parsed) => parsed,
            other => panic!("expected coherence, got {other:?}"),
        }
    }

    fn rulings_args(argv: &[&str]) -> Box<RulingsArgs> {
        match kore_action(argv).1 {
            KoreAction::Rulings(parsed) => parsed,
            other => panic!("expected rulings, got {other:?}"),
        }
    }

    fn expect_args(path: &Path, check: bool) -> ExpectArgs {
        ExpectArgs {
            path: path.to_path_buf(),
            check,
            create_missing: false,
        }
    }

    #[test]
    fn cli_parses_transform_boundary_coherence_and_rulings() {
        let (json, transform) = kore_action(&[
            "--json",
            "kore",
            "transform",
            "sample.kore",
            "--transform",
            "reorder-ac",
            "--seed",
            "7",
        ]);
        assert!(json);
        assert!(matches!(
            transform,
            KoreAction::Transform(ref args) if args.transform == "reorder-ac" && args.seed == 7
        ));

        let boundary = boundary_args(&[
            "kore",
            "corpus-boundary",
            "/tmp/corpus",
            "--cas-dir",
            "/tmp/cas",
            "--write-snapshot",
            "/tmp/snap.json",
            "--diff-against",
            "/tmp/prev.json",
            "--exclude-text",
            "alpha",
            "--exclude-text",
            "beta",
            "--no-cases",
            "--fail-on-change",
        ]);
        assert_eq!(boundary.exclude_texts, vec!["alpha", "beta"]);
        assert_eq!(boundary.inadmissible_ticket, "unsupported:readings-inadmissible");
        assert!(boundary.no_cases);
        assert!(boundary.fail_on_change);

        let coherence = coherence_args(&[
            "kore",
            "coherence",
            "/tmp/corpus",
            "--module-absent-id",
            "spec:r1-absent",
            "--undetermined-id",
            "spec:r2-undet (1)",
            "--ctor-functional-id",
            "spec:r3-ctor",
            "--functional-attr-id",
            "spec:r4-func",
            "--injective-attr-id",
            "spec:r5-inj",
            "--applied-rule-blocks-id",
            "spec:r6-blocks",
            "--exempt-control",
            "c1-exempt=reason",
            "--naming-parts",
        ]);
        assert_eq!(coherence.module_absent_id.as_deref(), Some("spec:r1-absent"));
        assert_eq!(coherence.exempt_controls, vec!["c1-exempt=reason"]);
        assert!(coherence.naming_parts);

        let rulings = rulings_args(&[
            "kore",
            "rulings",
            "/tmp/corpus",
            "--citation-prefix",
            "spec:",
            "--spec",
            "/tmp/spec.k",
            "--main-module",
            "MAIN",
            "--write-digests",
            "/tmp/d.json",
            "--diff-digests",
            "/tmp/prev.json",
            "--fail-on-stale",
        ]);
        assert_eq!(rulings.citation_prefix, "spec:");
        assert_eq!(rulings.main_module.as_deref(), Some("MAIN"));
        assert!(rulings.fail_on_stale);
    }

    #[test]
    fn kore_transform_runs_all_and_single_variants() {
        let dir = TempDir::new().expect("tempdir");
        let kore_path = dir.path().join("sample.kore");
        write_file(&kore_path, SAMPLE_KORE_DEF);
        let transform = |name: &str, seed: u64| TransformArgs {
            file: kore_path.clone(),
            transform: name.to_owned(),
            seed,
        };

        let (_, json_all) = run_transform(&transform("all", 0), true).expect("all transforms");
        let parsed: JsonValue = serde_json::from_str(&json_all).expect("valid JSON");
        assert_eq!(parsed["transforms"].as_array().map(Vec::len), Some(12));
        assert!(parsed["changed_count"].as_u64().unwrap_or(0) >= 3);

        let (_, text_single) =
            run_transform(&transform("alpha-rename", 1), false).expect("alpha-rename");
        assert!(text_single.contains("module MAIN"));
        assert!(text_single.contains("endmodule"));

        let (_, action) = kore_action(&[
            "--json",
            "kore",
            "transform",
            kore_path.to_str().expect("utf8 path"),
            "--transform",
            "reorder-ac",
            "--seed",
            "2",
        ]);
        let (_, rendered) = dispatch_kore(
            &crate::KoreArgs { action },
            true,
        )
        .expect("dispatch transform");
        let single_json: JsonValue = serde_json::from_str(&rendered).expect("valid JSON");
        assert_eq!(
            single_json["transforms"][0]["transform"].as_str(),
            Some("reorder-associative-commutative")
        );

        assert!(run_transform(&transform("not-a-transform", 0), false).is_err());
    }

    #[test]
    fn boundary_writes_snapshot_diffs_and_enforces_fail_on_change() {
        let dir = TempDir::new().expect("tempdir");
        let root = dir.path();

        let ctrl_dir = root.join("controls/c1-simple");
        write_file(
            &ctrl_dir.join("c1-simple.kore"),
            r"[]
module MAIN
  sort SortS{} []
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
endmodule []
",
        );
        write_file(&ctrl_dir.join("start.kore"), "a{}()");
        write_file(
            &ctrl_dir.join("end.toml"),
            r#"module = "MAIN"
argument = "ground constructor start"
[[end]]
finals = ["a{}()"]
"#,
        );
        write_file(&ctrl_dir.join("kore-k.toml"), "id = \"c1-simple\"\n");

        let snap_path = dir.path().join("snap.json");
        let args1 = boundary_args(&[
            "--json",
            "kore",
            "corpus-boundary",
            root.to_str().expect("utf8"),
            "--write-snapshot",
            snap_path.to_str().expect("utf8"),
        ]);
        let (clean1, out1) = run_corpus_boundary(&args1, true).expect("boundary run 1");
        assert!(clean1);
        let j1: JsonValue = serde_json::from_str(&out1).expect("valid json");
        assert_eq!(j1["total_entries"].as_u64(), Some(1));
        assert_eq!(j1["inside"].as_u64(), Some(1));
        assert_eq!(j1["owed_count"].as_u64(), Some(1));
        assert!(snap_path.is_file());

        let args2 = boundary_args(&[
            "--json",
            "kore",
            "corpus-boundary",
            root.to_str().expect("utf8"),
            "--diff-against",
            snap_path.to_str().expect("utf8"),
            "--fail-on-change",
        ]);
        let (clean2, out2) = run_corpus_boundary(&args2, true).expect("boundary diff unchanged");
        assert!(clean2);
        let j2: JsonValue = serde_json::from_str(&out2).expect("valid json");
        assert_eq!(j2["diff_empty"].as_bool(), Some(true));

        write_file(&ctrl_dir.join("start.kore"), "X:SortS{}");
        let (clean3, out3) = run_corpus_boundary(&args2, true).expect("boundary diff changed");
        assert!(!clean3);
        let j3: JsonValue = serde_json::from_str(&out3).expect("valid json");
        assert_eq!(j3["diff_empty"].as_bool(), Some(false));
        assert_eq!(
            j3["diff"]["verdict_changes"].as_array().map(Vec::len),
            Some(1)
        );
        assert_eq!(
            j3["diff"]["verdict_changes"][0]["old_verdict"].as_str(),
            Some("inside")
        );
        assert_eq!(
            j3["diff"]["verdict_changes"][0]["new_verdict"].as_str(),
            Some("outside")
        );
    }

    #[test]
    fn coherence_checks_controls_and_malformed_and_reports_violations() {
        let dir = TempDir::new().expect("tempdir");
        let root = dir.path();

        write_file(
            &root.join("controls/c1-ok/c1-ok.kore"),
            r"[]
module MAIN
  sort SortS{} []
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
endmodule []
",
        );
        write_file(&root.join("controls/c1-ok/start.kore"), "a{}()");
        write_file(
            &root.join("controls/c1-ok/end.toml"),
            r#"module = "MAIN"
argument = "constructor stays as final"
[[end]]
finals = ["a{}()"]
"#,
        );
        write_file(
            &root.join("malformed/m1-refused/m1-refused.kore"),
            "not valid kore syntax [[[",
        );
        write_file(
            &root.join("malformed/m1-refused/end.toml"),
            r#"module = "MAIN"
[end]
refused = "spec:t01-syntax-error"
"#,
        );
        let policy_path = dir.path().join("policy.toml");
        write_file(&policy_path, "module_absent_id = \"spec:t2-missing-module\"\n");

        let args = coherence_args(&[
            "--json",
            "kore",
            "coherence",
            root.to_str().expect("utf8"),
            "--policy",
            policy_path.to_str().expect("utf8"),
        ]);
        let (clean, rendered) = run_coherence(&args, true).expect("coherence run");
        assert!(clean, "unexpected failures: {rendered}");
        let j: JsonValue = serde_json::from_str(&rendered).expect("valid json");
        assert_eq!(j["controls_checked"].as_u64(), Some(1));
        assert_eq!(j["malformed_checked"].as_u64(), Some(1));
        assert_eq!(j["passed"].as_u64(), Some(2));
        assert_eq!(j["failed"].as_u64(), Some(0));

        write_file(
            &root.join("controls/c1-ok/end.toml"),
            r#"module = "MAIN"
argument = "   "
[[end]]
finals = ["a{}()"]
"#,
        );
        let (clean_bad, rendered_bad) = run_coherence(&args, false).expect("coherence run bad");
        assert!(!clean_bad);
        assert!(rendered_bad.contains("blank-argument"));
    }

    fn sample_ruling_entry(statement: &str) -> String {
        format!(
            r#"id = "t01-sample"
kind = "text"
subject = "sample text ruling"

[text]
files = ["t01-sample.kore"]
kompile = "accepts"
frontend = "as-ruled"

[ruling]
status = "settled"
form = "means"
reason = "stated directly in manual"
statement = "{statement}"

[[ruling.basis]]
source = "manual"
locator = "section 1"
quote = "Sort declarations introduce sorts."
"#
        )
    }

    #[test]
    fn rulings_validates_catalogue_citations_and_detects_stale_digests() {
        let dir = TempDir::new().expect("tempdir");
        let root = dir.path();

        let entry_path = root.join("texts/t01-sample/entry.toml");
        write_file(&entry_path, &sample_ruling_entry("SortS is accepted as a valid sort."));
        write_file(
            &root.join("texts/t01-sample/t01-sample.kore"),
            "[] module MAIN sort SortS{} [] endmodule []\n",
        );
        write_file(
            &root.join("demo.k"),
            "// Ruling spec:t01-sample applies here.\nmodule DEMO\nendmodule\n",
        );

        let digests_path = dir.path().join("digests.json");
        let args1 = rulings_args(&[
            "--json",
            "kore",
            "rulings",
            root.to_str().expect("utf8"),
            "--citation-prefix",
            "spec:",
            "--spec-dir",
            root.to_str().expect("utf8"),
            "--write-digests",
            digests_path.to_str().expect("utf8"),
        ]);
        let (clean1, out1) = run_rulings(&args1, true).expect("rulings run 1");
        assert!(clean1, "unexpected rulings failure: {out1}");
        let j1: JsonValue = serde_json::from_str(&out1).expect("valid json");
        assert_eq!(j1["catalogue"]["total_entries"].as_u64(), Some(1));
        assert_eq!(j1["citation_stats"]["k_source_citations"].as_u64(), Some(1));
        assert!(digests_path.is_file());

        write_file(
            &entry_path,
            &sample_ruling_entry("SortS is accepted and additionally checked for uniqueness."),
        );

        let args2 = rulings_args(&[
            "--json",
            "kore",
            "rulings",
            root.to_str().expect("utf8"),
            "--citation-prefix",
            "spec:",
            "--spec-dir",
            root.to_str().expect("utf8"),
            "--diff-digests",
            digests_path.to_str().expect("utf8"),
            "--fail-on-stale",
        ]);
        let (clean2, out2) = run_rulings(&args2, true).expect("rulings diff");
        assert!(!clean2, "expected --fail-on-stale to fail: {out2}");
        let j2: JsonValue = serde_json::from_str(&out2).expect("valid json");
        assert_eq!(
            j2["stale_evidence"]["changed_rulings"].as_array().map(Vec::len),
            Some(1)
        );
        assert_eq!(
            j2["stale_evidence"]["stale_sites"].as_array().map(Vec::len),
            Some(1)
        );
    }

    #[test]
    fn kore_census_cli_parses_and_extracts_features() {
        let dir = TempDir::new().expect("tempdir");
        let def_path = dir.path().join("sample.kore");
        let start_path = dir.path().join("start.kore");
        write_file(
            &def_path,
            r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [hook{}("INT.add")]
  hooked-symbol absInt{}(SortInt{}) : SortInt{} [hook{}("INT.abs")]
  axiom{} \equals{SortInt{}, SortInt{}}(addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")), \dv{SortInt{}}("3")) []
endmodule []
"#,
        );
        write_file(&start_path, r#"absInt{}(\dv{SortInt{}}("-5"))"#);

        let (_, action) = kore_action(&[
            "--json",
            "kore",
            "census",
            def_path.to_str().expect("utf8"),
            "--start",
            start_path.to_str().expect("utf8"),
            "--main-module",
            "MAIN",
        ]);
        let (_, rendered_json) =
            dispatch_kore(&crate::KoreArgs { action }, true).expect("kore census json succeeds");
        let parsed: JsonValue = serde_json::from_str(&rendered_json).expect("valid JSON");
        let hooks: Vec<&str> = parsed["hooks"]
            .as_array()
            .expect("hooks array")
            .iter()
            .filter_map(JsonValue::as_str)
            .collect();
        assert_eq!(hooks, vec!["INT.Int", "INT.abs", "INT.add"]);

        let rendered_text = census(&def_path, Some(&start_path), Some("MAIN"), false).expect("text");
        assert!(rendered_text.contains("kore census"));
        assert!(rendered_text.contains("INT.abs"));
    }

    #[test]
    fn coherence_autoloads_policy_and_overlays_cli_flags() {
        let dir = TempDir::new().expect("tempdir");
        let root = dir.path();

        write_file(
            &root.join("coherence-policy.toml"),
            "module_absent_id = \"spec:m-absent\"\n",
        );
        write_file(
            &root.join("controls/c1-absent/c1-absent.kore"),
            "[] module PRESENT sort SortS{} [] endmodule []\n",
        );
        write_file(&root.join("controls/c1-absent/start.kore"), "X:SortS{}");
        write_file(
            &root.join("controls/c1-absent/end.toml"),
            r#"module = "MISSING"
module_absent = true
argument = "requested module is absent"
[[end]]
refused = "spec:m-absent"
"#,
        );

        let args_auto = coherence_args(&["kore", "coherence", root.to_str().expect("utf8")]);
        let (clean_auto, out_auto) = run_coherence(&args_auto, false).expect("auto policy run");
        assert!(clean_auto, "expected zero-flag auto-policy to pass: {out_auto}");

        let args_override = coherence_args(&[
            "kore",
            "coherence",
            root.to_str().expect("utf8"),
            "--module-absent-id",
            "spec:different-id",
        ]);
        let (clean_override, out_override) =
            run_coherence(&args_override, false).expect("override policy run");
        assert!(
            !clean_override,
            "expected CLI override to reject mismatched module_absent_id: {out_override}"
        );
    }

    #[test]
    fn expect_command_checks_regenerates_and_is_idempotent() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = dir.path().join("controls/c7121-sample");
        write_file(
            &ctrl_dir.join("c7121-sample.kore"),
            r"[]
module C7121-SAMPLE
  sort SortS{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortS{}}(Lblgo{}(), Lbla{}()) []
endmodule []
",
        );
        write_file(&ctrl_dir.join("start.kore"), "Lblgo{}()");
        write_file(
            &ctrl_dir.join("end.toml"),
            r#"module = "C7121-SAMPLE"
argument = '''
Updated argument prose synced from end.toml.
'''
[[end]]
finals = ['Lbla{}()']
"#,
        );
        let expect_line = r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList))))" } }]"#;
        let stale_path = ctrl_dir.join("kore-k.toml");
        write_file(
            &stale_path,
            &format!(
                "# Written by native/tools/expect.ts from end.toml; do not edit it by hand.\n#   Old stale prose.\n\n[inputs]\nDEF = {{ \"$file\" = \"c7121-sample.kore\" }}\nPGM = {{ \"$file\" = \"start.kore\" }}\nMODULE = \"C7121-SAMPLE\"\nREADINGS = \"readings{{}}()\"\n\n[expect]\n{expect_line}\n"
            ),
        );

        let (clean_before, text_before) =
            run_expect(&expect_args(&ctrl_dir, true), false).expect("expect --check stale");
        assert!(!clean_before, "expected stale check to return non-clean");
        assert!(text_before.contains("outdated:"));
        assert!(text_before.contains("stale argument prose"));

        let (clean_write, json_write) =
            run_expect(&expect_args(&ctrl_dir, false), true).expect("expect write");
        assert!(clean_write);
        let parsed: JsonValue = serde_json::from_str(&json_write).expect("valid json");
        assert_eq!(parsed["updated"].as_u64(), Some(1));
        assert_eq!(parsed["checked"].as_u64(), Some(1));

        let (clean_after, text_after) =
            run_expect(&expect_args(&ctrl_dir, true), false).expect("expect --check clean");
        assert!(clean_after, "expected idempotent clean check:\n{text_after}");
        assert!(text_after.contains("unchanged=1"));
        assert!(text_after.contains("outdated=0"));

        let final_content = fs::read_to_string(&stale_path).expect("read regenerated");
        assert!(final_content.contains(expect_line));
        assert!(!final_content.contains("expect.ts"));
    }

    #[test]
    fn kore_census_directory_walks_definitions_excludes_starts_and_survives_malformed() {
        let dir = TempDir::new().expect("tempdir");
        let root = dir.path();

        write_file(
            &root.join("texts/t1/t1.kore"),
            r#"[]
module T1
  sort SortS{} []
  symbol inj{From, To}(From) : To [sortInjection{}("note")]
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortS{}}(a{}(), a{}()) []
endmodule []
"#,
        );
        write_file(
            &root.join("controls/c1/c1.kore"),
            r#"[]
module C1
  hooked-sort SortInt{} [hook{}("INT.Int")]
  symbol b{}(SortInt{}) : SortInt{} [comm{}("x"), functional{}()]
  axiom{} \equals{SortInt{}, SortInt{}}(b{}(\dv{SortInt{}}("1")), \dv{SortInt{}}("1")) []
endmodule []
"#,
        );
        write_file(
            &root.join("malformed/n33/n33.kore"),
            "[] module BROKEN not-a-sentence endmodule []",
        );

        write_file(&root.join("texts/t1/start.kore"), "a{}()");
        write_file(&root.join("controls/c1/start.kore"), "b{}(a{}())");
        write_file(&root.join("controls/c1/pgm.kore"), "a{}()");
        write_file(&root.join("cases/c01/pgm.kore"), "a{}()");
        write_file(
            &root.join("cases/c01/definition.kore"),
            "[] module CASEDEF sort SortIgnoredCase{} [] endmodule []",
        );
        write_file(
            &root.join(".git/ignored.kore"),
            "[] module GIT sort SortIgnoredGit{} [] endmodule []",
        );
        write_file(
            &root.join("target/ignored.kore"),
            "[] module TARGET sort SortIgnoredTarget{} [] endmodule []",
        );

        let json = census(root, None, None, true).expect("dir census json");
        let report: kayo_kore_corpus::DirectoryKoreCensus =
            serde_json::from_str(&json).expect("valid DirectoryKoreCensus json");

        assert_eq!(report.files_scanned, 3);
        assert_eq!(report.parsed_files, 2);
        assert_eq!(report.parse_errors, 1);

        let paths: Vec<&str> = report.files.iter().map(|e| e.path.as_str()).collect();
        assert_eq!(
            paths,
            vec!["controls/c1/c1.kore", "malformed/n33/n33.kore", "texts/t1/t1.kore"]
        );
        assert!(report.files[0].census.is_some());
        assert!(report.files[0].parse_error.is_none());
        assert!(report.files[1].census.is_none());
        assert!(report.files[1].parse_error.is_some());
        assert!(report.files[2].census.is_some());
        assert!(report.files[2].parse_error.is_none());

        assert!(report.aggregate.declared_sorts.contains("SortS"));
        assert!(report.aggregate.declared_sorts.contains("SortInt"));
        assert!(!report.aggregate.declared_sorts.contains("SortIgnoredCase"));
        assert!(!report.aggregate.declared_sorts.contains("SortIgnoredGit"));
        assert!(!report.aggregate.declared_sorts.contains("SortIgnoredTarget"));
        assert!(report.aggregate.hooks.contains("INT.Int"));
        assert!(report.aggregate.grammar_tags.contains("Rewrites"));
        assert!(report.aggregate.grammar_tags.contains("Equals"));
        assert!(report.aggregate.grammar_tags.contains("DV"));
        assert_eq!(
            report.non_declared_attribute_files,
            std::collections::BTreeMap::from([
                (
                    "comm{}(string)".to_owned(),
                    vec!["controls/c1/c1.kore".to_owned()],
                ),
                (
                    "sortInjection{}(string)".to_owned(),
                    vec!["texts/t1/t1.kore".to_owned()],
                ),
            ])
        );

        let text = census(root, None, None, false).expect("dir census text");
        assert!(text.contains("files_scanned=3, parsed=2, parse_errors=1"));
        assert!(text.contains("non_declared_attribute_forms (2):"));
        assert!(text.contains("sortInjection{}(string) (1): texts/t1/t1.kore"));
        assert!(text.contains("parse_errors (1):"));
        assert!(text.contains("malformed/n33/n33.kore:"));

        assert!(census(root, Some(&root.join("texts/t1/start.kore")), None, true).is_err());

        let single_json =
            census(&root.join("texts/t1/t1.kore"), None, None, true).expect("single file census json");
        let single: kayo_kore_corpus::KoreCensus =
            serde_json::from_str(&single_json).expect("single-file JSON parses as KoreCensus");
        assert!(single.declared_sorts.contains("SortS"));
    }
}
