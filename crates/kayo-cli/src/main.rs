#![forbid(unsafe_code)]
//! Unified Kayo CLI (`compile`, `dsl`, `kore`, `run`, `check`, `mutate`, `compare`, `coverage`,
//! `fuzz`, `gc`, `render`, `daemon`, `bench`, `oracle`, `migrate-corpus`, `boundary`,
//! `coherence`, `rulings`, `measure`, and `climb`).

pub mod audit_cmd;
mod bench;
pub mod cache_adapter;
pub mod certify_cmd;
pub mod corpus_tools;
pub mod daemon;
pub mod diff_cmd;
pub mod explain_cmd;
pub mod fmt_cmd;
pub mod lean_cmd;
pub mod lsp_cmd;
pub mod migrate;
pub mod oracle;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::{Duration, Instant};

use clap::{Args, Parser, Subcommand, ValueEnum};
use kayo_bundle::{
    BundleError, BundleWriteOptions, CollectingTelemetrySink, CompiledBundle, NullTelemetrySink,
    StageTimer, TelemetryEvent,
};
use kayo_check::{
    ActiveKeySource, AnswerLane, BatchRunner, CasStore, CaseEvaluator, CaseId, CheckDefinition,
    CheckError, CompiledFlowSpec, CorpusManifest, CoverageModel, DEFAULT_PER_WORKER_MIB,
    DEFAULT_RESERVE_RAM_GIB, DelegationPolicy, DirectEvaluator, DiscoveredCase, EvaluatorId,
    FlowConfig, FlowGateOptions, FlowGateReport, FnMutationPatcher, GcOptions, HintsFile,
    JudgePolicy, Lockfile, MutantPatchDecision, MutationCampaign, MutationCampaignConfig,
    MutationCampaignReport, MutationCatalog, MutationCatalogStats, MutationGateOptions,
    MutationGateReport, MutationParseReport, MutationResolutionReport, MutationSpec,
    ProjectionKind, RuleKind, RuleMetadata, SnapshotEvaluator, SnapshotOracle, SpecId,
    VerdictKind, parse_check_flow_mutations, resolve_flow_mutations, resolve_profile_case,
    resolve_worker_count, run_flow_gate, run_flow_mutations,
};
use kayo_dsl::lang::compare::{
    AdapterFrameRequest, CanonicalOutcome, CompareLeg, compare_cases,
    compare_core_all_tests_with_hooks, handle_adapter_request, load_kayo_cases,
};
use kayo_dsl::lang::flow::{
    KayoFlowMutationInput, is_kayo_flow_manifest, resolve_hillclimb_manifest,
    resolve_spec_root_dir, run_kayo_flow, run_kayo_flow_mutations,
};
use kayo_dsl::lang::hillclimb::{
    DifferentialMutantReport, HillclimbReport, MutationKillReport, generate_core_mutants,
    run_core_ir_mutations, run_differential_mutants, run_metamorphic_properties,
};
use kayo_dsl::lang::project::load_project;
use kayo_dsl::lang::prove::prove_core_laws_with_z3;
use kayo_dsl::lang::{
    LangError, build_spec_component_bytes, compile_project_or_path,
    emit_editor_bundles_for_path, emit_spec_path_to_dir, emit_wit_for_path, render_lang_error,
};
use kayo_frontend::{
    CompileOptions, CompiledWorkspace, FrontendError, SourceFile, load_sources_from_disk,
};
use kayo_hooks::EntryIndex;
#[cfg(feature = "wasm-hooks")]
use kayo_hooks::{GuestHookDispatch, GuestPoolConfig, WasmGuestDispatcher};
use kayo_kore::{
    KastBridgeError, KastTerm, KoreError, Pattern, SentenceKind, SentenceSelector,
    decode_kore_label, digest_definition, digest_pattern, digest_pattern_alpha_invariant,
    free_variables, kast_first_difference, kore_sentences_equal_str_modulo, parse_definition,
    parse_definition_to_kast, parse_pattern, parse_pattern_to_kast, replace_kore_attributes,
    validate_definition, validate_pattern,
};
use kayo_kore_corpus::{
    CorpusCommandError, RulingIndexError, end_shape_violation, end_shape_violation_kore,
    kompile_boundary, load_kore_flow, load_kore_flow_with_cas, stated_fact_axioms,
};
#[cfg(feature = "wasm-hooks")]
use kayo_symbolic::ExternalHookRegistry;
use kayo_symbolic::{
    CoverageConfig, ExecutionBudget, NativeSymbolicEngine, PollProfile, RequestCacheKey,
    RunRequest, RuntimeConfig, SearchMode, StopReason, SymbolicEngine, SymbolicError,
};
use serde::Serialize;
use thiserror::Error;

use crate::bench::{
    BenchError, BenchmarkEngine, BenchmarkRunner, SemanticsAllowlist, filter_benchmarks,
    kore_benchmark_registry, render_measurements_json, render_measurements_markdown,
    render_registry_json, render_registry_markdown,
};
use crate::corpus_tools::{
    BoundaryArgs, CoherenceArgs, ExpectArgs, RulingsArgs, run_boundary, run_coherence, run_expect,
    run_kore_census, run_kore_transform, run_rulings,
};
use crate::daemon::{DaemonError, WorkspaceDaemon, parse_kore_attributes_str};
use crate::migrate::{MigrateError, MigrateOptions, migrate_corpus};
use crate::oracle::{
    CachedOracle, FrozenDefinitionSnapshot, InvocationSummary, LegacyReferenceCacheIndex,
    OracleError, OracleReport, OracleSession, OracleTier, ReferenceCacheStore, ReferenceKRequest,
    default_legacy_krust_cache_dir, default_reference_cache_dir,
};

/// Errors returned by unified CLI subcommands.
#[derive(Debug, Error)]
pub enum CliError {
    /// Filesystem or stream I/O error.
    #[error("I/O error: {0}")]
    Io(#[from] io::Error),
    /// JSON encoding or decoding error.
    #[error("JSON error: {0}")]
    Json(#[from] serde_json::Error),
    /// Frontend compilation error.
    #[error("frontend error: {0}")]
    Frontend(Box<FrontendError>),
    /// Compiled bundle error.
    #[error("bundle error: {0}")]
    Bundle(Box<BundleError>),
    /// KORE parsing, printing, or validation error.
    #[error("KORE error: {0}")]
    Kore(Box<KoreError>),
    /// Structural KORE-to-KAST bridge error.
    #[error("KAST bridge error: {0}")]
    KastBridge(Box<KastBridgeError>),
    /// Corpus checking, CAS, or lockfile error.
    #[error("check error: {0}")]
    Check(Box<CheckError>),
    /// Ruling catalogue, citation, or digest error.
    #[error("ruling index error: {0}")]
    RulingIndex(Box<RulingIndexError>),
    /// KORE-in-K corpus command error.
    #[error("{0}")]
    Corpus(Box<CorpusCommandError>),
    /// Standalone Kayo specification language compilation error.
    #[error("Kayo language error: {0}")]
    Lang(Box<LangError>),
    /// Warm JSONL daemon error.
    #[error("daemon error: {0}")]
    Daemon(Box<DaemonError>),
    /// Benchmark harness error.
    #[error("bench error: {0}")]
    Bench(Box<BenchError>),
    /// Differential oracle error.
    #[error("oracle error: {0}")]
    Oracle(Box<OracleError>),
    /// Native symbolic execution error.
    #[error("symbolic error: {0}")]
    Symbolic(Box<SymbolicError>),
    /// Legacy corpus migration error.
    #[error("migration error: {0}")]
    Migrate(Box<MigrateError>),
    /// Invalid CLI flag value or unsupported optional feature request.
    #[error("invalid argument: {0}")]
    InvalidArgument(String),
    /// Policy gate rejected the command (for example `--deny-assumed`).
    #[error("policy violation: {0}")]
    PolicyViolation(String),
}

impl From<FrontendError> for CliError {
    fn from(err: FrontendError) -> Self {
        Self::Frontend(Box::new(err))
    }
}

impl From<BundleError> for CliError {
    fn from(err: BundleError) -> Self {
        Self::Bundle(Box::new(err))
    }
}

impl From<KoreError> for CliError {
    fn from(err: KoreError) -> Self {
        Self::Kore(Box::new(err))
    }
}

impl From<KastBridgeError> for CliError {
    fn from(err: KastBridgeError) -> Self {
        Self::KastBridge(Box::new(err))
    }
}

impl From<CheckError> for CliError {
    fn from(err: CheckError) -> Self {
        Self::Check(Box::new(err))
    }
}

impl From<RulingIndexError> for CliError {
    fn from(err: RulingIndexError) -> Self {
        Self::RulingIndex(Box::new(err))
    }
}

impl From<CorpusCommandError> for CliError {
    fn from(err: CorpusCommandError) -> Self {
        Self::Corpus(Box::new(err))
    }
}

impl From<LangError> for CliError {
    fn from(err: LangError) -> Self {
        Self::Lang(Box::new(err))
    }
}

impl From<DaemonError> for CliError {
    fn from(err: DaemonError) -> Self {
        Self::Daemon(Box::new(err))
    }
}

impl From<BenchError> for CliError {
    fn from(err: BenchError) -> Self {
        Self::Bench(Box::new(err))
    }
}

impl From<OracleError> for CliError {
    fn from(err: OracleError) -> Self {
        Self::Oracle(Box::new(err))
    }
}

impl From<SymbolicError> for CliError {
    fn from(err: SymbolicError) -> Self {
        Self::Symbolic(Box::new(err))
    }
}

impl From<MigrateError> for CliError {
    fn from(err: MigrateError) -> Self {
        Self::Migrate(Box::new(err))
    }
}

/// Parses a positive worker count (`>= 1`) for `--workers` / `--jobs`.
///
/// # Errors
/// Returns a human-readable error string if `input` is not a positive integer.
pub(crate) fn parse_positive_workers(input: &str) -> Result<usize, String> {
    let trimmed = input.trim();
    let value: usize = trimmed
        .parse()
        .map_err(|_| format!("invalid worker count `{input}`: expected a positive integer >= 1"))?;
    if value == 0 {
        return Err("invalid worker count `0`: expected a positive integer >= 1".to_owned());
    }
    Ok(value)
}

/// Parses a human-readable duration literal (`500ms`, `10s`, `2m`, `1h`, `250us`, `100ns`).
///
/// # Errors
/// Returns a descriptive error message when `input` is empty, lacks a recognized unit suffix,
/// contains a non-integer magnitude, or overflows [`Duration`].
pub fn parse_human_duration(input: &str) -> Result<Duration, String> {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Err("duration cannot be empty".to_owned());
    }

    let (digits, unit) = if let Some(val) = trimmed.strip_suffix("ms") {
        (val, "ms")
    } else if let Some(val) = trimmed.strip_suffix("us") {
        (val, "us")
    } else if let Some(val) = trimmed.strip_suffix("µs") {
        (val, "us")
    } else if let Some(val) = trimmed.strip_suffix("ns") {
        (val, "ns")
    } else if let Some(val) = trimmed.strip_suffix('s') {
        (val, "s")
    } else if let Some(val) = trimmed.strip_suffix('m') {
        (val, "m")
    } else if let Some(val) = trimmed.strip_suffix('h') {
        (val, "h")
    } else {
        return Err(format!(
            "invalid duration `{input}`: expected integer with unit (ns, us, ms, s, m, h)"
        ));
    };

    if digits.is_empty() {
        return Err(format!("invalid duration `{input}`: missing numeric value"));
    }

    let amount: u64 = digits
        .parse()
        .map_err(|_| format!("invalid duration `{input}`: `{digits}` is not an unsigned integer"))?;

    match unit {
        "ns" => Ok(Duration::from_nanos(amount)),
        "us" => Ok(Duration::from_micros(amount)),
        "ms" => Ok(Duration::from_millis(amount)),
        "s" => Ok(Duration::from_secs(amount)),
        "m" => amount
            .checked_mul(60)
            .map(Duration::from_secs)
            .ok_or_else(|| format!("duration `{input}` overflows seconds")),
        "h" => amount
            .checked_mul(3600)
            .map(Duration::from_secs)
            .ok_or_else(|| format!("duration `{input}` overflows seconds")),
        _ => Err(format!("unsupported duration unit `{unit}`")),
    }
}

/// Kayo: clean-slate engine for executable semantics, mutation, comparison, and verification.
#[derive(Debug, Parser)]
#[command(name = "kayo", version, about)]
pub struct Cli {
    /// Emit structured JSON output instead of human-readable text.
    #[arg(long, global = true)]
    pub json: bool,

    /// Command to execute.
    #[command(subcommand)]
    pub command: Command,
}

/// Branch exploration strategy selectable via `--search`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum SearchModeArg {
    /// Follow a single deterministic rewrite path.
    #[default]
    SinglePath,
    /// Explore all reachable branches until terminal configurations.
    FinalStates,
    /// Explore all reachable branches, matching intermediate states against targets.
    AllStates,
}

impl From<SearchModeArg> for SearchMode {
    fn from(value: SearchModeArg) -> Self {
        match value {
            SearchModeArg::SinglePath => Self::SinglePath,
            SearchModeArg::FinalStates => Self::FinalStates,
            SearchModeArg::AllStates => Self::AllStates,
        }
    }
}

/// Output format for `kayo render`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum RenderFormat {
    /// Human-readable Markdown report.
    #[default]
    Markdown,
    /// Canonical pretty-printed JSON report.
    Json,
}

/// Output format for `kayo mutate`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum MutateFormat {
    /// Human-readable text summary.
    #[default]
    Text,
    /// Canonical pretty-printed JSON report.
    Json,
}

/// Engine mode selected for `kayo bench`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum BenchEngineKind {
    /// Measure a `kayo` binary directly.
    #[default]
    Kayo,
    /// Measure an arbitrary external command (for example pinned `k-rust` for A/B comparisons).
    Command,
}

/// Command-line arguments for `kayo compile`.
#[derive(Debug, Args)]
pub struct CompileArgs {
    /// Entry `.k` or `.kayo` source file.
    pub file: PathBuf,
    /// Main semantic module name (required for `.k` files; optional override for `.kayo`).
    #[arg(long)]
    pub main_module: Option<String>,
    /// Optional syntax module name.
    #[arg(long)]
    pub syntax_module: Option<String>,
    /// Additional include directories searched for `requires` directives (repeatable).
    #[arg(short = 'I', long = "include")]
    pub include_dirs: Vec<PathBuf>,
    /// Output path: `.kore` file for `.kayo` sources, or compiled bundle directory.
    #[arg(long, short = 'o')]
    pub out: Option<PathBuf>,
    /// Output directory where the compiled bundle (`manifest.json`, `bundle.ir.zst`, etc.) is saved.
    #[arg(long)]
    pub bundle: Option<PathBuf>,
    /// Allow compiling `.kayo` theories even when overlap, unreachability, or exhaustiveness issues exist.
    #[arg(long)]
    pub allow_incomplete: bool,
    /// Emit standard textual `definition.kore` alongside the binary bundle.
    #[arg(long)]
    pub emit_standard_kore: bool,
    /// Perform a decode/digest round-trip shadow verification check.
    #[arg(long)]
    pub verify: bool,
}

/// Subverbs for `kayo dsl`.
#[derive(Debug, Subcommand)]
pub enum DslAction {
    /// Parse a `.kayo` file, analyze overlaps and exhaustiveness, and validate lowered KORE.
    Check {
        /// Path to the `.kayo` specification file.
        file: PathBuf,
    },
    /// Enumerate pre-guard IR mutations from a `.kayo` specification file.
    Mutations {
        /// Path to the `.kayo` specification file.
        file: PathBuf,
    },
    /// Compile a `.kayo` spec or `kayo.toml` project across Native, Symbolic KORE, Lean 4, and Tooling/WIT.
    Emit {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory.
        file: PathBuf,
        /// Optional output directory where `native/`, `symbolic/`, `lean/`, and `tooling/` artifacts are written.
        #[arg(long)]
        out_dir: Option<PathBuf>,
        /// Maximum number of verified Core-IR mutants to generate (0 disables mutation enumeration).
        #[arg(long, default_value_t = 0)]
        mutants: usize,
    },
    /// Emit WebAssembly Interface Types (`.wit`) for `extern hook` declarations in a `.kayo` spec or project.
    Wit {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory.
        target: PathBuf,
        /// Optional output `.wit` file path (prints to stdout when omitted).
        #[arg(long, short = 'o')]
        out: Option<PathBuf>,
    },
    /// Package generic VS Code & Neovim Tree-sitter editor bundles for every `grammar` in a spec.
    EditorBundle {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory containing `grammar` blocks.
        target: PathBuf,
        /// Output directory where `vscode/<lang>/` and `nvim/<lang>/` bundles are written.
        #[arg(long, short = 'o')]
        out: PathBuf,
        /// Optional file extension (e.g. `.kayo` or `.minik`; defaults to `.<grammar-slug>`).
        #[arg(long)]
        ext: Option<String>,
    },
    /// Wrap a `wit-bindgen` core `.wasm` module (`wasm32-unknown-unknown`) into a pure WebAssembly Component.
    Componentize {
        /// Input core `.wasm` file built with `wit-bindgen`.
        input: PathBuf,
        /// Output WebAssembly Component `.wasm` file path.
        #[arg(long, short = 'o')]
        out: PathBuf,
    },
    /// Compile a `.kayo` spec or `kayo.toml` project out to a composable WebAssembly Component.
    BuildComponent {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory.
        target: PathBuf,
        /// Output WebAssembly Component `.wasm` file path.
        #[arg(long, short = 'o')]
        out: PathBuf,
        /// Optional test name to embed as `runner#run-test` (defaults to the first test).
        #[arg(long)]
        test: Option<String>,
        /// Strip inline `with { ... }` test mocks so the component invokes imported hook Components live.
        #[arg(long)]
        strip_mocks: bool,
    },
    /// Execute a compiled `.kayo` spec WebAssembly Component, linking any pure hook provider Components.
    RunComponent {
        /// Path to the compiled spec `.component.wasm` file.
        component: PathBuf,
        /// Zero or more pure hook provider `.component.wasm` files satisfying imported WIT interfaces.
        #[arg(long = "hook")]
        hooks: Vec<PathBuf>,
        /// Deterministic Wasmtime fuel ceiling for the spec component call.
        #[arg(long, default_value_t = 1_000_000_000)]
        fuel: u64,
    },
    /// Execute tests in a `.kayo` file or `kayo.toml` project (auto-loading `[hooks.*]` Wasm Components).
    Run {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory.
        target: PathBuf,
        /// Comma-separated legs to execute (`core-eval`, `symbolic`, `native`, `lean`).
        #[arg(long, default_value = "core-eval")]
        legs: String,
    },
    /// Run differential comparison & anti-shortcut hill-climb checks across `kayo-lang` legs.
    Compare {
        /// Path to a `.kayo` file, `kayo.toml` project, corpus directory, or `FLOW.toml` manifest.
        target: PathBuf,
        /// Comma-separated legs to compare against `core-eval` (`symbolic,native,lean,tooling`).
        #[arg(long, default_value = "core-eval,symbolic,native,lean,tooling")]
        legs: String,
        /// Optional external JSONL reference-oracle command (`cmd arg1 ...`) for `FLOW.toml` targets.
        #[arg(long)]
        oracle: Option<String>,
        /// Run metamorphic anti-shortcut properties (World-2 isolation, decl-order, negative typestate).
        #[arg(long)]
        properties: bool,
        /// Run Core-IR semantic mutation kill suite + differential anti-hardcoding mutant probes.
        #[arg(long)]
        mutations: bool,
        /// Maximum Core-IR mutations generated per valid spec when `--mutations` is enabled.
        #[arg(long, default_value_t = 8)]
        per_spec_mutants: usize,
    },
    /// Discharge `law` declarations in a `.kayo` spec or `kayo.toml` project via live Z3 SMT.
    Prove {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory.
        target: PathBuf,
    },
    /// Run a persistent `kayo-adapter/1` JSONL stdio evaluator leg for `kayo-lang`.
    Adapter {
        /// Leg name (`core-eval`, `symbolic`, `native`, `lean`, `tooling`).
        #[arg(long)]
        leg: String,
    },
    /// Unified zero-lies Lighthouse audit (`--next` for agents, `--gate` for CI, `--html`/`--serve` for humans).
    Audit {
        /// Path to a `FLOW.toml` manifest, corpus directory, or `.kayo` specification.
        target: PathBuf,
        /// Comma-separated backend legs overriding the manifest (core-eval,native,symbolic,kore-lean,lean,tooling).
        #[arg(long)]
        legs: Option<String>,
        /// Fast inner-loop mode (`core-eval` only + static coverage + mutations + Z3).
        #[arg(long)]
        fast: bool,
        /// Emit compact, token-efficient prioritized gap worklist for AI agents.
        #[arg(long)]
        next: bool,
        /// Maximum gaps listed by `--next`.
        #[arg(long, default_value_t = 15)]
        next_limit: usize,
        /// Fail on soundness violations or unmet gate requirements.
        #[arg(long)]
        gate: bool,
        /// Skip surface AST + Core-IR mutation testing.
        #[arg(long)]
        no_mutations: bool,
        /// Skip live Z3 `law` proving.
        #[arg(long)]
        no_prove: bool,
        /// Maximum surface AST mutants generated per valid spec.
        #[arg(long, default_value_t = 8)]
        per_spec_mutants: usize,
        /// Write a self-contained zero-lies Lighthouse HTML report to this path.
        #[arg(long)]
        html: Option<PathBuf>,
        /// Start a local HTTP server for live review sign-offs writing directly to `REVIEW.toml`.
        #[arg(long)]
        serve: bool,
        /// Port for `--serve` (default `7420`).
        #[arg(long, default_value_t = 7420)]
        port: u16,
    },
    /// Manage content-hashed corpus sign-offs and waivers in `REVIEW.toml`.
    Review {
        /// Path to a `FLOW.toml` manifest, corpus directory, or `.kayo` specification.
        target: PathBuf,
        /// Review ledger operation (`status`, `approve`, `waive`, `revoke`).
        #[command(subcommand)]
        action: audit_cmd::ReviewAction,
    },
}

/// Command-line arguments for `kayo dsl`.
#[derive(Debug, Args)]
pub struct DslArgs {
    /// DSL operation to perform.
    #[command(subcommand)]
    pub action: DslAction,
}

/// Sentence kind selector for `kayo kore replace-attributes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum KoreSentenceKindArg {
    /// `import` sentence.
    Import,
    /// `sort` or `hooked-sort` declaration.
    Sort,
    /// `symbol` or `hooked-symbol` declaration.
    Symbol,
    /// `alias` declaration.
    Alias,
    /// `axiom` sentence.
    Axiom,
    /// `claim` sentence.
    Claim,
}

impl From<KoreSentenceKindArg> for SentenceKind {
    fn from(value: KoreSentenceKindArg) -> Self {
        match value {
            KoreSentenceKindArg::Import => Self::Import,
            KoreSentenceKindArg::Sort => Self::Sort,
            KoreSentenceKindArg::Symbol => Self::Symbol,
            KoreSentenceKindArg::Alias => Self::Alias,
            KoreSentenceKindArg::Axiom => Self::Axiom,
            KoreSentenceKindArg::Claim => Self::Claim,
        }
    }
}

/// Subverbs for `kayo kore`.
#[derive(Debug, Subcommand)]
pub enum KoreAction {
    /// Parse a textual `.kore` file and report structural counts and digest.
    Parse {
        /// Path to the `.kore` definition or pattern file.
        file: PathBuf,
        /// Parse the input as a single KORE pattern instead of a full definition.
        #[arg(long)]
        pattern: bool,
    },
    /// Parse and print a textual `.kore` file in canonical KORE syntax.
    Print {
        /// Path to the `.kore` definition or pattern file.
        file: PathBuf,
        /// Parse and print a single KORE pattern instead of a full definition.
        #[arg(long)]
        pattern: bool,
    },
    /// Parse and structurally validate a `.kore` file.
    Validate {
        /// Path to the `.kore` definition or pattern file.
        file: PathBuf,
        /// Validate a single KORE pattern instead of a full definition.
        #[arg(long)]
        pattern: bool,
    },
    /// Compute the canonical streaming `BLAKE3` digest of a `.kore` file.
    Digest {
        /// Path to the `.kore` definition or pattern file.
        file: PathBuf,
        /// Digest a single KORE pattern instead of a full definition.
        #[arg(long)]
        pattern: bool,
        /// Compute the alpha-invariant digest (valid with `--pattern`).
        #[arg(long)]
        alpha_invariant: bool,
    },
    /// Convert a textual `.kore` file directly into structural KAST JSON.
    Kast {
        /// Path to the `.kore` definition or pattern file.
        file: PathBuf,
        /// Bridge a single KORE pattern instead of a full definition.
        #[arg(long)]
        pattern: bool,
    },
    /// Compare two KORE sentences modulo generated-variable renumbering and dropped attributes.
    SentencesEqual {
        /// First KORE sentence file (or inline KORE sentence text).
        file_a: String,
        /// Second KORE sentence file (or inline KORE sentence text).
        file_b: String,
        /// Attribute head symbol to ignore during comparison (repeatable).
        #[arg(long = "drop-attr")]
        drop_attrs: Vec<String>,
    },
    /// Byte-preserving attribute list replacement on a KORE definition, module, or sentence.
    ReplaceAttributes {
        /// Path to the textual `.kore` definition file.
        file: PathBuf,
        /// Target module name (omit to replace top-level definition attributes).
        #[arg(long)]
        module: Option<String>,
        /// Target zero-based sentence index within `--module`.
        #[arg(long)]
        sentence_index: Option<usize>,
        /// Target named sentence (sort/symbol/alias/import name) within `--module`.
        #[arg(long)]
        sentence_name: Option<String>,
        /// Optional sentence kind filter paired with `--sentence-name`.
        #[arg(long, value_enum)]
        sentence_kind: Option<KoreSentenceKindArg>,
        /// Replacement KORE attribute list text (for example `[label{}("x")]` or `[]`).
        #[arg(long)]
        attrs: String,
        /// Optional output file path (prints to stdout when omitted).
        #[arg(long, short = 'o')]
        out: Option<PathBuf>,
    },
    /// Decode a K 7.1.337 KORE symbol name (with optional `Lbl` prefix) to its K label.
    DecodeLabel {
        /// Encoded KORE symbol identifier.
        symbol: String,
    },
    /// Collect free element and set variables of a KORE pattern.
    FreeVars {
        /// Path to a KORE pattern file or inline KORE pattern text.
        input: String,
    },
    /// Find the first pre-order structural KAST difference between two files.
    KastDiff {
        /// First `.kore` or KAST JSON file.
        file_a: PathBuf,
        /// Second `.kore` or KAST JSON file.
        file_b: PathBuf,
        /// Parse inputs as single KORE patterns instead of full definitions.
        #[arg(long)]
        pattern: bool,
        /// Interpret inputs directly as serialized `KastTerm` JSON.
        #[arg(long)]
        kast_json: bool,
    },
    /// Validate an `<answer>` cell against `SCHEMA.md` section 2.3 end shape rules.
    EndShape {
        /// Path to an answer file or inline KORE pattern / KAST JSON text.
        input: String,
        /// Interpret input directly as serialized `KastTerm` JSON.
        #[arg(long)]
        kast_json: bool,
    },
    /// Extract stated-fact axioms from a textual KORE definition.
    StatedFacts {
        /// Path to the textual `.kore` definition file.
        file: PathBuf,
        /// Optional main module name override.
        #[arg(long)]
        main_module: Option<String>,
    },
    /// Classify a textual KORE definition against the kompile boundary ledger rules.
    Boundary {
        /// Path to the textual `.kore` definition file.
        file: PathBuf,
        /// Optional main module name override.
        #[arg(long)]
        main_module: Option<String>,
    },
    /// Apply one or all semantics-preserving equivalence transforms to a textual `.kore` definition.
    Transform {
        /// Path to the textual `.kore` definition file.
        file: PathBuf,
        /// Transform to apply (`reprint`, `alpha-rename`, `reorder-sentences`, `reorder-ac`,
        /// `reorder-associative-commutative`, `insert-irrelevant-axiom`,
        /// `commute-symmetric-predicates`, `commute-predicates`, `duplicate-operand`,
        /// `alpha-equal-copy`, `reassociate`, `inert-attribute`,
        /// `insert-unused-declarations`, `rename-sorts`, or `all`).
        #[arg(long, default_value = "all")]
        transform: String,
        /// Deterministic seed controlling transform choices.
        #[arg(long, default_value_t = 0)]
        seed: u64,
    },
    /// Extract a structural feature census from a `.kore` definition file or corpus directory.
    Census {
        /// Path to a textual `.kore` definition file or corpus directory.
        file: PathBuf,
        /// Optional path to a start `.kore` pattern file (single-file mode only).
        #[arg(long)]
        start: Option<PathBuf>,
        /// Optional main module name override for boundary repair extraction.
        #[arg(long)]
        main_module: Option<String>,
    },
    /// Derive KORE-in-K corpus boundary verdicts, owed/ruled indices, and snapshot diffs.
    CorpusBoundary(Box<BoundaryArgs>),
    /// Check KORE-in-K expected-end coherence across control and malformed documents.
    Coherence(Box<CoherenceArgs>),
    /// Validate KORE-in-K ruling catalogues, citations, mutation premises, stamps, and digests.
    Rulings(Box<RulingsArgs>),
    /// Regenerate or check KORE-in-K control `kore-k*.toml` documents.
    Expect(Box<ExpectArgs>),
    /// Migrate a legacy `k-rust` KORE corpus into Kayo's zero-sidecar layout with packed snapshots.
    MigrateCorpus(Box<MigrateCorpusArgs>),
    /// Run the three-tier KORE differential equivalence oracle.
    Oracle(Box<OracleArgs>),
}

/// Command-line arguments for `kayo hillclimb`.
#[derive(Debug, Args)]
#[expect(clippy::struct_excessive_bools, reason = "direct CLI flag mapping for `kayo hillclimb`")]
pub struct HillclimbArgs {
    /// Path to a `hillclimb.toml` (or `FLOW.toml`) manifest, project directory, or `.kayo` file (default `.`).
    #[arg(default_value = ".")]
    pub target: PathBuf,
    /// Comma-separated backend subjects overriding the manifest (core-eval,native,symbolic,kore-lean,lean,tooling).
    #[arg(long)]
    pub legs: Option<String>,
    /// Comma-separated object backends, all, or none.
    #[arg(long)]
    pub object_legs: Option<String>,
    /// Maximum number of parallel object workers.
    #[arg(long)]
    pub jobs: Option<usize>,
    /// Bypass the shared artifact cache.
    #[arg(long)]
    pub no_cache: bool,
    /// Fast inner-loop mode (`core-eval` only + static coverage + mutations + Z3).
    #[arg(long)]
    pub fast: bool,
    /// Emit compact, token-efficient prioritized gap worklist for AI agents.
    #[arg(long)]
    pub next: bool,
    /// Maximum gaps listed by `--next`.
    #[arg(long, default_value_t = 15)]
    pub next_limit: usize,
    /// Fail on soundness violations or unmet gate requirements.
    #[arg(long)]
    pub gate: bool,
    /// Skip surface AST + Core-IR mutation testing.
    #[arg(long)]
    pub no_mutations: bool,
    /// Skip live Z3 `law` proving.
    #[arg(long)]
    pub no_prove: bool,
    /// Maximum surface AST mutants generated per valid spec.
    #[arg(long, default_value_t = 8)]
    pub per_spec_mutants: usize,
    /// Write a self-contained zero-lies Lighthouse HTML report to this path.
    #[arg(long)]
    pub html: Option<PathBuf>,
    /// Start a local HTTP server for live review sign-offs writing directly to `REVIEW.toml`.
    #[arg(long)]
    pub serve: bool,
    /// Port for `--serve` (default `7420`).
    #[arg(long, default_value_t = 7420)]
    pub port: u16,
}

/// Command-line arguments for `kayo review`.
#[derive(Debug, Args)]
pub struct ReviewArgs {
    /// Path to a `hillclimb.toml` (or `FLOW.toml`), project directory, or `.kayo` specification.
    pub target: PathBuf,
    /// Review ledger operation (`status`, `approve`, `waive`, `revoke`).
    #[command(subcommand)]
    pub action: audit_cmd::ReviewAction,
}

/// Artifact target selector for `kayo build`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum BuildTargetArg {
    /// Emit all sibling backends (`native/`, `symbolic/`, `lean/`, `tooling/`).
    All,
    /// Emit WebAssembly Interface Types (`.wit`) for `extern hook` declarations.
    Wit,
    /// Package VS Code & Neovim Tree-sitter editor bundles for declared `grammar` blocks.
    Editor,
    /// Compile the specification into a composable WebAssembly Component (`.component.wasm`).
    WasmComponent,
}

/// Command-line arguments for `kayo build`.
#[derive(Debug, Args)]
pub struct BuildArgs {
    /// Path to a `.kayo` file, `kayo.toml`, or project directory.
    #[arg(default_value = ".")]
    pub target: PathBuf,
    /// Artifact target to emit (`all`, `wit`, `editor`, `wasm-component`).
    #[arg(long = "target", value_enum, default_value_t = BuildTargetArg::All)]
    pub emit_target: BuildTargetArg,
    /// Output directory (for `all` / `editor`) or output file (for `wit` / `wasm-component`).
    #[arg(long, short = 'o')]
    pub out: Option<PathBuf>,
    /// Optional file extension for `--target editor` (e.g. `.kayo`).
    #[arg(long)]
    pub ext: Option<String>,
    /// Optional test name for `--target wasm-component`.
    #[arg(long)]
    pub test: Option<String>,
    /// Strip `test ... with { ... }` mocks when building `--target wasm-component`.
    #[arg(long)]
    pub strip_mocks: bool,
    /// Maximum verified Core-IR mutants to generate when `--target all`.
    #[arg(long, default_value_t = 0)]
    pub mutants: usize,
}

/// Command-line arguments for `kayo kore`.
#[derive(Debug, Args)]
pub struct KoreArgs {
    /// KORE operation to perform.
    #[command(subcommand)]
    pub action: KoreAction,
}

/// Command-line arguments for `kayo run`.
#[derive(Debug, Args)]
pub struct RunArgs {
    /// Path to compiled bundle directory or textual `.kore` definition file.
    pub bundle: PathBuf,
    /// Optional main module name when running directly from a textual `.kore` definition file.
    #[arg(long)]
    pub module: Option<String>,
    /// Optional KORE initial pattern file path or inline KORE pattern text to execute natively.
    #[arg(long)]
    pub pattern: Option<String>,
    /// Branch exploration mode (`single-path`, `final-states`, `all-states`).
    #[arg(long, value_enum, default_value_t = SearchModeArg::SinglePath)]
    pub search: SearchModeArg,
    /// Deterministic maximum rewrite steps.
    #[arg(long)]
    pub max_steps: Option<u64>,
    /// Deterministic maximum matching/simplification polls.
    #[arg(long)]
    pub max_polls: Option<u64>,
    /// Observational wall-clock deadline (for example `500ms`, `10s`, `2m`).
    #[arg(long, value_parser = parse_human_duration)]
    pub timeout: Option<Duration>,
    /// Enable dense rule-hit coverage collection.
    #[arg(long)]
    pub coverage: bool,
    /// Attach an external WebAssembly hook plugin (`NAME=PATH.wasm[:ENTRY]`, repeatable).
    #[arg(long = "wasm-hook", value_name = "NAME=PATH.wasm[:ENTRY]")]
    pub wasm_hooks: Vec<String>,
}

/// Command-line arguments for `kayo check`.
#[derive(Clone, Debug, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "CLI argument struct exposes independent boolean flags"
)]
pub struct CheckArgs {
    /// Path to hillclimb manifest (`hillclimb.toml`, `FLOW.toml`, or project directory).
    pub manifest: PathBuf,
    /// Optional unified CAS directory path.
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Optional canonical `kayo.lock` path to load and verify.
    #[arg(long)]
    pub lockfile: Option<PathBuf>,
    /// Optional packed `.zst` Tier-0 snapshot archive attached as a zero-subprocess lane evaluator.
    #[arg(long)]
    pub snapshot: Option<PathBuf>,
    /// Optional `MUTATIONS.toml` catalog to resolve and run through the mutation gate.
    #[arg(long)]
    pub mutations: Option<PathBuf>,
    /// Resolve all mutations in `--mutations` without running the baseline or mutants.
    #[arg(long, alias = "dry-run")]
    pub resolve_only: bool,
    /// With `--resolve-only`, also apply each mutation's edits and parse-check the mutated spec
    /// against the baseline grammar without running any cases.
    #[arg(long)]
    pub parse: bool,
    /// Profile per-symbol and per-rule poll attribution for a single matching case (ID, directory,
    /// or unambiguous substring) without consulting the poll cache.
    #[arg(long)]
    pub profile: Option<String>,
    /// Optional case-insensitive substring filter applied to mutation IDs and misunderstandings.
    #[arg(long)]
    pub mutation_filter: Option<String>,
    /// Optional comma-separated list of exact mutation IDs to execute.
    #[arg(long)]
    pub mutation_ids: Option<String>,
    /// Optional maximum number of mutations to include after filtering.
    #[arg(long)]
    pub mutation_limit: Option<usize>,
    /// Explicit parallel worker thread count (overrides `KAYO_WORKERS` and RAM/CPU auto-sizing).
    #[arg(long, value_parser = parse_positive_workers)]
    pub workers: Option<usize>,
    /// Free RAM headroom (in GiB) preserved when sizing worker threads from `/proc/meminfo` (capped at available CPUs).
    #[arg(long, default_value_t = DEFAULT_RESERVE_RAM_GIB)]
    pub reserve_ram_gib: u64,
    /// Optional override for the baseline execution poll bound.
    #[arg(long)]
    pub max_polls: Option<u64>,
    /// Optional override for the mutant poll work factor (default from manifest or `5`).
    #[arg(long)]
    pub work_factor: Option<u64>,
    /// Optional `.kayo/hints.json` killer-first cache file for mutation scheduling.
    #[arg(long)]
    pub hints: Option<PathBuf>,
    /// Evaluate every case for each mutant instead of stopping at the first kill.
    #[arg(long)]
    pub full: bool,
    /// Optional path to write a self-contained HTML gate report.
    #[arg(long)]
    pub report_html: Option<PathBuf>,
    /// Fail if any reachable assumed-total or underspecified rules are present.
    #[arg(long)]
    pub deny_assumed: bool,
    /// Optional comma-separated `.kayo` legs override for `.kayo`-backed `FLOW.toml` manifests.
    #[arg(long)]
    pub legs: Option<String>,
    /// Optional external JSONL oracle command override for `.kayo`-backed `FLOW.toml` manifests.
    #[arg(long)]
    pub oracle: Option<String>,
    /// Observational wall-clock deadline (for example `500ms`, `10s`, `2m`).
    #[arg(long, value_parser = parse_human_duration)]
    pub timeout: Option<Duration>,
}

/// Command-line arguments for `kayo mutate`.
#[derive(Debug, Args)]
pub struct MutateArgs {
    /// Path to `MUTATIONS.toml` catalog file.
    #[arg(long, default_value = "MUTATIONS.toml")]
    pub catalog: PathBuf,
    /// Path to corpus manifest (`kayo.toml`).
    #[arg(long, default_value = "kayo.toml")]
    pub manifest: PathBuf,
    /// Optional mutable search hints file (`.kayo/hints.json`) for killer-first ordering.
    #[arg(long)]
    pub hints: Option<PathBuf>,
    /// Optional packed `.zst` Tier-0 snapshot archive for dry-run verification or oracle comparison.
    #[arg(long)]
    pub snapshot: Option<PathBuf>,
    /// Optional case-insensitive substring filter applied to mutation IDs and misunderstandings.
    #[arg(long)]
    pub filter: Option<String>,
    /// Optional maximum number of mutations to include after filtering.
    #[arg(long)]
    pub limit: Option<usize>,
    /// Parse catalog, validate entries, verify on-disk source patching, and print stats without running cases.
    #[arg(long)]
    pub dry_run: bool,
    /// Output format (`text` or `json`).
    #[arg(long, value_enum, default_value_t = MutateFormat::Text)]
    pub format: MutateFormat,
    /// Optional serialized DSL `SemanticTheory` JSON file to enumerate pre-guard mutations.
    #[arg(long)]
    pub theory: Option<PathBuf>,
    /// Optional unified CAS directory path for warm mutant projection caching.
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Branch exploration mode (`single-path`, `final-states`, `all-states`).
    #[arg(long, value_enum, default_value_t = SearchModeArg::SinglePath)]
    pub search: SearchModeArg,
    /// Observational wall-clock deadline (for example `500ms`, `10s`, `2m`).
    #[arg(long, value_parser = parse_human_duration)]
    pub timeout: Option<Duration>,
    /// Fail if any reachable assumed-total or underspecified rules are present.
    #[arg(long)]
    pub deny_assumed: bool,
}

/// Command-line arguments for `kayo compare`.
#[derive(Debug, Args)]
pub struct CompareArgs {
    /// Path to corpus flow manifest.
    pub manifest: PathBuf,
    /// Optional unified CAS directory path.
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Branch exploration mode (`single-path`, `final-states`, `all-states`).
    #[arg(long, value_enum, default_value_t = SearchModeArg::SinglePath)]
    pub search: SearchModeArg,
    /// Observational wall-clock deadline (for example `500ms`, `10s`, `2m`).
    #[arg(long, value_parser = parse_human_duration)]
    pub timeout: Option<Duration>,
    /// Fail if any reachable assumed-total or underspecified rules are present.
    #[arg(long)]
    pub deny_assumed: bool,
}

/// Command-line arguments for `kayo coverage`.
#[derive(Debug, Args)]
pub struct CoverageArgs {
    /// Path to corpus flow manifest.
    pub manifest: PathBuf,
    /// Optional canonical `kayo.lock` path providing recorded assumption counts.
    #[arg(long)]
    pub lockfile: Option<PathBuf>,
    /// Dependency package names whose coverage is delegated (repeatable).
    #[arg(long = "delegate-package")]
    pub delegate_packages: Vec<String>,
    /// Dependency module names whose coverage is delegated (repeatable).
    #[arg(long = "delegate-module")]
    pub delegate_modules: Vec<String>,
    /// Fail if any reachable assumed-total or underspecified rules are present.
    #[arg(long)]
    pub deny_assumed: bool,
}

/// Command-line arguments for `kayo fuzz`.
#[derive(Debug, Args)]
pub struct FuzzArgs {
    /// Path to compiled bundle directory.
    pub bundle: PathBuf,
    /// Deterministic PRNG seed for differential fuzzing.
    #[arg(long, default_value_t = 0)]
    pub seed: u64,
    /// Maximum number of fuzzing iterations.
    #[arg(long, default_value_t = 100)]
    pub iterations: u64,
    /// Branch exploration mode (`single-path`, `final-states`, `all-states`).
    #[arg(long, value_enum, default_value_t = SearchModeArg::SinglePath)]
    pub search: SearchModeArg,
    /// Observational wall-clock deadline (for example `500ms`, `10s`, `2m`).
    #[arg(long, value_parser = parse_human_duration)]
    pub timeout: Option<Duration>,
}

/// Command-line arguments for `kayo gc`.
#[derive(Debug, Args)]
pub struct GcArgs {
    /// Path to the unified CAS directory to garbage-collect.
    #[arg(long)]
    pub cache_dir: PathBuf,
    /// Active `kayo.lock` files whose referenced artifact digests must be retained (repeatable).
    #[arg(long = "active-lockfile")]
    pub active_lockfiles: Vec<PathBuf>,
    /// Active JSON digest-list files whose digests must be retained (repeatable).
    #[arg(long = "active-digest-list")]
    pub active_digest_lists: Vec<PathBuf>,
    /// Compute and report reclaimable entries without deleting blobs or modifying the store.
    #[arg(long)]
    pub dry_run: bool,
    /// Explicitly allow sweeping when no active roots, ref tables, or GC roots exist.
    #[arg(long)]
    pub all: bool,
}

/// Command-line arguments for `kayo render`.
#[derive(Debug, Args)]
pub struct RenderArgs {
    /// Path to corpus flow manifest.
    pub manifest: PathBuf,
    /// Optional canonical `kayo.lock` path to include in the rendered summary.
    #[arg(long)]
    pub lockfile: Option<PathBuf>,
    /// Output rendering format (`markdown` or `json`).
    #[arg(long, value_enum, default_value_t = RenderFormat::Markdown)]
    pub format: RenderFormat,
}

/// Command-line arguments for `kayo daemon`.
#[derive(Debug, Args)]
pub struct DaemonArgs {
    /// Optional default unified CAS directory for daemon `gc` requests.
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
}

/// Command-line arguments for `kayo bench`.
#[derive(Debug, Args)]
pub struct BenchArgs {
    /// Optional case-insensitive substring filter matching benchmark code, id, or operation.
    #[arg(long)]
    pub filter: Option<String>,
    /// List registered benchmarks and targets without executing any engine.
    #[arg(long)]
    pub list: bool,
    /// Explicit semantics name filter (validated against the benchmark allowlist).
    #[arg(long)]
    pub semantics: Option<String>,
    /// Engine mode used when executing benchmarks (`kayo` or `command`).
    #[arg(long, value_enum, default_value_t = BenchEngineKind::Kayo)]
    pub engine: BenchEngineKind,
    /// Executable binary path to measure (when omitted, displays the filtered registry).
    #[arg(long)]
    pub binary: Option<PathBuf>,
    /// Extra arguments passed to the benchmarked executable (repeatable).
    #[arg(long = "arg")]
    pub extra_args: Vec<String>,
    /// Digest representing the benchmark input corpus for prepared-key hashing.
    #[arg(long, default_value = "none")]
    pub input_digest: String,
}

/// Command-line arguments for `kayo oracle`.
#[derive(Debug, Args)]
pub struct OracleArgs {
    /// Oracle tier (`cached` default; live Reference-K requires explicit `ref-k-live`).
    #[arg(long, value_enum, default_value_t = OracleTier::Cached)]
    pub tier: OracleTier,
    /// Path to a native corpus directory containing `answers*`, pin files, `kink.lock`, or `snapshots/`.
    #[arg(long)]
    pub corpus: Option<PathBuf>,
    /// Optional packed `.zst` Tier-0 snapshot archive (for example `snapshots/ref-k-7.1.337.zst`).
    #[arg(long)]
    pub snapshot: Option<PathBuf>,
    /// Path to Kayo's permanent no-TTL Reference-K cache directory.
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Optional read-only path to a legacy `k-rust` `reference-outputs/v1` cache directory.
    #[arg(long)]
    pub legacy_cache_dir: Option<PathBuf>,
    /// Optional frozen `definition.kore` file to digest and verify.
    #[arg(long)]
    pub frozen_definition: Option<PathBuf>,
    /// Optional expected BLAKE3 hex digest for `--frozen-definition`.
    #[arg(long)]
    pub expected_definition_digest: Option<String>,
    /// Optional `request_sha256` to look up inside the loaded Tier-0 corpus snapshot.
    #[arg(long)]
    pub request: Option<String>,
    /// Optional Reference-K tool (`kompile`, `krun`, `kprove`, `kore-exec`) to resolve via cache.
    #[arg(long)]
    pub tool: Option<String>,
    /// Executable path for `--tool` (only spawned when `--tier ref-k-live` is active).
    #[arg(long)]
    pub tool_program: Option<PathBuf>,
    /// Pinned Reference-K version included in permanent cache keys.
    #[arg(long, default_value = "7.1.337")]
    pub ref_k_version: String,
    /// Input content digest included in permanent cache keys for `--tool`.
    #[arg(long, default_value = "none")]
    pub input_digest: String,
    /// Canonical arguments passed to `--tool` (repeatable).
    #[arg(long = "arg")]
    pub tool_args: Vec<String>,
}

/// Command-line arguments for `kayo kore migrate-corpus`.
#[derive(Debug, Args)]
pub struct MigrateCorpusArgs {
    /// Legacy `k-rust` native corpus directory (for example `k-rust/krs/semantics/kore/native`).
    #[arg(long)]
    pub source: PathBuf,
    /// Destination Kayo semantics directory (for example `kayo/semantics/kore`).
    #[arg(long)]
    pub dest: PathBuf,
    /// Report file counts, skipped sidecars, and snapshot compression without writing anything.
    #[arg(long)]
    pub dry_run: bool,
}

/// Pure Core IR inspection.
#[derive(Debug, Subcommand)]
pub enum CoreCommand {
    /// Print canonical typed core for a pure Kayo file.
    Dump {
        /// Input .kayo file.
        file: PathBuf,
    },
}

/// Top-level Kayo subcommands.
#[derive(Debug, Subcommand)]
pub enum Command {
    /// Inspect the lowered pure core.
    #[command(subcommand)]
    Core(CoreCommand),
    /// Generate and optionally check a concrete machine trace bridge.
    Certify(certify_cmd::CertifyArgs),
    /// Emit, build, audit and freeze Lean proof projects.
    #[command(subcommand)]
    Lean(lean_cmd::LeanCommand),
    /// Hillclimb a `hillclimb.toml` (or `FLOW.toml`) specification: parity, coverage, mutations, proofs, `--next`, `--gate`, and HTML report.
    Hillclimb(Box<HillclimbArgs>),
    /// Manage content-hashed corpus sign-offs and waivers in `REVIEW.toml`.
    Review(Box<ReviewArgs>),
    /// Fast check of a `hillclimb.toml` (or `FLOW.toml`) manifest against expectations and optional `--mutations`.
    Check(Box<CheckArgs>),
    /// Explain a canonical Kayo diagnostic refusal code (or `--list` all registered codes).
    Explain(explain_cmd::ExplainArgs),
    /// Format `.kayo` source files with self-checking CST, token-spelling, comment, and idempotence verification.
    Fmt(fmt_cmd::FmtArgs),
    /// Launch the Kayo LSP 3.17 language server over stdio (supports `--spec <spec.kayo>` for any user grammar DSL).
    Lsp(lsp_cmd::LspArgs),
    /// 1-shot structured semantic, diagnostic, symbol, hover, blast-radius, and Z3 proof inspection for humans & AI agents.
    Inspect(lsp_cmd::InspectArgs),
    /// Semantic declaration-level diff over `DefDigest { I, S, T }` and transitive reverse-cone blast radius.
    Diff(diff_cmd::DiffArgs),
    /// Execute a `.kayo` file, `kayo.toml` project, or compiled KORE bundle.
    Run(Box<RunArgs>),
    /// Build specification artifacts (`--target all|wit|editor|wasm-component`).
    Build(Box<BuildArgs>),
    /// KORE & KORE-in-K corpus tools (`parse`, `validate`, `transform`, `census`, `corpus-boundary`, `coherence`, `rulings`, `expect`, `migrate-corpus`, …).
    Kore(Box<KoreArgs>),
    /// Direct `.kayo` language commands (`prove`, `compare`, `adapter`, `componentize`, `run-component`, …).
    Dsl(Box<DslArgs>),
    /// Compile a `.k` or `.kayo` definition into a unified binary bundle and/or standard KORE.
    #[command(hide = true)]
    Compile(Box<CompileArgs>),
    /// Run mutation testing campaigns.
    #[command(hide = true)]
    Mutate(Box<MutateArgs>),
    /// Compare evaluators across a corpus using named projections.
    #[command(hide = true)]
    Compare(Box<CompareArgs>),
    /// Inspect rule coverage and coverage delegation reports.
    #[command(hide = true)]
    Coverage(Box<CoverageArgs>),
    /// Run differential fuzzing against a compiled specification.
    #[command(hide = true)]
    Fuzz(Box<FuzzArgs>),
    /// Garbage-collect unreachable entries from the unified artifact store (locked, fail-closed).
    #[command(hide = true)]
    Gc(Box<GcArgs>),
    /// Render reports or coverage summaries.
    #[command(hide = true)]
    Render(Box<RenderArgs>),
    /// Start the persistent warm JSONL workspace daemon over stdin/stdout.
    #[command(hide = true)]
    Daemon(Box<DaemonArgs>),
    /// Run the `kbench` wall-time, peak-RSS, and binary-size benchmark harness.
    #[command(hide = true)]
    Bench(Box<BenchArgs>),
    /// Run the three-tier differential equivalence oracle (alias for `kayo kore oracle`).
    #[command(hide = true)]
    Oracle(Box<OracleArgs>),
}

#[derive(Debug, Serialize)]
struct CompileSummaryReport {
    main_module: String,
    definition_digest: String,
    sentence_count: u32,
    module_count: usize,
    used_hooks: usize,
    bundle_dir: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    kore_output: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    theory_digest: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    warnings: Vec<String>,
    emit_standard_kore: bool,
    verified: bool,
    total_micros: u64,
    stages: Vec<TelemetryEvent>,
}

#[derive(Debug, Serialize)]
struct DslCheckReport {
    file: PathBuf,
    module: String,
    world1_digest: String,
    kore_digest: String,
    type_count: usize,
    function_count: usize,
    machine_count: usize,
    rule_count: usize,
    sentence_count: usize,
    clean: bool,
    unresolved_overlaps: Vec<String>,
    proven_disjoint_count: usize,
    total_micros: u64,
}

#[derive(Debug, Serialize)]
struct DslMutationEntry {
    id: String,
    mutated_digest: String,
}

#[derive(Debug, Serialize)]
struct DslMutationsReport {
    file: PathBuf,
    world1_digest: String,
    rule_count: usize,
    mutation_count: usize,
    parse_micros: u64,
    generation_micros: u64,
    mutations: Vec<DslMutationEntry>,
}

#[derive(Debug, Serialize)]
struct KoreOperationReport {
    action: &'static str,
    kind: &'static str,
    file: PathBuf,
    digest: Option<String>,
    module_count: Option<usize>,
    sentence_count: Option<usize>,
    valid: Option<bool>,
    text: Option<String>,
}

#[derive(Debug, Serialize)]
struct RunSummaryReport {
    bundle_dir: PathBuf,
    main_module: String,
    definition_digest: String,
    sentence_count: u32,
    search_mode: SearchModeArg,
    max_steps: Option<u64>,
    max_polls: Option<u64>,
    timeout_millis: Option<u64>,
    coverage_enabled: bool,
    pattern: Option<String>,
    pattern_digest: Option<String>,
    request_cache_key: Option<String>,
    results: Vec<String>,
    steps: Option<u64>,
    polls: Option<u64>,
    stop_reason: Option<StopReason>,
    hit_rules: Option<Vec<u32>>,
    total_micros: u64,
}

#[derive(Debug, Serialize)]
struct SnapshotCheckSummary {
    archive_path: PathBuf,
    checksum: String,
    archive_entries: usize,
    unique_requests: usize,
    checks_evaluated: usize,
    total_cases: usize,
    passed: usize,
    failed: usize,
    waived: usize,
    inconclusive: usize,
    cache_hits: usize,
    cache_misses: usize,
}

#[derive(Debug, Serialize)]
struct FlowCheckCommandReport {
    manifest: PathBuf,
    wall_ms: u64,
    compile_ms: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    baseline: Option<FlowGateReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutation_resolution: Option<MutationResolutionReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutation_parse: Option<MutationParseReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutations: Option<MutationGateReport>,
}

#[derive(Debug, Serialize)]
struct CheckCommandReport {
    manifest: PathBuf,
    discovered_cases: usize,
    checks: usize,
    properties: usize,
    projections: usize,
    cache_entries: Option<usize>,
    lockfile_loaded: bool,
    lockfile_entries: usize,
    reachable_assumed_totals: u64,
    reachable_underspecified: u64,
    deny_assumed: bool,
    timeout_millis: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    snapshot: Option<SnapshotCheckSummary>,
}

#[derive(Debug, Serialize)]
struct MutantPatchFailure {
    mutation_id: String,
    file: PathBuf,
    reason: String,
}

#[derive(Debug, Serialize)]
struct MutateDryRunReport {
    catalog: PathBuf,
    manifest: PathBuf,
    dry_run: bool,
    total_catalog_mutations: usize,
    selected_mutations: usize,
    stats: MutationCatalogStats,
    patch_verified: usize,
    patch_failures: Vec<MutantPatchFailure>,
    discovered_cases: Option<usize>,
    snapshot_entries: Option<usize>,
    hints_loaded: bool,
    theory_mutations: Vec<String>,
}

#[derive(Debug, Serialize)]
struct MutateCampaignOutput {
    catalog: PathBuf,
    manifest: PathBuf,
    dry_run: bool,
    total_catalog_mutations: usize,
    selected_mutations: usize,
    stats: MutationCatalogStats,
    discovered_cases: usize,
    snapshot_entries: Option<usize>,
    hints_path: Option<PathBuf>,
    cache_entries: Option<usize>,
    theory_mutations: Vec<String>,
    search_mode: SearchModeArg,
    deny_assumed: bool,
    timeout_millis: Option<u64>,
    campaign: MutationCampaignReport,
}

#[derive(Debug, Serialize)]
struct CompareCommandReport {
    manifest: PathBuf,
    discovered_cases: usize,
    projections: Vec<String>,
    checks: Vec<String>,
    properties: Vec<String>,
    cache_entries: Option<usize>,
    search_mode: SearchModeArg,
    deny_assumed: bool,
    timeout_millis: Option<u64>,
}

#[derive(Debug, Serialize)]
struct FuzzCommandReport {
    bundle_dir: PathBuf,
    main_module: String,
    definition_digest: String,
    sentence_count: u32,
    seed: u64,
    iterations: u64,
    search_mode: SearchModeArg,
    timeout_millis: Option<u64>,
}

#[derive(Debug, Serialize)]
struct RenderSummaryReport {
    manifest: PathBuf,
    spec_main_module: Option<String>,
    discovered_cases: usize,
    checks: usize,
    properties: usize,
    lockfile_loaded: bool,
    lock_run_entries: usize,
    lock_coverage_entries: usize,
    lock_compare_entries: usize,
    lock_query_entries: usize,
    reachable_assumed_totals: u64,
    reachable_underspecified: u64,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match dispatch(&cli) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(err) => {
            if let CliError::Lang(lang_err) = &err {
                if cli.json {
                    if let Ok(json) = serde_json::to_string_pretty(&lang_err.to_diagnostic()) {
                        eprintln!("{json}");
                        return ExitCode::FAILURE;
                    }
                } else {
                    let styled = io::IsTerminal::is_terminal(&io::stderr());
                    eprintln!("{}", render_lang_error(lang_err, styled));
                    return ExitCode::FAILURE;
                }
            }
            eprintln!("kayo error: {err}");
            ExitCode::FAILURE
        }
    }
}

#[expect(clippy::too_many_lines, reason = "one arm per top-level command")]
fn dispatch(cli: &Cli) -> Result<bool, CliError> {
    match &cli.command {
        Command::Core(CoreCommand::Dump { file }) => {
            let compiled = compile_project_or_path(file)?;
            let dump = kayo_dsl::lang::core_dump::dump_pure_core(&compiled.core)
                .map_err(|reason| CliError::InvalidArgument(format!("pure core dump: {reason}")))?;
            print!("{dump}");
            Ok(true)
        }
        Command::Lean(cmd) => lean_cmd::run(cmd),
        Command::Certify(args) => certify_cmd::run(args),
        Command::Hillclimb(args) => {
            let (clean, rendered) = audit_cmd::run_dsl_audit(&audit_cmd::AuditCmdParams {
                target: &args.target,
                legs: args.legs.as_deref(),
                fast: args.fast,
                object_legs: args.object_legs.as_deref(),
                jobs: args.jobs,
                no_cache: args.no_cache,
                next: args.next,
                next_limit: args.next_limit,
                gate: args.gate,
                no_mutations: args.no_mutations,
                no_prove: args.no_prove,
                per_spec_mutants: args.per_spec_mutants,
                html_out: args.html.as_deref(),
                serve: args.serve,
                port: args.port,
                json_output: cli.json,
            })?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Review(args) => {
            let (clean, rendered) = audit_cmd::run_dsl_review(&args.target, &args.action, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Build(args) => {
            let (clean, rendered) = run_build(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Compile(args) => {
            let rendered = run_compile(args, cli.json)?;
            print!("{rendered}");
            Ok(true)
        }
        Command::Dsl(args) => {
            let (clean, rendered) = run_dsl(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Kore(args) => {
            let (clean, rendered) = dispatch_kore(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Run(args) => {
            if is_kayo_spec_target(&args.bundle) {
                let (clean, rendered) = run_dsl_run(&args.bundle, "core-eval", cli.json)?;
                print!("{rendered}");
                return Ok(clean);
            }
            let rendered = run_symbolic(args, cli.json)?;
            print!("{rendered}");
            Ok(true)
        }
        Command::Check(args) => {
            let (clean, rendered) = run_check(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Explain(args) => {
            let (clean, rendered) = explain_cmd::run(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Fmt(args) => {
            let (clean, rendered) = fmt_cmd::run(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Lsp(args) => {
            lsp_cmd::run_lsp(args)?;
            Ok(true)
        }
        Command::Inspect(args) => {
            let (clean, rendered) = lsp_cmd::run_inspect(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Diff(args) => {
            let (clean, rendered) = diff_cmd::run(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Mutate(args) => {
            let (clean, rendered) = run_mutate(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Compare(args) => {
            let rendered = run_compare(args, cli.json)?;
            print!("{rendered}");
            Ok(true)
        }
        Command::Coverage(args) => {
            let rendered = run_coverage(args, cli.json)?;
            print!("{rendered}");
            Ok(true)
        }
        Command::Fuzz(args) => {
            let rendered = run_fuzz(args, cli.json)?;
            print!("{rendered}");
            Ok(true)
        }
        Command::Gc(args) => {
            let rendered = run_gc(args, cli.json)?;
            print!("{rendered}");
            Ok(true)
        }
        Command::Render(args) => {
            let rendered = run_render(args, cli.json)?;
            print!("{rendered}");
            Ok(true)
        }
        Command::Daemon(args) => {
            run_daemon(args)?;
            Ok(true)
        }
        Command::Bench(args) => Ok(run_bench(args, cli.json)?),
        Command::Oracle(args) => {
            run_oracle(args, cli.json)?;
            Ok(true)
        }
    }
}

fn is_kayo_source(path: &Path) -> bool {
    path.extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
}

fn is_kayo_spec_target(path: &Path) -> bool {
    is_kayo_source(path)
        || path.file_name().is_some_and(|n| n == "kayo.toml")
        || (path.is_dir() && path.join("kayo.toml").is_file())
}

fn run_build(args: &BuildArgs, json_output: bool) -> Result<(bool, String), CliError> {
    match args.emit_target {
        BuildTargetArg::All => run_dsl_emit(&args.target, args.out.as_deref(), args.mutants, json_output),
        BuildTargetArg::Wit => run_dsl_wit(&args.target, args.out.as_deref(), json_output),
        BuildTargetArg::Editor => {
            let out_dir = args.out.clone().unwrap_or_else(|| PathBuf::from("editors"));
            run_dsl_editor_bundle(&args.target, &out_dir, args.ext.as_deref(), json_output)
        }
        BuildTargetArg::WasmComponent => {
            let out_file = args
                .out
                .clone()
                .unwrap_or_else(|| PathBuf::from("spec.component.wasm"));
            run_dsl_build_component(
                &args.target,
                &out_file,
                args.test.as_deref(),
                args.strip_mocks,
                json_output,
            )
        }
    }
}

fn has_kore_extension(path: &Path) -> bool {
    path.extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
}

fn resolve_kayo_outputs(args: &CompileArgs) -> (Option<PathBuf>, Option<PathBuf>) {
    let kore_output = args
        .out
        .as_ref()
        .filter(|path| has_kore_extension(path) || args.bundle.is_some())
        .cloned();
    let bundle_dir = args.bundle.clone().or_else(|| {
        args.out
            .as_ref()
            .filter(|path| !has_kore_extension(path))
            .cloned()
    });
    (kore_output, bundle_dir)
}

fn run_compile(args: &CompileArgs, json_output: bool) -> Result<String, CliError> {
    if is_kayo_source(&args.file) {
        return run_compile_kayo(args, json_output);
    }
    if has_kore_extension(&args.file) {
        return run_compile_kore(args, json_output);
    }

    let Some(main_module) = args.main_module.clone() else {
        return Err(CliError::PolicyViolation(
            "--main-module is required when compiling `.k` files".to_owned(),
        ));
    };
    let options = CompileOptions {
        main_file: args.file.clone(),
        main_module,
        syntax_module: args.syntax_module.clone(),
        include_dirs: args.include_dirs.clone(),
        emit_standard_kore: args.emit_standard_kore,
    };
    let telemetry = CollectingTelemetrySink::new();
    let workspace = CompiledWorkspace::compile_from_disk(&options, &telemetry)?;
    let bundle_dir = args.bundle.clone().or_else(|| args.out.clone());

    let manifest = if let Some(out_dir) = &bundle_dir {
        let write_opts = BundleWriteOptions {
            emit_standard_kore: args.emit_standard_kore,
            verify_roundtrip: args.verify,
            ..BundleWriteOptions::default()
        };
        workspace.bundle().save_with_telemetry(
            out_dir,
            Some(workspace.cold_provenance()),
            write_opts,
            &telemetry,
        )?
    } else {
        if args.verify {
            workspace.bundle().verify_roundtrip()?;
        }
        workspace.bundle().manifest.clone()
    };

    let report = CompileSummaryReport {
        main_module: manifest.main_module,
        definition_digest: manifest.definition_digest.to_string(),
        sentence_count: manifest.sentence_count,
        module_count: workspace.definition().modules.len(),
        used_hooks: manifest.used_hooks.len(),
        bundle_dir,
        kore_output: None,
        theory_digest: None,
        warnings: Vec::new(),
        emit_standard_kore: manifest.has_standard_kore,
        verified: args.verify,
        total_micros: telemetry.total_micros(),
        stages: telemetry.snapshot(),
    };
    render_compile_report(&report, json_output)
}

fn resolve_kore_main_module(
    definition: &kayo_kore::Definition,
    explicit: Option<&str>,
) -> Result<String, CliError> {
    if let Some(name) = explicit {
        if definition
            .modules
            .iter()
            .any(|module| module.name.as_str() == name)
        {
            return Ok(name.to_owned());
        }
        return Err(CliError::InvalidArgument(format!(
            "module `{name}` not found in KORE definition"
        )));
    }
    if let Some(module) = definition
        .modules
        .iter()
        .find(|module| module.attributes.find_by_symbol("main").is_some())
    {
        return Ok(module.name.as_str().to_owned());
    }
    definition
        .modules
        .last()
        .map(|module| module.name.as_str().to_owned())
        .ok_or_else(|| {
            CliError::InvalidArgument("KORE definition contains no modules".to_owned())
        })
}

fn load_bundle_from_kore_file(
    path: &Path,
    explicit_module: Option<&str>,
    telemetry: &CollectingTelemetrySink,
) -> Result<CompiledBundle, CliError> {
    let parse_timer = StageTimer::start(telemetry, "kore.parse");
    let source = fs::read_to_string(path)?;
    let definition = parse_definition(&source)?;
    let _ = parse_timer.finish();

    let main_module = resolve_kore_main_module(&definition, explicit_module)?;
    let build_timer = StageTimer::start(telemetry, "bundle.build");
    let bundle = CompiledBundle::build(main_module, definition, Vec::new(), Vec::new(), Vec::new())?;
    let _ = build_timer.finish();
    Ok(bundle)
}

fn run_compile_kore(args: &CompileArgs, json_output: bool) -> Result<String, CliError> {
    let telemetry = CollectingTelemetrySink::new();
    let bundle = load_bundle_from_kore_file(&args.file, args.main_module.as_deref(), &telemetry)?;
    let bundle_dir = args.bundle.clone().or_else(|| args.out.clone());
    let module_count = bundle.payload.definition.modules.len();

    let manifest = if let Some(out_dir) = &bundle_dir {
        let write_opts = BundleWriteOptions {
            emit_standard_kore: args.emit_standard_kore,
            verify_roundtrip: args.verify,
            ..BundleWriteOptions::default()
        };
        bundle.save_with_telemetry(out_dir, None, write_opts, &telemetry)?
    } else {
        if args.verify {
            bundle.verify_roundtrip()?;
        }
        bundle.manifest.clone()
    };

    let report = CompileSummaryReport {
        main_module: manifest.main_module,
        definition_digest: manifest.definition_digest.to_string(),
        sentence_count: manifest.sentence_count,
        module_count,
        used_hooks: manifest.used_hooks.len(),
        bundle_dir,
        kore_output: None,
        theory_digest: None,
        warnings: Vec::new(),
        emit_standard_kore: manifest.has_standard_kore,
        verified: args.verify,
        total_micros: telemetry.total_micros(),
        stages: telemetry.snapshot(),
    };
    render_compile_report(&report, json_output)
}

fn run_compile_kayo(args: &CompileArgs, json_output: bool) -> Result<String, CliError> {
    let telemetry = CollectingTelemetrySink::new();

    let compile_timer = StageTimer::start(&telemetry, "dsl.compile");
    let compiled = compile_project_or_path(&args.file)?;
    let _ = compile_timer.finish();

    let warnings = compiled.core.overlaps.check(args.allow_incomplete)?;

    let kore_file = compiled
        .symbolic
        .files
        .iter()
        .find(|f| f.path == "definition.kore")
        .ok_or_else(|| {
            CliError::InvalidArgument("SymbolicBackend did not emit definition.kore".to_owned())
        })?;

    let validate_timer = StageTimer::start(&telemetry, "kore.validate");
    let definition = parse_definition(&kore_file.contents)?;
    validate_definition(&definition)?;
    let _ = validate_timer.finish();

    let main_module = resolve_kore_main_module(&definition, args.main_module.as_deref())?;
    let module_count = definition.modules.len();

    let bundle_timer = StageTimer::start(&telemetry, "bundle.build");
    let bundle = CompiledBundle::build(main_module, definition, Vec::new(), Vec::new(), Vec::new())?;
    let _ = bundle_timer.finish();

    let (kore_output, bundle_dir) = resolve_kayo_outputs(args);
    if let Some(kore_path) = &kore_output {
        if let Some(parent) = kore_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(kore_path, &kore_file.contents)?;
    }

    let manifest = if let Some(out_dir) = &bundle_dir {
        let write_opts = BundleWriteOptions {
            emit_standard_kore: args.emit_standard_kore,
            verify_roundtrip: args.verify,
            ..BundleWriteOptions::default()
        };
        bundle.save_with_telemetry(out_dir, None, write_opts, &telemetry)?
    } else {
        if args.verify {
            bundle.verify_roundtrip()?;
        }
        bundle.manifest.clone()
    };

    let report = CompileSummaryReport {
        main_module: manifest.main_module,
        definition_digest: manifest.definition_digest.to_string(),
        sentence_count: manifest.sentence_count,
        module_count,
        used_hooks: manifest.used_hooks.len(),
        bundle_dir,
        kore_output,
        theory_digest: Some(compiled.core.semantic_digest),
        warnings,
        emit_standard_kore: manifest.has_standard_kore,
        verified: args.verify,
        total_micros: telemetry.total_micros(),
        stages: telemetry.snapshot(),
    };
    render_compile_report(&report, json_output)
}

fn render_compile_report(
    report: &CompileSummaryReport,
    json_output: bool,
) -> Result<String, CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "compiled {} ({} modules, {} sentences, digest {}) in {} us",
        report.main_module,
        report.module_count,
        report.sentence_count,
        report.definition_digest,
        report.total_micros
    );
    if let Some(kore_path) = &report.kore_output {
        let _ = writeln!(out, "kore: {}", kore_path.display());
    }
    if let Some(dir) = &report.bundle_dir {
        let _ = writeln!(out, "bundle: {}", dir.display());
    }
    for warning in &report.warnings {
        let _ = writeln!(out, "warning: {warning}");
    }
    for stage in &report.stages {
        match stage.count {
            Some(count) => {
                let _ = writeln!(
                    out,
                    "  stage {}: {} us (count={count})",
                    stage.stage, stage.duration_micros
                );
            }
            None => {
                let _ = writeln!(out, "  stage {}: {} us", stage.stage, stage.duration_micros);
            }
        }
    }
    Ok(out)
}

fn run_dsl(args: &DslArgs, json_output: bool) -> Result<(bool, String), CliError> {
    match &args.action {
        DslAction::Check { file } => run_dsl_check(file, json_output),
        DslAction::Mutations { file } => run_dsl_mutations(file, json_output),
        DslAction::Emit {
            file,
            out_dir,
            mutants,
        } => run_dsl_emit(file, out_dir.as_deref(), *mutants, json_output),
        DslAction::Wit { target, out } => run_dsl_wit(target, out.as_deref(), json_output),
        DslAction::EditorBundle { target, out, ext } => {
            run_dsl_editor_bundle(target, out, ext.as_deref(), json_output)
        }
        DslAction::Componentize { input, out } => {
            run_dsl_componentize(input, out, json_output)
        }
        DslAction::BuildComponent {
            target,
            out,
            test,
            strip_mocks,
        } => run_dsl_build_component(target, out, test.as_deref(), *strip_mocks, json_output),
        DslAction::RunComponent {
            component,
            hooks,
            fuel,
        } => run_dsl_run_component(component, hooks, *fuel, json_output),
        DslAction::Run { target, legs } => run_dsl_run(target, legs, json_output),
        DslAction::Compare {
            target,
            legs,
            oracle,
            properties,
            mutations,
            per_spec_mutants,
        } => run_dsl_compare(
            target,
            legs,
            oracle.as_deref(),
            *properties,
            *mutations,
            *per_spec_mutants,
            json_output,
        ),
        DslAction::Prove { target } => run_dsl_prove(target, json_output),
        DslAction::Adapter { leg } => run_dsl_adapter(leg),
        DslAction::Audit {
            target,
            legs,
            fast,
            next,
            next_limit,
            gate,
            no_mutations,
            no_prove,
            per_spec_mutants,
            html,
            serve,
            port,
        } => audit_cmd::run_dsl_audit(&audit_cmd::AuditCmdParams {
            target,
            legs: legs.as_deref(),
            fast: *fast,
            object_legs: None,
            jobs: None,
            no_cache: false,
            next: *next,
            next_limit: *next_limit,
            gate: *gate,
            no_mutations: *no_mutations,
            no_prove: *no_prove,
            per_spec_mutants: *per_spec_mutants,
            html_out: html.as_deref(),
            serve: *serve,
            port: *port,
            json_output,
        }),
        DslAction::Review { target, action } => {
            audit_cmd::run_dsl_review(target, action, json_output)
        }
    }
}

fn run_dsl_check(file: &Path, json_output: bool) -> Result<(bool, String), CliError> {
    let start = Instant::now();
    let compiled = compile_project_or_path(file)?;

    let kore_file = compiled
        .symbolic
        .files
        .iter()
        .find(|f| f.path == "definition.kore")
        .ok_or_else(|| {
            CliError::InvalidArgument("SymbolicBackend did not emit definition.kore".to_owned())
        })?;
    let definition = parse_definition(&kore_file.contents)?;
    validate_definition(&definition)?;

    let module = resolve_kore_main_module(&definition, None)?;
    let kore_digest = digest_definition(&definition).to_string();
    let sentence_count: usize = definition.modules.iter().map(|m| m.sentences.len()).sum();
    let rule_count: usize = compiled.core.machines.iter().map(|m| m.rules.len()).sum();
    let clean = compiled.core.overlaps.unresolved.is_empty();

    let report = DslCheckReport {
        file: file.to_path_buf(),
        module,
        world1_digest: compiled.core.semantic_digest,
        kore_digest,
        type_count: compiled.core.structs.len() + compiled.core.enums.len(),
        function_count: compiled.core.fns.len(),
        machine_count: compiled.core.machines.len(),
        rule_count,
        sentence_count,
        clean,
        unresolved_overlaps: compiled.core.overlaps.unresolved,
        proven_disjoint_count: compiled.core.overlaps.proven_disjoint,
        total_micros: duration_micros_u64(start.elapsed()),
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }

    let mut out = String::new();
    let status = if report.clean { "ok" } else { "issues" };
    let _ = writeln!(
        out,
        "dsl check {} (module {}): {status}",
        report.file.display(),
        report.module
    );
    let _ = writeln!(
        out,
        "  counts: {} types, {} fns, {} machines, {} rules ({} KORE sentences)",
        report.type_count,
        report.function_count,
        report.machine_count,
        report.rule_count,
        report.sentence_count
    );
    let _ = writeln!(out, "  kore_digest: {}", report.kore_digest);
    let _ = writeln!(out, "  world1_digest: {}", report.world1_digest);
    let _ = writeln!(
        out,
        "  disjoint_pairs: {} proven, {} unresolved",
        report.proven_disjoint_count,
        report.unresolved_overlaps.len()
    );
    let _ = writeln!(out, "  elapsed: {} us", report.total_micros);
    for ov in &report.unresolved_overlaps {
        let _ = writeln!(out, "  overlap: {ov}");
    }
    Ok((clean, out))
}

fn run_dsl_mutations(file: &Path, json_output: bool) -> Result<(bool, String), CliError> {
    let parse_start = Instant::now();
    let compiled = compile_project_or_path(file)?;
    let parse_micros = duration_micros_u64(parse_start.elapsed());

    let gen_start = Instant::now();
    let generated = generate_core_mutants(&compiled.core, 256);
    let generation_micros = duration_micros_u64(gen_start.elapsed());

    let rule_count: usize = compiled.core.machines.iter().map(|m| m.rules.len()).sum();
    let mutations: Vec<DslMutationEntry> = generated
        .into_iter()
        .map(|(id, mutated)| DslMutationEntry {
            id,
            mutated_digest: mutated.compute_world1_digest(),
        })
        .collect();

    let report = DslMutationsReport {
        file: file.to_path_buf(),
        world1_digest: compiled.core.semantic_digest,
        rule_count,
        mutation_count: mutations.len(),
        parse_micros,
        generation_micros,
        mutations,
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((true, out));
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "dsl mutations {}: {} mutations from {} rules (parse: {} us, generate: {} us)",
        report.file.display(),
        report.mutation_count,
        report.rule_count,
        report.parse_micros,
        report.generation_micros
    );
    for entry in &report.mutations {
        let _ = writeln!(out, "  {} (digest={})", entry.id, entry.mutated_digest);
    }
    Ok((true, out))
}

fn run_dsl_emit(
    file: &Path,
    out_dir: Option<&Path>,
    mutants: usize,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let start = Instant::now();
    let report = emit_spec_path_to_dir(file, out_dir, mutants)?;
    let elapsed_us = duration_micros_u64(start.elapsed());
    let clean = report.unresolved_overlap_count == 0;

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }

    let mut out = String::new();
    let status = if clean { "ok" } else { "overlaps" };
    let _ = writeln!(out, "dsl emit {}: {status}", file.display());
    let _ = writeln!(out, "  digest: {}", report.digest);
    let _ = writeln!(
        out,
        "  counts: {} types, {} fns, {} machines, {} rules, {} spec items",
        report.type_count,
        report.function_count,
        report.machine_count,
        report.rule_count,
        report.spec_item_count
    );
    let _ = writeln!(
        out,
        "  overlaps: {} unresolved, {} proven-disjoint",
        report.unresolved_overlap_count, report.proven_disjoint_count
    );
    for pair in &report.unresolved_overlaps {
        let _ = writeln!(out, "    overlap: {pair}");
    }
    let _ = writeln!(
        out,
        "  backends: {} native, {} symbolic, {} lean, {} tooling files (mutants: {})",
        report.native_files.len(),
        report.symbolic_files.len(),
        report.lean_files.len(),
        report.tooling_files.len(),
        report.mutant_count
    );
    if let Some(dir) = out_dir {
        let _ = writeln!(out, "  out_dir: {}", dir.display());
    }
    let _ = writeln!(out, "  elapsed: {elapsed_us} us");
    Ok((clean, out))
}

fn run_dsl_editor_bundle(
    target: &Path,
    out_dir: &Path,
    ext: Option<&str>,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let files = emit_editor_bundles_for_path(target, out_dir, ext)?;
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "target": target.display().to_string(),
            "out_dir": out_dir.display().to_string(),
            "file_count": files.len(),
            "files": files,
        }))?;
        out.push('\n');
        return Ok((true, out));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "wrote {} editor bundle files to {}",
        files.len(),
        out_dir.display()
    );
    for f in &files {
        let _ = writeln!(out, "  {f}");
    }
    Ok((true, out))
}

fn run_dsl_wit(
    target: &Path,
    out_path: Option<&Path>,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let wit = emit_wit_for_path(target)?.ok_or_else(|| {
        CliError::InvalidArgument(format!(
            "`{}` declares no `extern hook` interfaces",
            target.display()
        ))
    })?;
    kayo_hooks::validate_wit_document(&wit)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if let Some(path) = out_path {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, &wit)?;
        if json_output {
            let mut s = serde_json::to_string_pretty(&serde_json::json!({
                "target": target,
                "out": path,
                "bytes": wit.len(),
            }))?;
            s.push('\n');
            return Ok((true, s));
        }
        return Ok((true, format!("wrote {} ({} bytes)\n", path.display(), wit.len())));
    }
    if json_output {
        let mut s = serde_json::to_string_pretty(&serde_json::json!({
            "target": target,
            "wit": wit,
        }))?;
        s.push('\n');
        return Ok((true, s));
    }
    Ok((true, wit))
}

fn run_dsl_componentize(
    input: &Path,
    out_path: &Path,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let core_bytes = fs::read(input)?;
    let comp_bytes = kayo_hooks::componentize_core_module(&core_bytes)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    // Validate the produced component is pure (zero host imports) via `WasmComponentDispatcher`.
    let disp = kayo_hooks::WasmComponentDispatcher::from_wasm_bytes(
        &comp_bytes,
        kayo_hooks::GuestPoolConfig::default(),
    )
    .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(out_path, &comp_bytes)?;
    let exports: Vec<String> = disp
        .exported_functions()
        .into_iter()
        .map(|(iface, f)| iface.map_or(f.clone(), |i| format!("{i}#{f}")))
        .collect();
    if json_output {
        let mut s = serde_json::to_string_pretty(&serde_json::json!({
            "input": input,
            "out": out_path,
            "bytes": comp_bytes.len(),
            "exports": exports,
        }))?;
        s.push('\n');
        return Ok((true, s));
    }
    Ok((
        true,
        format!(
            "componentized {} -> {} ({} bytes, {} exports: {})\n",
            input.display(),
            out_path.display(),
            comp_bytes.len(),
            exports.len(),
            exports.join(", ")
        ),
    ))
}

fn run_dsl_build_component(
    target: &Path,
    out_path: &Path,
    test_name: Option<&str>,
    strip_mocks: bool,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let (core, pkg_name) = if (target.is_dir() && target.join("kayo.toml").is_file())
        || target.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let proj = load_project(target)?;
        let pkg = if proj.manifest.name.is_empty() {
            None
        } else {
            Some(proj.manifest.name)
        };
        (proj.core, pkg)
    } else {
        let compiled = compile_project_or_path(target)?;
        let stem = target
            .file_stem()
            .and_then(|s| s.to_str())
            .map(str::to_owned);
        (compiled.core, stem)
    };
    let bytes = build_spec_component_bytes(&core, pkg_name.as_deref(), test_name, strip_mocks)?;
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(out_path, &bytes)?;
    if json_output {
        let mut s = serde_json::to_string_pretty(&serde_json::json!({
            "target": target,
            "out": out_path,
            "bytes": bytes.len(),
            "digest": core.semantic_digest,
        }))?;
        s.push('\n');
        return Ok((true, s));
    }
    Ok((
        true,
        format!(
            "built component {} -> {} ({} bytes, digest {})\n",
            target.display(),
            out_path.display(),
            bytes.len(),
            core.semantic_digest
        ),
    ))
}

fn run_dsl_run_component(
    component_path: &Path,
    hook_paths: &[PathBuf],
    fuel: u64,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut providers = Vec::with_capacity(hook_paths.len());
    for hp in hook_paths {
        let p = kayo_hooks::WasmComponentDispatcher::from_wasm_file(
            hp,
            kayo_hooks::GuestPoolConfig::default(),
        )
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        providers.push(Arc::new(p));
    }
    let comp_bytes = fs::read(component_path)?;
    let spec_cfg = kayo_hooks::GuestPoolConfig {
        fuel_per_call: fuel,
        ..kayo_hooks::GuestPoolConfig::default()
    };
    let disp = kayo_hooks::WasmComponentDispatcher::from_linked_components(
        &comp_bytes,
        &providers,
        spec_cfg,
    )
    .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let digest = disp
        .invoke_typed(Some("runner"), "semantic-digest", &[])
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let result = disp
        .invoke_typed(Some("runner"), "run-test", &[])
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let digest_str = match digest {
        kayo_hooks::ComponentVal::String(s) => s,
        other => format!("{other:?}"),
    };
    let result_str = match result {
        kayo_hooks::ComponentVal::String(s) => s,
        other => format!("{other:?}"),
    };
    let clean = result_str.starts_with("finished:");
    if json_output {
        let mut s = serde_json::to_string_pretty(&serde_json::json!({
            "component": component_path,
            "hooks_linked": hook_paths.len(),
            "digest": digest_str,
            "result": result_str,
            "clean": clean,
        }))?;
        s.push('\n');
        return Ok((clean, s));
    }
    Ok((
        clean,
        format!(
            "component {} (hooks={}, digest={}): {result_str}\n",
            component_path.display(),
            hook_paths.len(),
            digest_str
        ),
    ))
}

fn run_dsl_run(
    target: &Path,
    legs_csv: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut parsed_legs = Vec::new();
    for raw in legs_csv.split(',').filter(|s| !s.trim().is_empty()) {
        let leg = CompareLeg::parse_name(raw).map_err(CliError::InvalidArgument)?;
        if !parsed_legs.contains(&leg) {
            parsed_legs.push(leg);
        }
    }
    let (core, wasm_hooks) = if (target.is_dir() && target.join("kayo.toml").is_file())
        || target.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let proj = load_project(target)?;
        let hooks = proj.load_wasm_hooks()?;
        (proj.core, hooks)
    } else {
        let compiled = compile_project_or_path(target)?;
        (compiled.core, BTreeMap::new())
    };
    let results = compare_core_all_tests_with_hooks(&core, &parsed_legs, &wasm_hooks);
    let mut clean = true;
    for (_, outcomes) in &results {
        let mut executed = outcomes
            .values()
            .filter(|o| !matches!(o, CanonicalOutcome::NotRun { .. }));
        let baseline = executed.clone().next();
        for out in &mut executed {
            if matches!(out, CanonicalOutcome::Error { .. }) {
                clean = false;
            }
            if let Some(base) = baseline
                && out != base
            {
                clean = false;
            }
        }
    }
    if json_output {
        let mut s = serde_json::to_string_pretty(&serde_json::json!({
            "target": target,
            "hooks_loaded": wasm_hooks.keys().collect::<Vec<_>>(),
            "clean": clean,
            "tests": results,
        }))?;
        s.push('\n');
        return Ok((clean, s));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "dsl run {} ({} tests, {} wasm hooks):",
        target.display(),
        results.len(),
        wasm_hooks.len()
    );
    for (tname, outcomes) in &results {
        for (leg, outcome) in outcomes {
            let _ = writeln!(out, "  [{tname}] {:<9} -> {outcome:?}", leg.as_str());
        }
    }
    Ok((clean, out))
}

fn run_dsl_compare(
    target: &Path,
    legs_csv: &str,
    oracle_cmd: Option<&str>,
    run_properties: bool,
    run_mutations: bool,
    per_spec_mutants: usize,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut parsed_legs = Vec::new();
    for raw in legs_csv.split(',').filter(|s| !s.trim().is_empty()) {
        let leg = CompareLeg::parse_name(raw).map_err(CliError::InvalidArgument)?;
        if !parsed_legs.contains(&leg) {
            parsed_legs.push(leg);
        }
    }
    if target.is_file() && is_kayo_flow_manifest(target) {
        let oracle_argv: Option<Vec<String>> =
            oracle_cmd.map(|s| s.split_whitespace().map(str::to_owned).collect());
        let (_, _, report) = run_kayo_flow(target, Some(&parsed_legs), oracle_argv.as_deref())?;
        let clean = report.is_clean();
        if json_output {
            let mut out = serde_json::to_string_pretty(&report)?;
            out.push('\n');
            return Ok((clean, out));
        }
        return Ok((clean, report.render_text()));
    }
    if (target.is_dir() && target.join("kayo.toml").is_file())
        || target.file_name().is_some_and(|n| n == "kayo.toml")
    {
        return run_dsl_run(target, legs_csv, json_output);
    }
    let cases = load_kayo_cases(target)?;
    let compare = compare_cases(&cases, &parsed_legs);
    let properties = if run_properties {
        run_metamorphic_properties(&cases)
    } else {
        Vec::new()
    };
    let (core_mutations, diff_mutants) = if run_mutations {
        (
            run_core_ir_mutations(&cases, per_spec_mutants),
            run_differential_mutants(&cases, &compare, &parsed_legs),
        )
    } else {
        (
            MutationKillReport::default(),
            DifferentialMutantReport::default(),
        )
    };
    let report = HillclimbReport {
        compare,
        properties,
        core_mutations,
        diff_mutants,
    };
    let clean = report.is_clean();
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }
    Ok((clean, report.render_text()))
}

fn run_dsl_prove(target: &Path, json_output: bool) -> Result<(bool, String), CliError> {
    let compiled = compile_project_or_path(target)?;
    let report = prove_core_laws_with_z3(&compiled.core)?;
    let clean = report.is_clean();
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }
    Ok((clean, report.render_text()))
}

fn run_dsl_adapter(leg_name: &str) -> Result<(bool, String), CliError> {
    use std::io::{BufRead as _, Write as _};
    let leg = CompareLeg::parse_name(leg_name).map_err(CliError::InvalidArgument)?;
    let stdin = std::io::stdin();
    let mut stdout = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let raw = line?;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let req: AdapterFrameRequest = serde_json::from_str(trimmed)?;
        let resp = handle_adapter_request(leg, &req);
        let encoded = serde_json::to_string(&resp)?;
        writeln!(stdout, "{encoded}")?;
        stdout.flush()?;
    }
    Ok((true, String::new()))
}

fn dispatch_kore(args: &KoreArgs, json_output: bool) -> Result<(bool, String), CliError> {
    match &args.action {
        KoreAction::CorpusBoundary(a) => run_boundary(a, json_output),
        KoreAction::Coherence(a) => run_coherence(a, json_output),
        KoreAction::Rulings(a) => run_rulings(a, json_output),
        KoreAction::Expect(a) => run_expect(a, json_output),
        KoreAction::MigrateCorpus(a) => Ok((true, run_migrate_corpus(a, json_output)?)),
        KoreAction::Oracle(a) => {
            run_oracle(a, json_output)?;
            Ok((true, String::new()))
        }
        _ => Ok((true, run_kore(args, json_output)?)),
    }
}

fn run_kore(args: &KoreArgs, json_output: bool) -> Result<String, CliError> {
    match &args.action {
        KoreAction::Parse { file, pattern } => run_kore_parse(file, *pattern, json_output),
        KoreAction::Print { file, pattern } => run_kore_print(file, *pattern, json_output),
        KoreAction::Validate { file, pattern } => run_kore_validate(file, *pattern, json_output),
        KoreAction::Digest {
            file,
            pattern,
            alpha_invariant,
        } => run_kore_digest(file, *pattern, *alpha_invariant, json_output),
        KoreAction::Kast { file, pattern } => run_kore_kast(file, *pattern),
        KoreAction::SentencesEqual {
            file_a,
            file_b,
            drop_attrs,
        } => run_kore_sentences_equal(file_a, file_b, drop_attrs, json_output),
        KoreAction::ReplaceAttributes {
            file,
            module,
            sentence_index,
            sentence_name,
            sentence_kind,
            attrs,
            out,
        } => run_kore_replace_attributes(
            file,
            module.as_deref(),
            *sentence_index,
            sentence_name.as_deref(),
            *sentence_kind,
            attrs,
            out.as_deref(),
            json_output,
        ),
        KoreAction::DecodeLabel { symbol } => run_kore_decode_label(symbol, json_output),
        KoreAction::FreeVars { input } => run_kore_free_vars(input, json_output),
        KoreAction::KastDiff {
            file_a,
            file_b,
            pattern,
            kast_json,
        } => run_kore_kast_diff(file_a, file_b, *pattern, *kast_json, json_output),
        KoreAction::EndShape { input, kast_json } => {
            run_kore_end_shape(input, *kast_json, json_output)
        }
        KoreAction::StatedFacts { file, main_module } => {
            run_kore_stated_facts(file, main_module.as_deref(), json_output)
        }
        KoreAction::Boundary { file, main_module } => {
            run_kore_boundary(file, main_module.as_deref(), json_output)
        }
        KoreAction::Transform {
            file,
            transform,
            seed,
        } => run_kore_transform(file, transform, *seed, json_output),
        KoreAction::Census {
            file,
            start,
            main_module,
        } => run_kore_census(file, start.as_deref(), main_module.as_deref(), json_output),
        KoreAction::CorpusBoundary(_)
        | KoreAction::Coherence(_)
        | KoreAction::Rulings(_)
        | KoreAction::Expect(_)
        | KoreAction::MigrateCorpus(_)
        | KoreAction::Oracle(_) => unreachable!("handled in dispatch_kore"),
    }
}

fn read_file_or_inline(input: &str) -> Result<String, CliError> {
    let path = Path::new(input);
    if path.is_file() {
        Ok(fs::read_to_string(path)?)
    } else {
        Ok(input.to_owned())
    }
}

fn run_kore_sentences_equal(
    file_a: &str,
    file_b: &str,
    drop_attrs: &[String],
    json_output: bool,
) -> Result<String, CliError> {
    let text_a = read_file_or_inline(file_a)?;
    let text_b = read_file_or_inline(file_b)?;
    let drop_refs: Vec<&str> = drop_attrs.iter().map(String::as_str).collect();
    let equal = kore_sentences_equal_str_modulo(&text_a, &text_b, &drop_refs)?;
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "action": "sentences_equal",
            "equal": equal,
            "drop_attributes": drop_attrs,
        }))?;
        out.push('\n');
        return Ok(out);
    }
    Ok(format!("{}\n", if equal { "equal" } else { "different" }))
}

#[expect(
    clippy::too_many_arguments,
    reason = "maps CLI flags directly to replace_kore_attributes parameters"
)]
fn run_kore_replace_attributes(
    file: &Path,
    module: Option<&str>,
    sentence_index: Option<usize>,
    sentence_name: Option<&str>,
    sentence_kind: Option<KoreSentenceKindArg>,
    attrs: &str,
    out_path: Option<&Path>,
    json_output: bool,
) -> Result<String, CliError> {
    let selector = match (sentence_index, sentence_name) {
        (Some(_), Some(_)) => {
            return Err(CliError::InvalidArgument(
                "specify at most one of --sentence-index or --sentence-name".to_owned(),
            ));
        }
        (Some(idx), None) => Some(SentenceSelector::Index(idx)),
        (None, Some(name)) => Some(SentenceSelector::Named {
            kind: sentence_kind.map(SentenceKind::from),
            name: name.to_owned(),
        }),
        (None, None) => None,
    };
    let source = fs::read_to_string(file)?;
    let parsed_attrs = parse_kore_attributes_str(attrs)?;
    let updated = replace_kore_attributes(&source, module, selector, &parsed_attrs)?;
    if let Some(dest) = out_path {
        fs::write(dest, &updated)?;
    }
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "action": "replace_attributes",
            "file": file,
            "output": out_path,
            "source": updated,
        }))?;
        out.push('\n');
        return Ok(out);
    }
    if let Some(dest) = out_path {
        Ok(format!("wrote updated attributes to {}\n", dest.display()))
    } else {
        Ok(updated)
    }
}

fn run_kore_decode_label(symbol: &str, json_output: bool) -> Result<String, CliError> {
    let decoded = decode_kore_label(symbol);
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "action": "decode_label",
            "symbol": symbol,
            "decoded": decoded,
        }))?;
        out.push('\n');
        return Ok(out);
    }
    Ok(format!("{decoded}\n"))
}

fn run_kore_free_vars(input: &str, json_output: bool) -> Result<String, CliError> {
    let text = read_file_or_inline(input)?;
    let pat = parse_pattern(&text)?;
    let fv = free_variables(&pat);
    if json_output {
        let mut out = serde_json::to_string_pretty(&fv)?;
        out.push('\n');
        return Ok(out);
    }
    let mut out = String::new();
    for var in fv.all() {
        let _ = writeln!(out, "{}:{}", var.name.as_str(), var.sort.to_kore_string());
    }
    Ok(out)
}

fn run_kore_kast_diff(
    file_a: &Path,
    file_b: &Path,
    is_pattern: bool,
    is_kast_json: bool,
    json_output: bool,
) -> Result<String, CliError> {
    let raw_a = fs::read_to_string(file_a)?;
    let raw_b = fs::read_to_string(file_b)?;
    let ka: KastTerm = if is_kast_json {
        serde_json::from_str(&raw_a)?
    } else if is_pattern {
        parse_pattern_to_kast(&raw_a)?
    } else {
        parse_definition_to_kast(&raw_a)?
    };
    let kb: KastTerm = if is_kast_json {
        serde_json::from_str(&raw_b)?
    } else if is_pattern {
        parse_pattern_to_kast(&raw_b)?
    } else {
        parse_definition_to_kast(&raw_b)?
    };
    let diff = kast_first_difference(&ka, &kb);
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "action": "kast_diff",
            "equal": diff.is_none(),
            "difference": diff,
        }))?;
        out.push('\n');
        return Ok(out);
    }
    if let Some(d) = diff {
        Ok(format!(
            "difference at path {:?}: left={:?} right={:?}\n",
            d.path, d.left, d.right
        ))
    } else {
        Ok("equal\n".to_owned())
    }
}

fn run_kore_end_shape(
    input: &str,
    is_kast_json: bool,
    json_output: bool,
) -> Result<String, CliError> {
    let raw = read_file_or_inline(input)?;
    let violation = if is_kast_json {
        let term: KastTerm = serde_json::from_str(&raw)?;
        end_shape_violation(&term)
    } else {
        let pat = parse_pattern(&raw)?;
        end_shape_violation_kore(&pat)
    };
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "action": "end_shape",
            "valid": violation.is_none(),
            "violation": violation,
        }))?;
        out.push('\n');
        return Ok(out);
    }
    match violation {
        None => Ok("ok\n".to_owned()),
        Some(msg) => Ok(format!("violation: {msg}\n")),
    }
}

fn run_kore_stated_facts(
    file: &Path,
    main_module: Option<&str>,
    json_output: bool,
) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let def = parse_definition(&source)?;
    let facts = stated_fact_axioms(&def, main_module);
    if json_output {
        let mut out = serde_json::to_string_pretty(&facts)?;
        out.push('\n');
        return Ok(out);
    }
    let mut out = String::new();
    let _ = writeln!(out, "stated_facts: {}", facts.len());
    for fact in &facts {
        let _ = writeln!(out, "  {}[{}]: {:?}", fact.module, fact.sentence, fact.fact);
    }
    Ok(out)
}

fn run_kore_boundary(
    file: &Path,
    main_module: Option<&str>,
    json_output: bool,
) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let def = parse_definition(&source)?;
    let report = kompile_boundary(&def, main_module);
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "boundary {}: verdict={:?}, outside={}, unjudged={}, repairs={}",
        file.display(),
        report.verdict,
        report.outside.len(),
        report.unjudged.len(),
        report.repairs.len()
    );
    Ok(out)
}

fn run_kore_parse(file: &Path, is_pattern: bool, json_output: bool) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let report = if is_pattern {
        let pat = parse_pattern(&source)?;
        let digest = digest_pattern(&pat).to_string();
        KoreOperationReport {
            action: "parse",
            kind: "pattern",
            file: file.to_path_buf(),
            digest: Some(digest),
            module_count: None,
            sentence_count: None,
            valid: None,
            text: None,
        }
    } else {
        let def = parse_definition(&source)?;
        let digest = digest_definition(&def).to_string();
        let sentences: usize = def.modules.iter().map(|m| m.sentences.len()).sum();
        KoreOperationReport {
            action: "parse",
            kind: "definition",
            file: file.to_path_buf(),
            digest: Some(digest),
            module_count: Some(def.modules.len()),
            sentence_count: Some(sentences),
            valid: None,
            text: None,
        }
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let digest = report.digest.as_deref().unwrap_or_default();
    if is_pattern {
        let _ = writeln!(out, "parsed pattern {} (digest {digest})", file.display());
    } else {
        let _ = writeln!(
            out,
            "parsed definition {} ({} modules, {} sentences, digest {digest})",
            file.display(),
            report.module_count.unwrap_or(0),
            report.sentence_count.unwrap_or(0)
        );
    }
    Ok(out)
}

fn run_kore_print(file: &Path, is_pattern: bool, json_output: bool) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let (kind, printed, digest) = if is_pattern {
        let pat = parse_pattern(&source)?;
        ("pattern", pat.to_kore_string(), digest_pattern(&pat).to_string())
    } else {
        let def = parse_definition(&source)?;
        (
            "definition",
            def.to_kore_string(),
            digest_definition(&def).to_string(),
        )
    };

    if json_output {
        let report = KoreOperationReport {
            action: "print",
            kind,
            file: file.to_path_buf(),
            digest: Some(digest),
            module_count: None,
            sentence_count: None,
            valid: None,
            text: Some(printed),
        };
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = printed;
    out.push('\n');
    Ok(out)
}

fn run_kore_validate(file: &Path, is_pattern: bool, json_output: bool) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let (kind, digest, module_count, sentence_count) = if is_pattern {
        let pat = parse_pattern(&source)?;
        validate_pattern(&pat)?;
        ("pattern", digest_pattern(&pat).to_string(), None, None)
    } else {
        let def = parse_definition(&source)?;
        validate_definition(&def)?;
        let sentences: usize = def.modules.iter().map(|m| m.sentences.len()).sum();
        (
            "definition",
            digest_definition(&def).to_string(),
            Some(def.modules.len()),
            Some(sentences),
        )
    };

    let report = KoreOperationReport {
        action: "validate",
        kind,
        file: file.to_path_buf(),
        digest: Some(digest),
        module_count,
        sentence_count,
        valid: Some(true),
        text: None,
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "valid {kind} {} (digest {})",
        file.display(),
        report.digest.as_deref().unwrap_or_default()
    );
    Ok(out)
}

fn run_kore_digest(
    file: &Path,
    is_pattern: bool,
    alpha_invariant: bool,
    json_output: bool,
) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let (kind, digest) = if is_pattern {
        let pat = parse_pattern(&source)?;
        let digest = if alpha_invariant {
            digest_pattern_alpha_invariant(&pat)
        } else {
            digest_pattern(&pat)
        };
        ("pattern", digest.to_string())
    } else {
        let def = parse_definition(&source)?;
        ("definition", digest_definition(&def).to_string())
    };

    if json_output {
        let report = KoreOperationReport {
            action: "digest",
            kind,
            file: file.to_path_buf(),
            digest: Some(digest),
            module_count: None,
            sentence_count: None,
            valid: None,
            text: None,
        };
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    Ok(format!("{digest}\n"))
}

fn run_kore_kast(file: &Path, is_pattern: bool) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let kast = if is_pattern {
        parse_pattern_to_kast(&source)?
    } else {
        parse_definition_to_kast(&source)?
    };
    let mut out = serde_json::to_string_pretty(&kast)?;
    out.push('\n');
    Ok(out)
}

/// Parsed `--wasm-hook <NAME=PATH.wasm[:ENTRY]>` specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmHookSpec {
    /// Canonical KORE `[hook("...")]` name bound to this guest entry.
    pub hook_name: String,
    /// Path to the compiled `.wasm` guest module on disk.
    pub wasm_path: PathBuf,
    /// Guest entry index inside the `.wasm` module (defaults to `0`).
    pub entry: EntryIndex,
}

/// Parses a `--wasm-hook <NAME=PATH.wasm[:ENTRY]>` flag specification.
///
/// # Errors
/// Returns [`CliError::InvalidArgument`] if the specification lacks `=`, has an empty hook name or
/// path, or contains a malformed `:ENTRY` suffix.
pub fn parse_wasm_hook_spec(raw: &str) -> Result<WasmHookSpec, CliError> {
    let Some((name_part, rhs_part)) = raw.split_once('=') else {
        return Err(CliError::InvalidArgument(format!(
            "invalid --wasm-hook `{raw}`: expected `NAME=PATH.wasm[:ENTRY]`"
        )));
    };
    let hook_name = name_part.trim();
    if hook_name.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "invalid --wasm-hook `{raw}`: hook name before `=` cannot be empty"
        )));
    }
    let rhs = rhs_part.trim();
    if rhs.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "invalid --wasm-hook `{raw}`: wasm file path after `=` cannot be empty"
        )));
    }

    let (path_str, entry) = if let Some((candidate_path, candidate_entry)) = rhs.rsplit_once(':')
        && !candidate_path.is_empty()
        && !candidate_entry.is_empty()
        && candidate_entry.bytes().all(|b| b.is_ascii_digit())
    {
        let idx: u32 = candidate_entry.parse().map_err(|_| {
            CliError::InvalidArgument(format!(
                "invalid --wasm-hook `{raw}`: entry index `{candidate_entry}` overflows u32"
            ))
        })?;
        (candidate_path, EntryIndex(idx))
    } else {
        (rhs, EntryIndex(0))
    };

    Ok(WasmHookSpec {
        hook_name: hook_name.to_owned(),
        wasm_path: PathBuf::from(path_str),
        entry,
    })
}

#[cfg(feature = "wasm-hooks")]
fn load_wasm_hook_registry(specs: &[WasmHookSpec]) -> Result<Option<Arc<ExternalHookRegistry>>, CliError> {
    if specs.is_empty() {
        return Ok(None);
    }
    let mut dispatchers: BTreeMap<PathBuf, Arc<dyn GuestHookDispatch>> = BTreeMap::new();
    let mut registry = ExternalHookRegistry::new();
    for spec in specs {
        let dispatcher = if let Some(existing) = dispatchers.get(&spec.wasm_path) {
            Arc::clone(existing)
        } else {
            let loaded: Arc<dyn GuestHookDispatch> = Arc::new(
                WasmGuestDispatcher::from_wasm_file(&spec.wasm_path, GuestPoolConfig::default())
                    .map_err(|err| {
                        CliError::InvalidArgument(format!(
                            "failed to load --wasm-hook `{}` from `{}`: {err}",
                            spec.hook_name,
                            spec.wasm_path.display()
                        ))
                    })?,
            );
            dispatchers.insert(spec.wasm_path.clone(), Arc::clone(&loaded));
            loaded
        };
        registry.register_guest_dispatcher(spec.hook_name.clone(), spec.entry, dispatcher);
    }
    Ok(Some(Arc::new(registry)))
}

struct NativeRunResult {
    pattern_digest: String,
    request_cache_key: String,
    results: Vec<String>,
    steps: u64,
    polls: u64,
    stop_reason: StopReason,
    hit_rules: Option<Vec<u32>>,
}

fn execute_native_pattern(
    bundle: &CompiledBundle,
    pattern_arg: &str,
    search: SearchModeArg,
    budget: ExecutionBudget,
    coverage: bool,
    wasm_hook_specs: &[WasmHookSpec],
    telemetry: &CollectingTelemetrySink,
) -> Result<NativeRunResult, CliError> {
    #[cfg(not(feature = "wasm-hooks"))]
    if !wasm_hook_specs.is_empty() {
        return Err(CliError::InvalidArgument(
            "--wasm-hook requires a binary built with `--features kayo-cli/wasm-hooks`".to_owned(),
        ));
    }

    #[cfg(feature = "wasm-hooks")]
    let external_hooks = load_wasm_hook_registry(wasm_hook_specs)?;

    let pattern_path = Path::new(pattern_arg);
    let raw = if pattern_path.is_file() {
        fs::read_to_string(pattern_path)?
    } else {
        pattern_arg.to_owned()
    };
    let parsed = parse_pattern(&raw)?;
    validate_pattern(&parsed)?;
    let pattern_digest = digest_pattern(&parsed).to_string();

    let mut request = RunRequest::single_path(parsed)
        .with_search_mode(SearchMode::from(search))
        .with_budget(budget);
    if coverage {
        request = request.with_coverage(CoverageConfig::rule_hits_only());
    }

    #[cfg(feature = "wasm-hooks")]
    let runtime_config = match &external_hooks {
        Some(registry) => RuntimeConfig::new()
            .with_budget(budget)
            .with_external_hooks_registry(registry),
        None => RuntimeConfig::new().with_budget(budget),
    };
    #[cfg(not(feature = "wasm-hooks"))]
    let runtime_config = RuntimeConfig::new().with_budget(budget);

    let request_cache_key =
        RequestCacheKey::compute(bundle.manifest.definition_digest, &runtime_config, &request)
            .to_string();

    let engine = NativeSymbolicEngine::from_kore_definition(
        &bundle.payload.definition,
        &bundle.manifest.main_module,
        Arc::new(runtime_config),
    )?;
    #[cfg(feature = "wasm-hooks")]
    let engine = match external_hooks {
        Some(registry) => engine.with_external_hooks(registry),
        None => engine,
    };
    let outcome = engine.run(&request, telemetry)?;
    let results = outcome.states.iter().map(Pattern::to_kore_string).collect();
    let hit_rules = outcome.trace.map(|trace| trace.hit_rules);

    Ok(NativeRunResult {
        pattern_digest,
        request_cache_key,
        results,
        steps: outcome.steps,
        polls: outcome.polls,
        stop_reason: outcome.stop_reason,
        hit_rules,
    })
}

fn run_symbolic(args: &RunArgs, json_output: bool) -> Result<String, CliError> {
    let wasm_hook_specs: Vec<WasmHookSpec> = args
        .wasm_hooks
        .iter()
        .map(|raw| parse_wasm_hook_spec(raw))
        .collect::<Result<_, _>>()?;
    #[cfg(not(feature = "wasm-hooks"))]
    if !wasm_hook_specs.is_empty() {
        return Err(CliError::InvalidArgument(
            "--wasm-hook requires a binary built with `--features kayo-cli/wasm-hooks`".to_owned(),
        ));
    }

    let telemetry = CollectingTelemetrySink::new();
    let bundle = if args.bundle.is_file() && has_kore_extension(&args.bundle) {
        load_bundle_from_kore_file(&args.bundle, args.module.as_deref(), &telemetry)?
    } else {
        CompiledBundle::load_with_telemetry(&args.bundle, &telemetry)?
    };

    let mut budget = ExecutionBudget::unbounded();
    if let Some(steps) = args.max_steps {
        budget = budget.with_max_steps(steps);
    }
    if let Some(polls) = args.max_polls {
        budget = budget.with_max_polls(polls);
    }
    if let Some(timeout) = args.timeout {
        budget = budget.with_wall_deadline(timeout);
    }

    let execution = match &args.pattern {
        Some(pattern_arg) => Some(execute_native_pattern(
            &bundle,
            pattern_arg,
            args.search,
            budget,
            args.coverage,
            &wasm_hook_specs,
            &telemetry,
        )?),
        None => None,
    };

    let (pattern_digest, request_cache_key, results, steps, polls, stop_reason, hit_rules) =
        match execution {
            Some(done) => (
                Some(done.pattern_digest),
                Some(done.request_cache_key),
                done.results,
                Some(done.steps),
                Some(done.polls),
                Some(done.stop_reason),
                done.hit_rules,
            ),
            None => (None, None, Vec::new(), None, None, None, None),
        };

    let report = RunSummaryReport {
        bundle_dir: args.bundle.clone(),
        main_module: bundle.manifest.main_module,
        definition_digest: bundle.manifest.definition_digest.to_string(),
        sentence_count: bundle.manifest.sentence_count,
        search_mode: args.search,
        max_steps: args.max_steps,
        max_polls: args.max_polls,
        timeout_millis: args.timeout.map(duration_millis_u64),
        coverage_enabled: args.coverage,
        pattern: args.pattern.clone(),
        pattern_digest,
        request_cache_key,
        results,
        steps,
        polls,
        stop_reason,
        hit_rules,
        total_micros: telemetry.total_micros(),
    };

    render_run_report(&report, json_output)
}

fn render_run_report(report: &RunSummaryReport, json_output: bool) -> Result<String, CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "loaded bundle {} ({} sentences, digest {}, search={:?})",
        report.main_module, report.sentence_count, report.definition_digest, report.search_mode
    );
    if let Some(reason) = report.stop_reason {
        let _ = writeln!(
            out,
            "stop_reason: {reason:?}, steps: {}, polls: {}, results: {}",
            report.steps.unwrap_or(0),
            report.polls.unwrap_or(0),
            report.results.len()
        );
        for result in &report.results {
            let _ = writeln!(out, "{result}");
        }
        if let Some(rules) = &report.hit_rules {
            let _ = writeln!(out, "hit_rules: {}", rules.len());
        }
    }
    if let Some(key) = &report.request_cache_key {
        let _ = writeln!(out, "request cache key: {key}");
    }
    Ok(out)
}

fn manifest_has_spec_section(manifest_path: &Path) -> bool {
    let Ok(content) = fs::read_to_string(manifest_path) else {
        return false;
    };
    let Ok(val) = toml::from_str::<toml::Value>(&content) else {
        return false;
    };
    val.get("spec").is_some_and(toml::Value::is_table)
}

fn select_check_mutations(
    catalog: &MutationCatalog,
    args: &CheckArgs,
) -> Result<(MutationCatalog, BTreeSet<String>), CliError> {
    let explicit_ids: Option<BTreeSet<String>> = args.mutation_ids.as_ref().map(|raw| {
        raw.split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect()
    });
    if let Some(ids) = &explicit_ids {
        let available: BTreeSet<&str> = catalog.mutation.iter().map(|m| m.id.as_str()).collect();
        let missing: Vec<&str> = ids
            .iter()
            .filter(|id| !available.contains(id.as_str()))
            .map(String::as_str)
            .collect();
        if !missing.is_empty() {
            return Err(CliError::InvalidArgument(format!(
                "unknown --mutation-ids: {}",
                missing.join(", ")
            )));
        }
    }

    let mut filtered = filter_mutation_catalog(
        catalog,
        args.mutation_filter.as_deref(),
        None,
    );
    if let Some(ids) = &explicit_ids {
        filtered.mutation.retain(|m| ids.contains(&m.id));
    }
    if let Some(limit) = args.mutation_limit {
        filtered.mutation.truncate(limit);
    }
    let selected_ids: BTreeSet<String> = filtered.mutation.iter().map(|m| m.id.clone()).collect();
    Ok((filtered, selected_ids))
}

#[inline(never)]
fn compile_flow_spec_boxed(flow: &FlowConfig) -> Result<Box<CompiledFlowSpec>, CliError> {
    Ok(Box::new(CompiledFlowSpec::compile(
        flow,
        &NullTelemetrySink,
    )?))
}

#[inline(never)]
fn run_flow_check_resolve_only(
    args: &CheckArgs,
    flow: &FlowConfig,
    total_started: Instant,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mutations_path = args.mutations.as_ref().ok_or_else(|| {
        CliError::InvalidArgument(
            "--resolve-only requires --mutations <MUTATIONS.toml>".to_owned(),
        )
    })?;
    let full_catalog = MutationCatalog::load(mutations_path)?;
    full_catalog.validate()?;
    let (selected_catalog, _) = select_check_mutations(&full_catalog, args)?;
    let resolution = resolve_flow_mutations(flow, &selected_catalog)?;
    let parse_report = if args.parse {
        Some(parse_check_flow_mutations(flow, &selected_catalog)?)
    } else {
        None
    };
    let wall_ms = duration_millis_u64(total_started.elapsed());
    let ok = resolution.unresolved == 0
        && parse_report
            .as_ref()
            .is_none_or(MutationParseReport::is_clean);
    let report = FlowCheckCommandReport {
        manifest: args.manifest.clone(),
        wall_ms,
        compile_ms: 0,
        baseline: None,
        mutation_resolution: Some(resolution),
        mutation_parse: parse_report,
        mutations: None,
    };
    if let Some(html_path) = &args.report_html {
        write_flow_check_html_report(html_path, &report)?;
    }
    Ok((ok, render_flow_check_report(&report, json_output)?))
}

#[inline(never)]
fn run_flow_check_mutations(
    args: &CheckArgs,
    flow: &FlowConfig,
    compiled: &CompiledFlowSpec,
    baseline: &FlowGateReport,
    mutations_path: &Path,
) -> Result<(MutationResolutionReport, MutationGateReport, bool), CliError> {
    let full_catalog = MutationCatalog::load(mutations_path)?;
    full_catalog.validate()?;
    let (selected_catalog, selected_ids) = select_check_mutations(&full_catalog, args)?;
    let resolution = resolve_flow_mutations(flow, &selected_catalog)?;
    let hints = match &args.hints {
        Some(path) if path.is_file() => Some(HintsFile::load(path)?),
        _ => None,
    };
    let mut_opts = MutationGateOptions {
        reserve_ram_gib: args.reserve_ram_gib,
        max_workers: args.workers,
        full: args.full,
        filter_mutations: selected_ids,
        hints,
        ..MutationGateOptions::default()
    };
    let mut_report = run_flow_mutations(flow, compiled, baseline, &selected_catalog, &mut_opts)?;
    let mut_ok = resolution.unresolved == 0 && mut_report.does_not_hold == 0;
    Ok((resolution, mut_report, mut_ok))
}

fn run_flow_check(args: &CheckArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let total_started = Instant::now();
    if let Some(lock_path) = &args.lockfile {
        let lock = Lockfile::load(lock_path)?;
        let _digests = lock.referenced_digests()?;
        let (assumed, underspec) = aggregate_lock_assumptions(&lock);
        if args.deny_assumed && lock.has_reachable_assumptions() {
            return Err(CliError::PolicyViolation(format!(
                "--deny-assumed rejected lockfile `{}` ({assumed} assumed-total, {underspec} underspecified)",
                lock_path.display()
            )));
        }
    }

    let mut flow = Box::new(load_kore_flow_with_cas(
        &args.manifest,
        args.cache_dir.as_deref(),
    )?);
    if let Some(wf) = args.work_factor {
        flow.budget.work_factor = wf.max(1);
    }

    if args.resolve_only {
        return run_flow_check_resolve_only(args, &flow, total_started, json_output);
    }
    if args.parse {
        return Err(CliError::InvalidArgument(
            "--parse requires --resolve-only".to_owned(),
        ));
    }

    let profiling = if let Some(selector) = &args.profile {
        if args.mutations.is_some() {
            return Err(CliError::InvalidArgument(
                "--profile cannot be combined with --mutations".to_owned(),
            ));
        }
        let target_id = resolve_profile_case(&flow, selector)?.id.clone();
        flow.cases.retain(|c| c.id == target_id);
        flow.same_theory.clear();
        true
    } else {
        false
    };

    // Validate explicit `--workers` / `KAYO_WORKERS` before compiling the specification.
    let _resolved_workers =
        resolve_worker_count(args.workers, args.reserve_ram_gib, DEFAULT_PER_WORKER_MIB)?;

    let cas = if profiling {
        None
    } else {
        match &args.cache_dir {
            Some(dir) => Some(CasStore::open(dir)?),
            None => None,
        }
    };

    let compile_started = Instant::now();
    let compiled = compile_flow_spec_boxed(&flow)?;
    let compile_ms = duration_millis_u64(compile_started.elapsed());

    let baseline_opts = FlowGateOptions {
        reserve_ram_gib: args.reserve_ram_gib,
        max_workers: args.workers,
        poll_limit_override: args.max_polls,
        profile_polls: profiling,
        ..FlowGateOptions::default()
    };
    let baseline = run_flow_gate(&flow, &compiled, cas.as_ref(), &baseline_opts)?;
    let baseline_ok = baseline.does_not_hold == 0 && baseline.same_theory_findings.is_empty();

    let (mutation_resolution, mutations_report, mutations_ok) =
        if let Some(mutations_path) = &args.mutations {
            let (res, mut_rep, ok) =
                run_flow_check_mutations(args, &flow, &compiled, &baseline, mutations_path)?;
            (Some(res), Some(mut_rep), ok)
        } else {
            (None, None, true)
        };

    let wall_ms = duration_millis_u64(total_started.elapsed());
    let report = FlowCheckCommandReport {
        manifest: args.manifest.clone(),
        wall_ms,
        compile_ms,
        baseline: Some(baseline),
        mutation_resolution,
        mutation_parse: None,
        mutations: mutations_report,
    };
    if let Some(html_path) = &args.report_html {
        write_flow_check_html_report(html_path, &report)?;
    }

    Ok((
        baseline_ok && mutations_ok,
        render_flow_check_report(&report, json_output)?,
    ))
}

#[expect(
    clippy::too_many_lines,
    reason = "human-readable renderer formats baseline, resolution, parse, and mutation sections"
)]
fn render_flow_check_report(
    report: &FlowCheckCommandReport,
    json_output: bool,
) -> Result<String, CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    if let Some(base) = &report.baseline {
        let _ = writeln!(
            out,
            "checked {}: judged={}, holds={}, waived={}, does_not_hold={}, inconclusive={}, cache_hits={}, workers={}, wall_ms={} (compile_ms={})",
            report.manifest.display(),
            base.total,
            base.holds,
            base.waived,
            base.does_not_hold,
            base.inconclusive,
            base.cache_hits,
            base.workers_used,
            report.wall_ms,
            report.compile_ms,
        );
        if !base.same_theory_findings.is_empty() {
            let _ = writeln!(
                out,
                "  same_theory_findings: {}",
                base.same_theory_findings.len()
            );
            for finding in &base.same_theory_findings {
                let _ = writeln!(
                    out,
                    "    {} vs {} ({}): {}",
                    finding.left, finding.right, finding.relation, finding.reason
                );
            }
        }
        for case in &base.cases {
            if let Some(detail) = &case.stop_detail {
                let _ = writeln!(
                    out,
                    "  stopped [{}]: {:?} — {}",
                    case.id, case.stop_reason, detail
                );
            }
            if let Some(profile) = &case.poll_profile {
                render_poll_profile_tables(&mut out, &case.id, case.steps, case.stop_reason, profile);
            }
        }
    }
    if let Some(res) = &report.mutation_resolution {
        let _ = writeln!(
            out,
            "mutation_resolution: resolved={}/{}, unresolved={}",
            res.resolved, res.total, res.unresolved
        );
        for entry in res.entries.iter().filter(|e| e.error.is_some()).take(20) {
            let _ = writeln!(
                out,
                "  unresolved [{}]: {}",
                entry.id,
                entry.error.as_deref().unwrap_or_default()
            );
        }
    }
    if let Some(parse) = &report.mutation_parse {
        let _ = writeln!(
            out,
            "mutation_parse: passed={}/{}, failed={}, incremental={}, full_compile={}, elapsed_ms={}",
            parse.passed,
            parse.total,
            parse.failed,
            parse.incremental_checked,
            parse.full_compile_checked,
            parse.elapsed_ms
        );
        for fail in parse.failures.iter().take(20) {
            let _ = writeln!(
                out,
                "  parse_error [{}] ({}): {}",
                fail.id,
                fail.file.display(),
                fail.error
            );
        }
    }
    if let Some(muts) = &report.mutations {
        let _ = writeln!(
            out,
            "mutations: total={}, killed={}, equivalent_survived={}, waived={}, does_not_hold={}, inconclusive={}",
            muts.total,
            muts.killed,
            muts.equivalent_survived,
            muts.waived,
            muts.does_not_hold,
            muts.inconclusive
        );
        if !muts.by_kill_class.is_empty() {
            let classes = muts
                .by_kill_class
                .iter()
                .map(|(cls, count)| format!("{}={count}", cls.code()))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(out, "  by_kill_class: {classes}");
        }
        if !muts.inconclusive_baselines.is_empty() {
            let ib = &muts.inconclusive_baselines;
            let _ = writeln!(
                out,
                "  inconclusive_baselines: cases={}, evaluated={}, killed_by_argued_end={}, inconclusive={}",
                ib.cases.len(),
                ib.evaluated,
                ib.killed_by_argued_end,
                ib.inconclusive
            );
        }
    }
    Ok(out)
}

fn render_poll_profile_tables(
    out: &mut String,
    case_id: &str,
    steps: u64,
    stop_reason: StopReason,
    profile: &PollProfile,
) {
    let excl_sum: u64 = profile.symbols.iter().map(|s| s.exclusive_polls).sum();
    let overhead_sum: u64 = profile.overhead.values().sum();
    let total_den = u128::from(profile.total_polls.max(1));
    let fmt_pct = |n: u64| -> String {
        let bp = (u128::from(n) * 10_000 + total_den / 2) / total_den;
        format!("{}.{:02}%", bp / 100, bp % 100)
    };
    let _ = writeln!(
        out,
        "poll_profile [{case_id}]: total_polls={}, steps={}, stop={stop_reason:?}, exclusive_sum={excl_sum}, overhead_sum={overhead_sum}, sum_check={}",
        profile.total_polls,
        steps,
        excl_sum.saturating_add(overhead_sum) == profile.total_polls
    );
    if !profile.overhead.is_empty() {
        let _ = writeln!(out, "  overhead:");
        for (bucket, polls) in &profile.overhead {
            let pct = fmt_pct(*polls);
            let _ = writeln!(out, "    {bucket:<28} {polls:>12} ({pct:>6})");
        }
    }
    let _ = writeln!(out, "  top symbols (by exclusive polls):");
    let _ = writeln!(
        out,
        "    {:<42} {:>11} {:>7} {:>11} {:>9} {:>9} {:>9}",
        "symbol", "excl", "pct", "incl", "calls", "distinct", "fired"
    );
    for sym in profile.symbols.iter().take(25) {
        let pct = fmt_pct(sym.exclusive_polls);
        let _ = writeln!(
            out,
            "    {:<42} {:>11} {:>7} {:>11} {:>9} {:>9} {:>9}",
            sym.symbol,
            sym.exclusive_polls,
            pct,
            sym.inclusive_polls,
            sym.calls,
            sym.distinct_args,
            sym.fired
        );
    }
    let mut by_incl: Vec<_> = profile.symbols.iter().collect();
    by_incl.sort_by(|a, b| {
        b.inclusive_polls
            .cmp(&a.inclusive_polls)
            .then_with(|| b.exclusive_polls.cmp(&a.exclusive_polls))
            .then_with(|| a.symbol.cmp(&b.symbol))
    });
    let _ = writeln!(out, "  top symbols (by inclusive polls):");
    let _ = writeln!(
        out,
        "    {:<42} {:>11} {:>7} {:>11} {:>9} {:>9}",
        "symbol", "incl", "pct", "excl", "calls", "distinct"
    );
    for sym in by_incl.into_iter().take(20) {
        let pct = fmt_pct(sym.inclusive_polls);
        let _ = writeln!(
            out,
            "    {:<42} {:>11} {:>7} {:>11} {:>9} {:>9}",
            sym.symbol, sym.inclusive_polls, pct, sym.exclusive_polls, sym.calls, sym.distinct_args
        );
    }
    if !profile.rules.is_empty() {
        let _ = writeln!(out, "  top rules (by exclusive polls):");
        let _ = writeln!(
            out,
            "    {:>6} {:<32} {:<24} {:>11} {:>11} {:>9} {:>9}",
            "rule", "symbol", "label", "excl", "incl", "calls", "fired"
        );
        for r in profile.rules.iter().take(20) {
            let label = r.label.as_deref().unwrap_or("-");
            let _ = writeln!(
                out,
                "    {:>6} {:<32} {:<24} {:>11} {:>11} {:>9} {:>9}",
                r.rule_id, r.symbol, label, r.exclusive_polls, r.inclusive_polls, r.calls, r.fired
            );
        }
    }
}

fn write_flow_check_html_report(
    path: &Path,
    report: &FlowCheckCommandReport,
) -> Result<(), CliError> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let mut html = String::new();
    let _ = writeln!(
        html,
        "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><title>Kayo Gate Report</title><style>body{{font-family:system-ui,sans-serif;max-width:1100px;margin:2rem auto;padding:0 1rem;color:#111}}table{{border-collapse:collapse;width:100%;margin:1rem 0}}th,td{{border:1px solid #ddd;padding:6px 10px;text-align:left}}th{{background:#f5f5f5}}code{{background:#f3f4f6;padding:1px 4px;border-radius:3px}}</style></head><body>"
    );
    let _ = writeln!(
        html,
        "<h1>Kayo Gate Report</h1><p>Manifest: <code>{}</code> | Wall: <strong>{} ms</strong> (compile: {} ms)</p>",
        report.manifest.display(),
        report.wall_ms,
        report.compile_ms
    );
    if let Some(base) = &report.baseline {
        let _ = writeln!(
            html,
            "<h2>Baseline</h2><table><tr><th>Judged</th><th>Holds</th><th>Waived</th><th>Does Not Hold</th><th>Inconclusive</th><th>Cache Hits</th><th>Workers</th></tr><tr><td>{}</td><td>{}</td><td>{}</td><td>{}</td><td>{}</td><td>{}</td><td>{}</td></tr></table>",
            base.total,
            base.holds,
            base.waived,
            base.does_not_hold,
            base.inconclusive,
            base.cache_hits,
            base.workers_used
        );
    }
    if let Some(res) = &report.mutation_resolution {
        let _ = writeln!(
            html,
            "<h2>Mutation Resolution</h2><p>Resolved: <strong>{} / {}</strong> (unresolved: {})</p>",
            res.resolved, res.total, res.unresolved
        );
    }
    if let Some(parse) = &report.mutation_parse {
        let _ = writeln!(
            html,
            "<h2>Mutation Parse Check</h2><p>Passed: <strong>{} / {}</strong> (failed: {}, elapsed: {} ms)</p>",
            parse.passed, parse.total, parse.failed, parse.elapsed_ms
        );
    }
    if let Some(muts) = &report.mutations {
        let _ = writeln!(
            html,
            "<h2>Mutation Gate</h2><table><tr><th>Total</th><th>Killed</th><th>Equivalent Survived</th><th>Waived</th><th>Does Not Hold</th><th>Inconclusive</th></tr><tr><td>{}</td><td>{}</td><td>{}</td><td>{}</td><td>{}</td><td>{}</td></tr></table>",
            muts.total,
            muts.killed,
            muts.equivalent_survived,
            muts.waived,
            muts.does_not_hold,
            muts.inconclusive
        );
        if !muts.inconclusive_baselines.is_empty() {
            let ib = &muts.inconclusive_baselines;
            let _ = writeln!(
                html,
                "<p>Inconclusive baselines (judged by argued end only): <strong>{}</strong> case(s), {} evaluated ({} killed by argued end, {} inconclusive).</p>",
                ib.cases.len(),
                ib.evaluated,
                ib.killed_by_argued_end,
                ib.inconclusive
            );
        }
    }
    html.push_str("</body></html>\n");
    fs::write(path, html)?;
    Ok(())
}

fn run_kayo_flow_check(args: &CheckArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let legs_override: Option<Vec<CompareLeg>> = match &args.legs {
        Some(csv) => {
            let mut out = Vec::new();
            for raw in csv.split(',').filter(|s| !s.trim().is_empty()) {
                let leg = CompareLeg::parse_name(raw).map_err(CliError::InvalidArgument)?;
                if !out.contains(&leg) {
                    out.push(leg);
                }
            }
            Some(out)
        }
        None => None,
    };
    let oracle_argv: Option<Vec<String>> = args
        .oracle
        .as_deref()
        .map(|s| s.split_whitespace().map(str::to_owned).collect());

    let (manifest, loaded, baseline) = run_kayo_flow(
        &args.manifest,
        legs_override.as_deref(),
        oracle_argv.as_deref(),
    )?;

    let mut_report = if let Some(mutations_path) = &args.mutations {
        let full_catalog = MutationCatalog::load(mutations_path)?;
        full_catalog.validate()?;
        let (selected_catalog, _) = select_check_mutations(&full_catalog, args)?;
        let spec_root = resolve_spec_root_dir(&args.manifest, &manifest);

        let mut mut_inputs = Vec::with_capacity(selected_catalog.mutation.len());
        for spec in &selected_catalog.mutation {
            let mut overrides = BTreeMap::new();
            for target_file in spec.target_files() {
                let abs = spec_root.join(target_file);
                let orig = fs::read_to_string(&abs)?;
                let patched = spec.apply_to_source(target_file, &orig)?;
                if let Ok(canon) = fs::canonicalize(&abs) {
                    overrides.insert(canon, patched.clone());
                }
                overrides.insert(abs, patched);
            }
            mut_inputs.push(KayoFlowMutationInput {
                id: spec.id.clone(),
                misunderstanding: spec.misunderstanding.clone(),
                expect_survive: matches!(
                    spec.expect,
                    Some(kayo_check::MutationExpectation::Survive)
                ),
                overrides,
            });
        }
        Some(run_kayo_flow_mutations(
            &manifest,
            &loaded,
            &baseline,
            &mut_inputs,
            legs_override.as_deref(),
            args.full,
        )?)
    } else {
        None
    };

    let clean = baseline.is_clean() && mut_report.as_ref().is_none_or(|m| m.does_not_hold == 0);
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "baseline": baseline,
            "mutations": mut_report,
        }))?;
        out.push('\n');
        return Ok((clean, out));
    }
    let mut text = baseline.render_text();
    if let Some(m) = &mut_report {
        text.push_str(&m.render_text());
    }
    Ok((clean, text))
}

#[expect(clippy::too_many_lines)]
fn run_check(args: &CheckArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let resolved_manifest = resolve_hillclimb_manifest(&args.manifest);
    if resolved_manifest != args.manifest {
        let mut resolved_args = args.clone();
        resolved_args.manifest = resolved_manifest;
        return run_check(&resolved_args, json_output);
    }
    if args.snapshot.is_none() && is_kayo_flow_manifest(&args.manifest) {
        return run_kayo_flow_check(args, json_output);
    }
    if args.snapshot.is_none() && manifest_has_spec_section(&args.manifest) {
        return run_flow_check(args, json_output);
    }

    let manifest = CorpusManifest::load(&args.manifest)?;
    let manifest_dir = manifest_parent(&args.manifest);
    let cases = manifest.discover_cases(manifest_dir)?;
    let projections = manifest.resolve_projections()?;
    let checks = manifest.check_definitions()?;
    let properties = manifest.property_checks()?;

    let cache_entries = match &args.cache_dir {
        Some(dir) => Some(CasStore::open(dir)?.entry_count()?),
        None => None,
    };

    let (lockfile_loaded, lockfile_entries, assumed_totals, underspecified) =
        if let Some(lock_path) = &args.lockfile {
            let lock = Lockfile::load(lock_path)?;
            let _digests = lock.referenced_digests()?;
            let (assumed, underspec) = aggregate_lock_assumptions(&lock);
            if args.deny_assumed && lock.has_reachable_assumptions() {
                return Err(CliError::PolicyViolation(format!(
                    "--deny-assumed rejected lockfile `{}` ({assumed} assumed-total, {underspec} underspecified)",
                    lock_path.display()
                )));
            }
            let total_entries = lock.run.len()
                + lock.coverage.len()
                + lock.compare.len()
                + lock.query.len();
            (true, total_entries, assumed, underspec)
        } else {
            (false, 0, 0, 0)
        };

    let snapshot_summary = match &args.snapshot {
        Some(snapshot_path) => Some(run_check_with_snapshot(
            snapshot_path,
            &manifest,
            &cases,
            &checks,
        )?),
        None => None,
    };
    let clean = snapshot_summary
        .as_ref()
        .is_none_or(|snap| snap.failed == 0);

    let report = CheckCommandReport {
        manifest: args.manifest.clone(),
        discovered_cases: cases.len(),
        checks: checks.len(),
        properties: properties.len(),
        projections: projections.len(),
        cache_entries,
        lockfile_loaded,
        lockfile_entries,
        reachable_assumed_totals: assumed_totals,
        reachable_underspecified: underspecified,
        deny_assumed: args.deny_assumed,
        timeout_millis: args.timeout.map(duration_millis_u64),
        snapshot: snapshot_summary,
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "checked {}: {} cases, {} checks, {} properties, {} projections",
        report.manifest.display(),
        report.discovered_cases,
        report.checks,
        report.properties,
        report.projections
    );
    if report.lockfile_loaded {
        let _ = writeln!(
            out,
            "lockfile: {} entries (assumed_totals={}, underspecified={})",
            report.lockfile_entries, report.reachable_assumed_totals, report.reachable_underspecified
        );
    }
    if let Some(snap) = &report.snapshot {
        let _ = writeln!(
            out,
            "snapshot {}: {} entries ({} requests), {} check(s) over {} case(s) [passed={}, failed={}, waived={}, inconclusive={}, hits={}, misses={}]",
            snap.archive_path.display(),
            snap.archive_entries,
            snap.unique_requests,
            snap.checks_evaluated,
            snap.total_cases,
            snap.passed,
            snap.failed,
            snap.waived,
            snap.inconclusive,
            snap.cache_hits,
            snap.cache_misses
        );
    }
    Ok((clean, out))
}

fn run_check_with_snapshot(
    snapshot_path: &Path,
    manifest: &CorpusManifest,
    cases: &[DiscoveredCase],
    checks: &[CheckDefinition],
) -> Result<SnapshotCheckSummary, CliError> {
    let oracle = Arc::new(SnapshotOracle::load(snapshot_path)?);
    let case_map = build_snapshot_case_map(&oracle, cases);
    let batch_cases = build_batch_cases(manifest, cases, SearchMode::SinglePath, None)?;

    let effective_checks: Vec<CheckDefinition> = if checks.is_empty() {
        vec![CheckDefinition {
            name: "snapshot".to_owned(),
            projection: ProjectionKind::CanonicalOutput,
            evaluators: vec![EvaluatorId::Adapter("snapshot".to_owned())],
        }]
    } else {
        checks.to_vec()
    };

    let mut unique_evaluators: BTreeSet<EvaluatorId> = BTreeSet::new();
    for check in &effective_checks {
        for eval_id in &check.evaluators {
            unique_evaluators.insert(eval_id.clone());
        }
    }

    let evaluators: Vec<Arc<dyn CaseEvaluator>> = unique_evaluators
        .into_iter()
        .map(|eval_id| build_snapshot_evaluator(eval_id, Arc::clone(&oracle), case_map.clone()))
        .collect();

    let telemetry = CollectingTelemetrySink::new();
    let runner = BatchRunner::new(&telemetry);
    let mut passed = 0_usize;
    let mut failed = 0_usize;
    let mut waived = 0_usize;
    let mut inconclusive = 0_usize;
    let mut cache_hits = 0_usize;
    let mut cache_misses = 0_usize;

    for check in &effective_checks {
        let output = runner.run_check_batch(check, &evaluators, &batch_cases, None)?;
        cache_hits += output.cache_hits;
        cache_misses += output.cache_misses;
        for entry in &output.verdicts {
            match entry.verdict.kind() {
                VerdictKind::Pass => passed += 1,
                VerdictKind::Fail => failed += 1,
                VerdictKind::Waived => waived += 1,
                VerdictKind::Inconclusive => inconclusive += 1,
            }
        }
    }

    Ok(SnapshotCheckSummary {
        archive_path: snapshot_path.to_path_buf(),
        checksum: oracle.archive().checksum.clone(),
        archive_entries: oracle.archive().entry_count(),
        unique_requests: oracle.unique_request_count(),
        checks_evaluated: effective_checks.len(),
        total_cases: batch_cases.len(),
        passed,
        failed,
        waived,
        inconclusive,
        cache_hits,
        cache_misses,
    })
}

fn build_snapshot_evaluator(
    eval_id: EvaluatorId,
    oracle: Arc<SnapshotOracle>,
    case_map: Vec<(CaseId, String)>,
) -> Arc<dyn CaseEvaluator> {
    let lane = infer_answer_lane(&eval_id);
    let mut evaluator = SnapshotEvaluator::new(eval_id, oracle).with_case_map(case_map);
    if let Some(pinned) = lane {
        evaluator = evaluator.with_lane(pinned);
    }
    Arc::new(evaluator)
}

fn infer_answer_lane(eval_id: &EvaluatorId) -> Option<AnswerLane> {
    let name = match eval_id {
        EvaluatorId::Adapter(name) => name.to_ascii_lowercase(),
        EvaluatorId::Baseline(_) | EvaluatorId::Mutant { .. } => return None,
    };
    if name.contains("llvm") {
        Some(AnswerLane::ReferenceKLlvm)
    } else if name.contains("krust") {
        Some(AnswerLane::KrustDirect)
    } else if name.contains("l2") {
        Some(AnswerLane::ReferenceKL2)
    } else if name.contains("reference-k") || name.contains("ref-k") || name.contains("haskell") {
        Some(AnswerLane::ReferenceKHaskell)
    } else {
        None
    }
}

fn build_snapshot_case_map(
    oracle: &SnapshotOracle,
    cases: &[DiscoveredCase],
) -> Vec<(CaseId, String)> {
    let mut mappings = Vec::new();
    for case in cases {
        if oracle.resolve(&case.id.0, None).is_some() {
            continue;
        }
        if let Some(stem) = case.program_path.file_stem().and_then(|s| s.to_str())
            && oracle.resolve(stem, None).is_some()
        {
            mappings.push((case.id.clone(), stem.to_owned()));
            continue;
        }
        if let Some(parent_name) = case
            .program_path
            .parent()
            .and_then(Path::file_name)
            .and_then(|s| s.to_str())
            && oracle.resolve(parent_name, None).is_some()
        {
            mappings.push((case.id.clone(), parent_name.to_owned()));
        }
    }
    mappings
}

fn build_batch_cases(
    manifest: &CorpusManifest,
    cases: &[DiscoveredCase],
    search_mode: SearchMode,
    timeout: Option<Duration>,
) -> Result<Vec<(CaseId, RunRequest, JudgePolicy)>, CliError> {
    let mut budget = ExecutionBudget::unbounded();
    if let Some(deadline) = timeout {
        budget = budget.with_wall_deadline(deadline);
    }

    let mut out = Vec::with_capacity(cases.len());
    for case in cases {
        let pattern = fs::read_to_string(&case.program_path)
            .ok()
            .and_then(|raw| parse_pattern(&raw).ok())
            .unwrap_or_else(|| Pattern::StringLiteral(case.id.0.clone()));
        let request = RunRequest::single_path(pattern)
            .with_search_mode(search_mode)
            .with_budget(budget);
        let policy = manifest.judge_policy_for(&case.id)?;
        out.push((case.id.clone(), request, policy));
    }
    Ok(out)
}

fn run_mutate(args: &MutateArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let use_json = json_output || args.format == MutateFormat::Json;
    let full_catalog = MutationCatalog::load(&args.catalog)?;
    full_catalog.validate()?;
    let selected_catalog =
        filter_mutation_catalog(&full_catalog, args.filter.as_deref(), args.limit);
    let stats = selected_catalog.stats();

    let theory_mutations = load_theory_mutations(args.theory.as_deref())?;

    if args.dry_run {
        return run_mutate_dry_run(
            args,
            full_catalog.len(),
            &selected_catalog,
            stats,
            theory_mutations,
            use_json,
        );
    }

    run_mutate_campaign(
        args,
        full_catalog.len(),
        &selected_catalog,
        stats,
        theory_mutations,
        use_json,
    )
}

fn filter_mutation_catalog(
    catalog: &MutationCatalog,
    filter: Option<&str>,
    limit: Option<usize>,
) -> MutationCatalog {
    let needle = filter.map(str::to_ascii_lowercase);
    let iter = catalog.mutation.iter().filter(|spec| {
        needle.as_ref().is_none_or(|sub| {
            spec.id.to_ascii_lowercase().contains(sub)
                || spec.misunderstanding.to_ascii_lowercase().contains(sub)
        })
    });
    let selected: Vec<MutationSpec> = match limit {
        Some(max) => iter.take(max).cloned().collect(),
        None => iter.cloned().collect(),
    };
    MutationCatalog { mutation: selected }
}

fn load_theory_mutations(theory_path: Option<&Path>) -> Result<Vec<String>, CliError> {
    let Some(path) = theory_path else {
        return Ok(Vec::new());
    };
    let compiled = compile_project_or_path(path)?;
    Ok(generate_core_mutants(&compiled.core, 256)
        .into_iter()
        .map(|(id, _)| id)
        .collect())
}

fn collect_source_roots(catalog_path: &Path, manifest_path: &Path) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    let catalog_dir = manifest_parent(catalog_path).to_path_buf();
    roots.push(catalog_dir.clone());
    let manifest_dir = manifest_parent(manifest_path).to_path_buf();
    if manifest_dir != catalog_dir {
        roots.push(manifest_dir);
    }
    roots
}

fn verify_catalog_source_patching(
    catalog: &MutationCatalog,
    source_roots: &[PathBuf],
) -> (usize, Vec<MutantPatchFailure>) {
    let mut source_cache: BTreeMap<PathBuf, Result<String, String>> = BTreeMap::new();
    let mut verified = 0_usize;
    let mut failures = Vec::new();

    for spec in &catalog.mutation {
        let mut mutant_ok = true;
        for target_file in spec.target_files() {
            let source_res = source_cache
                .entry(target_file.to_path_buf())
                .or_insert_with(|| read_target_source(target_file, source_roots));
            match source_res {
                Ok(source) => {
                    if let Err(err) = spec.apply_to_source(target_file, source) {
                        mutant_ok = false;
                        failures.push(MutantPatchFailure {
                            mutation_id: spec.id.clone(),
                            file: target_file.to_path_buf(),
                            reason: err.to_string(),
                        });
                    }
                }
                Err(reason) => {
                    mutant_ok = false;
                    failures.push(MutantPatchFailure {
                        mutation_id: spec.id.clone(),
                        file: target_file.to_path_buf(),
                        reason: reason.clone(),
                    });
                }
            }
        }
        if mutant_ok {
            verified += 1;
        }
    }

    (verified, failures)
}

fn read_target_source(target_file: &Path, source_roots: &[PathBuf]) -> Result<String, String> {
    if target_file.is_absolute() && target_file.is_file() {
        return fs::read_to_string(target_file)
            .map_err(|err| format!("failed to read `{}`: {err}", target_file.display()));
    }
    for root in source_roots {
        let candidate = root.join(target_file);
        if candidate.is_file() {
            return fs::read_to_string(&candidate)
                .map_err(|err| format!("failed to read `{}`: {err}", candidate.display()));
        }
    }
    Err(format!(
        "target source file `{}` not found under [{}]",
        target_file.display(),
        source_roots
            .iter()
            .map(|p| p.display().to_string())
            .collect::<Vec<_>>()
            .join(", ")
    ))
}

fn find_flow_manifest_for_mutate(catalog: &Path, manifest: &Path) -> Option<PathBuf> {
    if manifest.is_file() && manifest_has_spec_section(manifest) {
        return Some(manifest.to_path_buf());
    }
    let catalog_dir = manifest_parent(catalog);
    for candidate_name in ["kayo.toml", "FLOW.toml"] {
        let candidate = catalog_dir.join(candidate_name);
        if candidate.is_file() && manifest_has_spec_section(&candidate) {
            return Some(candidate);
        }
    }
    None
}

fn run_mutate_dry_run(
    args: &MutateArgs,
    total_catalog_mutations: usize,
    selected_catalog: &MutationCatalog,
    stats: MutationCatalogStats,
    theory_mutations: Vec<String>,
    use_json: bool,
) -> Result<(bool, String), CliError> {
    let (patch_verified, patch_failures) =
        if let Some(flow_manifest) = find_flow_manifest_for_mutate(&args.catalog, &args.manifest) {
            let flow = load_kore_flow(&flow_manifest)?;
            if flow.spec.entry.is_file() {
                let resolution = resolve_flow_mutations(&flow, selected_catalog)?;
                let failures: Vec<MutantPatchFailure> = resolution
                    .entries
                    .into_iter()
                    .filter_map(|e| {
                        e.error.map(|reason| MutantPatchFailure {
                            mutation_id: e.id,
                            file: flow.spec.entry_relative.clone(),
                            reason,
                        })
                    })
                    .collect();
                (resolution.resolved, failures)
            } else {
                let source_roots = collect_source_roots(&args.catalog, &args.manifest);
                verify_catalog_source_patching(selected_catalog, &source_roots)
            }
        } else {
            let source_roots = collect_source_roots(&args.catalog, &args.manifest);
            verify_catalog_source_patching(selected_catalog, &source_roots)
        };

    let discovered_cases = if args.manifest.is_file() {
        let manifest = CorpusManifest::load(&args.manifest)?;
        let manifest_dir = manifest_parent(&args.manifest);
        Some(manifest.discover_cases(manifest_dir)?.len())
    } else {
        None
    };

    let snapshot_entries = match &args.snapshot {
        Some(path) => Some(SnapshotOracle::load(path)?.archive().entry_count()),
        None => None,
    };

    let hints_loaded = match &args.hints {
        Some(path) if path.is_file() => {
            let _ = HintsFile::load(path)?;
            true
        }
        _ => false,
    };

    let clean = patch_failures.is_empty();
    let report = MutateDryRunReport {
        catalog: args.catalog.clone(),
        manifest: args.manifest.clone(),
        dry_run: true,
        total_catalog_mutations,
        selected_mutations: selected_catalog.len(),
        stats,
        patch_verified,
        patch_failures,
        discovered_cases,
        snapshot_entries,
        hints_loaded,
        theory_mutations,
    };

    if use_json {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }

    Ok((clean, render_mutate_dry_run_text(&report)))
}

fn render_mutate_dry_run_text(report: &MutateDryRunReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "mutate (dry-run) {}: selected {}/{} mutations",
        report.catalog.display(),
        report.selected_mutations,
        report.total_catalog_mutations
    );
    let _ = writeln!(
        out,
        "  stats: edits={} (deletions={}, rule_anchored={}), inserts={}, target_files={}",
        report.stats.total_edits,
        report.stats.deletion_edits,
        report.stats.rule_anchored_edits,
        report.stats.total_inserts,
        report.stats.target_files.len()
    );
    if !report.stats.by_kind.is_empty() {
        let kinds = report
            .stats
            .by_kind
            .iter()
            .map(|(kind, count)| format!("{kind:?}={count}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "  by_kind: {kinds}");
    }
    let _ = writeln!(
        out,
        "  source_patching: verified={}/{}, failures={}",
        report.patch_verified,
        report.selected_mutations,
        report.patch_failures.len()
    );
    if let Some(cases) = report.discovered_cases {
        let _ = writeln!(out, "  discovered_cases: {cases}");
    }
    if let Some(entries) = report.snapshot_entries {
        let _ = writeln!(out, "  snapshot_entries: {entries}");
    }
    for failure in &report.patch_failures {
        let _ = writeln!(
            out,
            "  patch_error [{}] {}: {}",
            failure.mutation_id,
            failure.file.display(),
            failure.reason
        );
    }
    out
}

struct CompiledMutationContext {
    spec_id: SpecId,
    compile_options: CompileOptions,
    baseline_sources: Vec<SourceFile>,
    runtime_config: Arc<RuntimeConfig>,
    cas: Arc<CasStore>,
}

struct CompiledBaseline {
    context: CompiledMutationContext,
    evaluator: Arc<dyn CaseEvaluator>,
}

fn prepare_compiled_mutation_context(
    manifest: &CorpusManifest,
    manifest_dir: &Path,
    spec_id: &SpecId,
    timeout: Option<Duration>,
    cas: Option<Arc<CasStore>>,
    telemetry: &CollectingTelemetrySink,
) -> Result<Option<CompiledBaseline>, CliError> {
    let Some(spec_section) = &manifest.spec else {
        return Ok(None);
    };
    let entry_path = if spec_section.entry.is_absolute() {
        spec_section.entry.clone()
    } else {
        manifest_dir.join(&spec_section.entry)
    };
    if !entry_path.is_file() {
        return Ok(None);
    }

    let compile_options = CompileOptions {
        main_file: entry_path,
        main_module: spec_section.main_module.clone(),
        syntax_module: spec_section.syntax_module.clone(),
        include_dirs: vec![manifest_dir.to_path_buf()],
        emit_standard_kore: false,
    };
    let baseline_sources = load_sources_from_disk(&compile_options)?;
    let baseline_ws =
        CompiledWorkspace::compile_from_sources(&baseline_sources, &compile_options, telemetry)?;

    let mut budget = ExecutionBudget::unbounded();
    if let Some(deadline) = timeout {
        budget = budget.with_wall_deadline(deadline);
    }
    let runtime_config = Arc::new(RuntimeConfig::new().with_budget(budget));
    let engine = NativeSymbolicEngine::from_kore_definition(
        baseline_ws.definition(),
        &spec_section.main_module,
        Arc::clone(&runtime_config),
    )?;

    let cas_store = match cas {
        Some(existing) => existing,
        None => Arc::new(CasStore::open(manifest_dir.join(".kayo").join("cas"))?),
    };
    let evaluator: Arc<dyn CaseEvaluator> = Arc::new(DirectEvaluator::new(
        EvaluatorId::Baseline(spec_id.clone()),
        Arc::new(engine),
        Arc::clone(&cas_store),
    ));

    let context = CompiledMutationContext {
        spec_id: spec_id.clone(),
        compile_options,
        baseline_sources,
        runtime_config,
        cas: cas_store,
    };
    Ok(Some(CompiledBaseline { context, evaluator }))
}

fn patch_compiled_mutant(
    ctx: &CompiledMutationContext,
    mutation: &MutationSpec,
) -> MutantPatchDecision {
    let mut patched_sources = ctx.baseline_sources.clone();
    for target_file in mutation.target_files() {
        let Some(entry) = patched_sources.iter_mut().find(|sf| {
            sf.path == target_file
                || sf.path.ends_with(target_file)
                || sf.path.file_name() == target_file.file_name()
        }) else {
            return MutantPatchDecision::BuildError {
                reason: format!(
                    "target source `{}` not present in compiled workspace sources",
                    target_file.display()
                ),
            };
        };
        match mutation.apply_to_source(target_file, &entry.contents) {
            Ok(updated) => entry.contents = updated,
            Err(err) => {
                return MutantPatchDecision::BuildError {
                    reason: err.to_string(),
                };
            }
        }
    }

    let workspace = match CompiledWorkspace::compile_from_sources(
        &patched_sources,
        &ctx.compile_options,
        &NullTelemetrySink,
    ) {
        Ok(ws) => ws,
        Err(err) => {
            return MutantPatchDecision::BuildError {
                reason: format!("mutant compilation failed: {err}"),
            };
        }
    };

    let engine = match NativeSymbolicEngine::from_kore_definition(
        workspace.definition(),
        &ctx.compile_options.main_module,
        Arc::clone(&ctx.runtime_config),
    ) {
        Ok(engine) => engine,
        Err(err) => {
            return MutantPatchDecision::BuildError {
                reason: format!("mutant engine build failed: {err}"),
            };
        }
    };

    let eval_id = EvaluatorId::Mutant {
        spec: ctx.spec_id.clone(),
        mutation: mutation.id.clone(),
    };
    MutantPatchDecision::Evaluate(Arc::new(DirectEvaluator::new(
        eval_id,
        Arc::new(engine),
        Arc::clone(&ctx.cas),
    )))
}

struct CampaignBaseline {
    evaluator: Arc<dyn CaseEvaluator>,
    compiled_context: Option<Arc<CompiledMutationContext>>,
}

fn select_campaign_baseline(
    spec_id: &SpecId,
    cases: &[DiscoveredCase],
    snapshot_oracle: Option<&Arc<SnapshotOracle>>,
    compiled: Option<CompiledBaseline>,
) -> Result<CampaignBaseline, CliError> {
    match (snapshot_oracle, compiled) {
        (Some(oracle), Some(built)) => {
            let case_map = build_snapshot_case_map(oracle, cases);
            let evaluator = build_snapshot_evaluator(
                EvaluatorId::Baseline(spec_id.clone()),
                Arc::clone(oracle),
                case_map,
            );
            Ok(CampaignBaseline {
                evaluator,
                compiled_context: Some(Arc::new(built.context)),
            })
        }
        (Some(oracle), None) => {
            let case_map = build_snapshot_case_map(oracle, cases);
            let evaluator = build_snapshot_evaluator(
                EvaluatorId::Baseline(spec_id.clone()),
                Arc::clone(oracle),
                case_map,
            );
            Ok(CampaignBaseline {
                evaluator,
                compiled_context: None,
            })
        }
        (None, Some(built)) => Ok(CampaignBaseline {
            evaluator: built.evaluator,
            compiled_context: Some(Arc::new(built.context)),
        }),
        (None, None) => Err(CliError::PolicyViolation(
            "kayo mutate requires either a compilable [spec] in manifest or `--snapshot <path.zst>` (or pass `--dry-run`)"
                .to_owned(),
        )),
    }
}

fn prepare_mutant_decision(
    compiled_ctx: Option<&Arc<CompiledMutationContext>>,
    source_roots: &[PathBuf],
    mutation: &MutationSpec,
) -> MutantPatchDecision {
    if let Some(ctx) = compiled_ctx {
        return patch_compiled_mutant(ctx, mutation);
    }
    for target_file in mutation.target_files() {
        match read_target_source(target_file, source_roots) {
            Ok(source) => {
                if let Err(err) = mutation.apply_to_source(target_file, &source) {
                    return MutantPatchDecision::BuildError {
                        reason: err.to_string(),
                    };
                }
            }
            Err(reason) => return MutantPatchDecision::BuildError { reason },
        }
    }
    MutantPatchDecision::Pruned {
        reason: "no compilable [spec] configured for live mutant execution".to_owned(),
    }
}

fn render_mutate_campaign_output(
    output: &MutateCampaignOutput,
    use_json: bool,
) -> Result<String, CliError> {
    if use_json {
        let mut out = serde_json::to_string_pretty(output)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "mutate {}: {}/{} mutants over {} cases [killed={}, survived={}, equivalent={}, waived={}, inconclusive={}, build_errors={}, cache_hits={}, cache_misses={}]",
        output.catalog.display(),
        output.selected_mutations,
        output.total_catalog_mutations,
        output.discovered_cases,
        output.campaign.killed,
        output.campaign.survived,
        output.campaign.equivalent_survived,
        output.campaign.waived,
        output.campaign.inconclusive,
        output.campaign.build_errors,
        output.campaign.cache_hits,
        output.campaign.cache_misses
    );
    Ok(out)
}

fn run_mutate_campaign(
    args: &MutateArgs,
    total_catalog_mutations: usize,
    selected_catalog: &MutationCatalog,
    stats: MutationCatalogStats,
    theory_mutations: Vec<String>,
    use_json: bool,
) -> Result<(bool, String), CliError> {
    let manifest = CorpusManifest::load(&args.manifest)?;
    let manifest_dir = manifest_parent(&args.manifest);
    let cases = manifest.discover_cases(manifest_dir)?;

    let mut hints = match &args.hints {
        Some(path) if path.is_file() => HintsFile::load(path)?,
        _ => HintsFile::default(),
    };
    let explicit_cas = match &args.cache_dir {
        Some(dir) => Some(Arc::new(CasStore::open(dir)?)),
        None => None,
    };

    let spec_id = manifest.spec.as_ref().map_or_else(
        || SpecId("default".to_owned()),
        |spec| SpecId(spec.main_module.to_ascii_lowercase()),
    );
    let resolved_projections = manifest.resolve_projections()?;
    let projection = resolved_projections
        .get("answer")
        .or_else(|| resolved_projections.values().next())
        .cloned()
        .unwrap_or(ProjectionKind::CanonicalOutput);

    let snapshot_oracle = match &args.snapshot {
        Some(path) => Some(Arc::new(SnapshotOracle::load(path)?)),
        None => None,
    };
    let snapshot_entries = snapshot_oracle
        .as_ref()
        .map(|oracle| oracle.archive().entry_count());

    let telemetry = CollectingTelemetrySink::new();
    let compiled = prepare_compiled_mutation_context(
        &manifest,
        manifest_dir,
        &spec_id,
        args.timeout,
        explicit_cas.clone(),
        &telemetry,
    )?;
    let CampaignBaseline {
        evaluator: baseline,
        compiled_context,
    } = select_campaign_baseline(&spec_id, &cases, snapshot_oracle.as_ref(), compiled)?;

    let source_roots = collect_source_roots(&args.catalog, &args.manifest);
    let patcher = FnMutationPatcher::new(move |mutation: &MutationSpec| {
        prepare_mutant_decision(compiled_context.as_ref(), &source_roots, mutation)
    });

    let campaign_cases =
        build_batch_cases(&manifest, &cases, SearchMode::from(args.search), args.timeout)?;
    let config = MutationCampaignConfig::new(spec_id, projection);
    let mut campaign = MutationCampaign::with_telemetry(config, &telemetry);
    if let Some(cas) = explicit_cas.as_deref() {
        campaign = campaign.with_cas(cas);
    }
    let campaign_report = campaign.run(
        selected_catalog,
        &baseline,
        &patcher,
        &campaign_cases,
        &mut hints,
        None,
    )?;

    if let Some(hints_path) = &args.hints {
        hints.save_atomic(hints_path)?;
    }

    let cache_entries = match explicit_cas.as_deref() {
        Some(store) => Some(store.entry_count()?),
        None => None,
    };
    let clean = campaign_report.is_clean();

    let output = MutateCampaignOutput {
        catalog: args.catalog.clone(),
        manifest: args.manifest.clone(),
        dry_run: false,
        total_catalog_mutations,
        selected_mutations: selected_catalog.len(),
        stats,
        discovered_cases: cases.len(),
        snapshot_entries,
        hints_path: args.hints.clone(),
        cache_entries,
        theory_mutations,
        search_mode: args.search,
        deny_assumed: args.deny_assumed,
        timeout_millis: args.timeout.map(duration_millis_u64),
        campaign: campaign_report,
    };
    let rendered = render_mutate_campaign_output(&output, use_json)?;
    Ok((clean, rendered))
}

fn run_compare(args: &CompareArgs, json_output: bool) -> Result<String, CliError> {
    let manifest = CorpusManifest::load(&args.manifest)?;
    let manifest_dir = manifest_parent(&args.manifest);
    let cases = manifest.discover_cases(manifest_dir)?;
    let projections = manifest.resolve_projections()?;
    let checks = manifest.check_definitions()?;
    let properties = manifest.property_checks()?;
    let cache_entries = match &args.cache_dir {
        Some(dir) => Some(CasStore::open(dir)?.entry_count()?),
        None => None,
    };

    let report = CompareCommandReport {
        manifest: args.manifest.clone(),
        discovered_cases: cases.len(),
        projections: projections.keys().cloned().collect(),
        checks: checks.into_iter().map(|c| c.name).collect(),
        properties: properties.into_iter().map(|p| p.name).collect(),
        cache_entries,
        search_mode: args.search,
        deny_assumed: args.deny_assumed,
        timeout_millis: args.timeout.map(duration_millis_u64),
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "compare {}: {} cases, {} projections, {} checks, {} properties",
        report.manifest.display(),
        report.discovered_cases,
        report.projections.len(),
        report.checks.len(),
        report.properties.len()
    );
    Ok(out)
}

fn run_coverage(args: &CoverageArgs, json_output: bool) -> Result<String, CliError> {
    let manifest = CorpusManifest::load(&args.manifest)?;
    let manifest_dir = manifest_parent(&args.manifest);
    let _cases = manifest.discover_cases(manifest_dir)?;

    let main_module = manifest
        .spec
        .as_ref()
        .map_or_else(|| "MAIN".to_owned(), |spec| spec.main_module.clone());
    let mut rules = Vec::new();
    let mut next_index = 0_u32;

    if let Some(lock_path) = &args.lockfile {
        let lock = Lockfile::load(lock_path)?;
        let (assumed, underspec) = aggregate_lock_assumptions(&lock);
        for _ in 0..assumed {
            rules.push(RuleMetadata {
                rule_index: next_index,
                package: "workspace".to_owned(),
                module: main_module.clone(),
                label: None,
                kind: RuleKind::AssumedTotal,
                reachable: true,
            });
            next_index = next_index.saturating_add(1);
        }
        for _ in 0..underspec {
            rules.push(RuleMetadata {
                rule_index: next_index,
                package: "workspace".to_owned(),
                module: main_module.clone(),
                label: None,
                kind: RuleKind::Underspecified,
                reachable: true,
            });
            next_index = next_index.saturating_add(1);
        }
    }

    let delegation = DelegationPolicy {
        delegate_packages: args.delegate_packages.iter().cloned().collect(),
        delegate_modules: args.delegate_modules.iter().cloned().collect(),
    };
    let model = CoverageModel::new(rules);
    let report = model.report(&delegation);

    if let Err(violations) = report.enforce_policy(args.deny_assumed) {
        return Err(CliError::PolicyViolation(format!(
            "--deny-assumed failed with {} reachable assumption violation(s)",
            violations.len()
        )));
    }

    if json_output {
        let mut out = report.summary_json()?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "coverage {}: total={}, covered={}, uncovered={}, delegated={}, assumed_totals={}, underspecified={}",
        args.manifest.display(),
        report.total_rules,
        report.covered_rules,
        report.uncovered_rules,
        report.delegated_rules,
        report.reachable_assumed_totals,
        report.reachable_underspecified
    );
    Ok(out)
}

fn run_fuzz(args: &FuzzArgs, json_output: bool) -> Result<String, CliError> {
    let bundle = CompiledBundle::load(&args.bundle)?;
    let report = FuzzCommandReport {
        bundle_dir: args.bundle.clone(),
        main_module: bundle.manifest.main_module,
        definition_digest: bundle.manifest.definition_digest.to_string(),
        sentence_count: bundle.manifest.sentence_count,
        seed: args.seed,
        iterations: args.iterations,
        search_mode: args.search,
        timeout_millis: args.timeout.map(duration_millis_u64),
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "fuzz {} (digest {}, seed={}, iterations={}, search={:?})",
        report.main_module,
        report.definition_digest,
        report.seed,
        report.iterations,
        report.search_mode
    );
    Ok(out)
}

fn run_gc(args: &GcArgs, json_output: bool) -> Result<String, CliError> {
    let store = CasStore::open(&args.cache_dir)?;
    let mut sources =
        Vec::with_capacity(args.active_lockfiles.len() + args.active_digest_lists.len());
    for lockfile in &args.active_lockfiles {
        sources.push(ActiveKeySource::Lockfile(lockfile.clone()));
    }
    for digest_list in &args.active_digest_lists {
        sources.push(ActiveKeySource::DigestListFile(digest_list.clone()));
    }
    let report = store.gc_with_config(
        &sources,
        GcOptions {
            dry_run: args.dry_run,
            allow_empty_roots: args.all,
            ..GcOptions::default()
        },
    )?;

    if json_output {
        let mut out = report.summary_json()?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let mode = if report.dry_run { "dry-run" } else { "swept" };
    let _ = writeln!(
        out,
        "gc ({mode}): total={}, kept={} ({} B), swept={} ({} B) in {} us",
        report.total_before,
        report.kept_entries,
        report.kept_bytes,
        report.swept_entries,
        report.swept_bytes,
        report.elapsed_micros
    );
    Ok(out)
}

fn run_render(args: &RenderArgs, json_output: bool) -> Result<String, CliError> {
    let manifest = CorpusManifest::load(&args.manifest)?;
    let manifest_dir = manifest_parent(&args.manifest);
    let cases = manifest.discover_cases(manifest_dir)?;

    let (lock_loaded, lock_run, lock_cov, lock_cmp, lock_qry, assumed, underspec) =
        if let Some(lock_path) = &args.lockfile {
            let lock = Lockfile::load(lock_path)?;
            let (a, u) = aggregate_lock_assumptions(&lock);
            (
                true,
                lock.run.len(),
                lock.coverage.len(),
                lock.compare.len(),
                lock.query.len(),
                a,
                u,
            )
        } else {
            (false, 0, 0, 0, 0, 0, 0)
        };

    let report = RenderSummaryReport {
        manifest: args.manifest.clone(),
        spec_main_module: manifest.spec.as_ref().map(|s| s.main_module.clone()),
        discovered_cases: cases.len(),
        checks: manifest.check.len(),
        properties: manifest.property.len(),
        lockfile_loaded: lock_loaded,
        lock_run_entries: lock_run,
        lock_coverage_entries: lock_cov,
        lock_compare_entries: lock_cmp,
        lock_query_entries: lock_qry,
        reachable_assumed_totals: assumed,
        reachable_underspecified: underspec,
    };

    if json_output || args.format == RenderFormat::Json {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(out, "# Kayo Corpus Report\n");
    let _ = writeln!(out, "- Manifest: `{}`", report.manifest.display());
    if let Some(module) = &report.spec_main_module {
        let _ = writeln!(out, "- Main module: `{module}`");
    }
    let _ = writeln!(out, "- Discovered cases: {}", report.discovered_cases);
    let _ = writeln!(out, "- Checks: {}", report.checks);
    let _ = writeln!(out, "- Properties: {}", report.properties);
    if report.lockfile_loaded {
        let _ = writeln!(
            out,
            "- Lockfile sections: run={}, coverage={}, compare={}, query={}",
            report.lock_run_entries,
            report.lock_coverage_entries,
            report.lock_compare_entries,
            report.lock_query_entries
        );
        let _ = writeln!(
            out,
            "- Reachable assumptions: assumed_totals={}, underspecified={}",
            report.reachable_assumed_totals, report.reachable_underspecified
        );
    }
    Ok(out)
}

fn run_daemon(args: &DaemonArgs) -> Result<(), CliError> {
    let mut daemon = WorkspaceDaemon::with_cache_dir(args.cache_dir.clone())?;
    let stdin = io::stdin();
    let stdout = io::stdout();
    let _handled = daemon.serve_jsonl(stdin.lock(), stdout.lock())?;
    Ok(())
}

fn run_bench(args: &BenchArgs, json_output: bool) -> Result<bool, BenchError> {
    let allowlist = SemanticsAllowlist::default_registry();
    if let Some(semantics) = &args.semantics {
        allowlist.validate(semantics)?;
    }

    let registry = kore_benchmark_registry();
    let selected = filter_benchmarks(&registry, args.semantics.as_deref(), args.filter.as_deref());

    if args.list || args.binary.is_none() {
        let rendered = if json_output {
            render_registry_json(&selected)?
        } else {
            render_registry_markdown(&selected)
        };
        print!("{rendered}");
        if json_output {
            println!();
        }
        return Ok(true);
    }

    let Some(binary) = args.binary.clone() else {
        return Ok(true);
    };
    let engine = match args.engine {
        BenchEngineKind::Kayo => BenchmarkEngine::Kayo {
            binary,
            args: args.extra_args.clone(),
        },
        BenchEngineKind::Command => BenchmarkEngine::Command {
            program: binary,
            args: args.extra_args.clone(),
        },
    };
    let runner = BenchmarkRunner::new(allowlist, engine);
    let mut measurements = Vec::with_capacity(selected.len());
    for spec in selected {
        let measurement = runner.run_spec(spec, &args.input_digest, &[])?;
        measurements.push(measurement);
    }

    let all_passed = measurements.iter().all(|m| m.passed);
    let rendered = if json_output {
        render_measurements_json(&measurements)?
    } else {
        render_measurements_markdown(&measurements)
    };
    print!("{rendered}");
    if json_output {
        println!();
    }
    Ok(all_passed)
}

fn query_cached_oracle(
    cached: &CachedOracle,
    request: Option<&str>,
    matched: &mut Vec<crate::oracle::IndexedAnswer>,
) {
    let Some(req) = request else {
        return;
    };
    let mut hits = cached.lookup_by_request(req);
    if hits.is_empty()
        && let Some(resolved) = cached.resolve(req, None)
    {
        hits.push(resolved);
    }
    for hit in hits {
        if !matched.contains(&hit) {
            matched.push(hit);
        }
    }
}

fn run_oracle(args: &OracleArgs, json_output: bool) -> Result<(), OracleError> {
    let cache_dir = args
        .cache_dir
        .clone()
        .unwrap_or_else(default_reference_cache_dir);
    let cache_store = ReferenceCacheStore::new(cache_dir);

    let mut corpus_summary = None;
    let mut snapshot_summary = None;
    let mut matched_answers = Vec::new();

    if let Some(snapshot_path) = &args.snapshot {
        let cached = CachedOracle::from_snapshot_file(snapshot_path)?;
        snapshot_summary = cached.packed_summary();
        query_cached_oracle(&cached, args.request.as_deref(), &mut matched_answers);
    }

    if let Some(corpus_dir) = &args.corpus {
        let cached = CachedOracle::from_corpus_dir(corpus_dir)?;
        corpus_summary = cached.corpus_summary();
        if snapshot_summary.is_none() {
            snapshot_summary = cached.packed_summary();
        }
        query_cached_oracle(&cached, args.request.as_deref(), &mut matched_answers);
    }

    let legacy_cache = if let Some(legacy_dir) = &args.legacy_cache_dir {
        LegacyReferenceCacheIndex::scan(legacy_dir)?
    } else if let Some(default_legacy) = default_legacy_krust_cache_dir() {
        LegacyReferenceCacheIndex::scan(&default_legacy)?
    } else {
        None
    };

    let frozen_definition = if let Some(def_path) = &args.frozen_definition {
        let snapshot = FrozenDefinitionSnapshot::from_file(def_path)?;
        if let Some(expected) = &args.expected_definition_digest {
            snapshot.verify_digest(expected)?;
        }
        Some(snapshot)
    } else {
        None
    };

    let invocation = if let Some(tool) = &args.tool {
        let program = args
            .tool_program
            .clone()
            .unwrap_or_else(|| PathBuf::from(tool));
        let session = OracleSession::new(args.tier, cache_store.clone());
        let outcome = session.run_reference_k(&ReferenceKRequest {
            ref_k_version: args.ref_k_version.clone(),
            tool: tool.clone(),
            program,
            input_digest: args.input_digest.clone(),
            canonical_args: args.tool_args.clone(),
        })?;
        Some(InvocationSummary {
            tool: tool.clone(),
            cache_key: outcome.entry.key.digest,
            source: outcome.source,
            exit_code: outcome.entry.exit_code,
            stdout_bytes: outcome.entry.stdout.len(),
            stderr_bytes: outcome.entry.stderr.len(),
        })
    } else {
        None
    };

    let report = OracleReport {
        tier: args.tier,
        corpus: corpus_summary,
        snapshot: snapshot_summary,
        permanent_cache_dir: cache_store.root().to_path_buf(),
        permanent_cache_entries: cache_store.count_entries()?,
        legacy_cache,
        frozen_definition,
        invocation,
        matched_answers,
    };

    let rendered = if json_output {
        report.render_json()?
    } else {
        report.render_markdown()
    };
    print!("{rendered}");
    if json_output {
        println!();
    }
    Ok(())
}

fn run_migrate_corpus(args: &MigrateCorpusArgs, json_output: bool) -> Result<String, CliError> {
    let report = migrate_corpus(&MigrateOptions {
        source: args.source.clone(),
        dest: args.dest.clone(),
        dry_run: args.dry_run,
    })?;
    if json_output {
        Ok(report.render_json()?)
    } else {
        Ok(report.render_text())
    }
}

fn manifest_parent(path: &Path) -> &Path {
    match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    }
}

fn duration_millis_u64(duration: Duration) -> u64 {
    u64::try_from(duration.as_millis()).unwrap_or(u64::MAX)
}

fn duration_micros_u64(duration: Duration) -> u64 {
    u64::try_from(duration.as_micros()).unwrap_or(u64::MAX)
}

fn aggregate_lock_assumptions(lock: &Lockfile) -> (u64, u64) {
    let mut assumed = lock
        .run_assumptions
        .assumed_totals
        .saturating_add(lock.coverage_assumptions.assumed_totals)
        .saturating_add(lock.compare_assumptions.assumed_totals)
        .saturating_add(lock.query_assumptions.assumed_totals);
    let mut underspec = lock
        .run_assumptions
        .underspecified
        .saturating_add(lock.coverage_assumptions.underspecified)
        .saturating_add(lock.compare_assumptions.underspecified)
        .saturating_add(lock.query_assumptions.underspecified);
    for entry in lock
        .run
        .values()
        .chain(lock.coverage.values())
        .chain(lock.compare.values())
        .chain(lock.query.values())
    {
        assumed = assumed.saturating_add(entry.assumptions.assumed_totals);
        underspec = underspec.saturating_add(entry.assumptions.underspecified);
    }
    (assumed, underspec)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::time::Duration;

    use clap::Parser;
    use kayo_bundle::{
        BundleWriteOptions, CompiledBundle, MANIFEST_FILE_NAME, STANDARD_KORE_FILE_NAME,
    };
    use kayo_check::{ArtifactKind, CasStore, Lockfile, ReachableAssumptions};
    use kayo_hooks::EntryIndex;
    use kayo_kore::{digest_definition, parse_definition, parse_pattern, validate_definition};
    use tempfile::tempdir;

    use super::{
        BenchEngineKind, CheckArgs, Cli, CliError, Command, CompileArgs, DslAction, DslArgs,
        GcArgs, KoreAction, KoreArgs, MutateArgs, MutateFormat, RunArgs, SearchModeArg,
        parse_human_duration, parse_wasm_hook_spec, run_check, run_compile, run_dsl, run_gc,
        run_kore, run_mutate, run_symbolic,
    };
    use crate::oracle::OracleTier;

    const SAMPLE_K: &str = r#"
        module MINI
          syntax Bool ::= "true" [token] | "false" [token]
          syntax Bool [hook(BOOL.Bool)]
          syntax Int ::= r"[0-9]+" [token]
          syntax Int [hook(INT.Int)]
          syntax Exp ::= Int | "id" "(" Int ")" [function, klabel(id)]
          rule [id-int]: id(X:Int) => X
        endmodule
    "#;

    const SAMPLE_KORE: &str = r"
        []
        module MINI
          sort SortInt{} []
          symbol f{}(SortInt{}) : SortInt{} []
          axiom{} \equals{SortInt{}, SortInt{}}(f{}(X:SortInt{}), X:SortInt{}) []
        endmodule []
    ";

    const EXECUTABLE_KORE: &str = r#"
        []
        module BASE
          hooked-sort SortInt{} [hook{}("INT.Int")]
          hooked-sort SortBool{} [hook{}("BOOL.Bool")]
          hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
        endmodule []

        module MAIN
          import BASE []
          sort SortState{} []
          symbol inc{}(SortInt{}) : SortInt{} [function{}(), total{}()]
          symbol st{}(SortInt{}) : SortState{} [constructor{}()]
          symbol done{}(SortInt{}) : SortState{} [constructor{}()]

          axiom{}
            \implies{SortInt{}}(
              \top{SortInt{}}(),
              \equals{SortInt{}, SortInt{}}(
                inc{}(X:SortInt{}),
                \and{SortInt{}}(addInt{}(X:SortInt{}, \dv{SortInt{}}("1")), \top{SortInt{}}())
              )
            )
            [label{}("inc-eq")]

          axiom{}
            \rewrites{SortState{}}(
              \and{SortState{}}(st{}(\dv{SortInt{}}("0")), \top{SortState{}}()),
              \and{SortState{}}(st{}(inc{}(\dv{SortInt{}}("0"))), \top{SortState{}}())
            )
            [label{}("step-zero")]

          axiom{}
            \rewrites{SortState{}}(
              st{}(\dv{SortInt{}}("1")),
              done{}(addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("1")))
            )
            [label{}("branch-two")]

          axiom{}
            \rewrites{SortState{}}(
              st{}(\dv{SortInt{}}("1")),
              done{}(addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")))
            )
            [label{}("branch-three")]
        endmodule []
    "#;

    #[test]
    fn parse_human_duration_handles_standard_units_and_rejects_invalid() {
        assert_eq!(
            parse_human_duration("500ms").expect("500ms"),
            Duration::from_millis(500)
        );
        assert_eq!(
            parse_human_duration("10s").expect("10s"),
            Duration::from_secs(10)
        );
        assert_eq!(
            parse_human_duration("2m").expect("2m"),
            Duration::from_secs(120)
        );
        assert_eq!(
            parse_human_duration("1h").expect("1h"),
            Duration::from_secs(3600)
        );
        assert_eq!(
            parse_human_duration("250us").expect("250us"),
            Duration::from_micros(250)
        );
        assert_eq!(
            parse_human_duration("100ns").expect("100ns"),
            Duration::from_nanos(100)
        );

        assert!(parse_human_duration("").is_err());
        assert!(parse_human_duration("42").is_err());
        assert!(parse_human_duration("ms").is_err());
        assert!(parse_human_duration("10d").is_err());
        assert!(parse_human_duration("-5s").is_err());
    }

    #[test]
    fn compile_subcommand_parses_all_flags() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "compile",
            "spec.k",
            "--main-module",
            "SPEC",
            "--syntax-module",
            "SPEC-SYNTAX",
            "-I",
            "include/a",
            "-I",
            "include/b",
            "--out",
            "build/bundle",
            "--emit-standard-kore",
            "--verify",
        ])
        .expect("parse kayo compile");
        assert!(parsed.json);
        match parsed.command {
            Command::Compile(args) => {
                assert_eq!(args.file, PathBuf::from("spec.k"));
                assert_eq!(args.main_module.as_deref(), Some("SPEC"));
                assert_eq!(args.syntax_module.as_deref(), Some("SPEC-SYNTAX"));
                assert_eq!(
                    args.include_dirs,
                    vec![PathBuf::from("include/a"), PathBuf::from("include/b")]
                );
                assert_eq!(args.out, Some(PathBuf::from("build/bundle")));
                assert!(args.bundle.is_none());
                assert!(!args.allow_incomplete);
                assert!(args.emit_standard_kore);
                assert!(args.verify);
            }
            other => panic!("expected Command::Compile, got {other:?}"),
        }
    }

    #[test]
    fn kore_digest_and_other_subverbs_parse() {
        let parsed = Cli::try_parse_from(["kayo", "kore", "digest", "definition.kore"])
            .expect("parse kayo kore digest");
        match parsed.command {
            Command::Kore(args) => match args.action {
                KoreAction::Digest {
                    file,
                    pattern,
                    alpha_invariant,
                } => {
                    assert_eq!(file, PathBuf::from("definition.kore"));
                    assert!(!pattern);
                    assert!(!alpha_invariant);
                }
                other => panic!("expected KoreAction::Digest, got {other:?}"),
            },
            other => panic!("expected Command::Kore, got {other:?}"),
        }

        for verb in ["parse", "print", "validate", "kast"] {
            let sub = Cli::try_parse_from(["kayo", "kore", verb, "definition.kore"])
                .expect("parse kayo kore subverb");
            assert!(matches!(sub.command, Command::Kore(_)));
        }
    }

    #[test]
    fn gc_dry_run_parses_with_active_lockfiles() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "gc",
            "--cache-dir",
            "/tmp/kayo-cas",
            "--active-lockfile",
            "a/kayo.lock",
            "--active-lockfile",
            "b/kayo.lock",
            "--dry-run",
        ])
        .expect("parse kayo gc --dry-run");
        match parsed.command {
            Command::Gc(args) => {
                assert_eq!(args.cache_dir, PathBuf::from("/tmp/kayo-cas"));
                assert_eq!(
                    args.active_lockfiles,
                    vec![PathBuf::from("a/kayo.lock"), PathBuf::from("b/kayo.lock")]
                );
                assert!(args.dry_run);
            }
            other => panic!("expected Command::Gc, got {other:?}"),
        }
    }

    #[test]
    fn daemon_parses_with_optional_cache_dir() {
        let default_daemon = Cli::try_parse_from(["kayo", "daemon"]).expect("parse kayo daemon");
        match default_daemon.command {
            Command::Daemon(args) => assert!(args.cache_dir.is_none()),
            other => panic!("expected Command::Daemon, got {other:?}"),
        }

        let with_cache = Cli::try_parse_from(["kayo", "daemon", "--cache-dir", "/tmp/cas"])
            .expect("parse kayo daemon --cache-dir");
        match with_cache.command {
            Command::Daemon(args) => assert_eq!(args.cache_dir, Some(PathBuf::from("/tmp/cas"))),
            other => panic!("expected Command::Daemon, got {other:?}"),
        }
    }

    #[test]
    fn check_and_symbolic_subcommands_parse_shared_flags() {
        let check_cli = Cli::try_parse_from([
            "kayo",
            "check",
            "FLOW.toml",
            "--cache-dir",
            "/tmp/cas",
            "--lockfile",
            "kayo.lock",
            "--deny-assumed",
            "--timeout",
            "2m",
        ])
        .expect("parse kayo check --deny-assumed");
        match check_cli.command {
            Command::Check(args) => {
                assert_eq!(args.manifest, PathBuf::from("FLOW.toml"));
                assert_eq!(args.cache_dir, Some(PathBuf::from("/tmp/cas")));
                assert_eq!(args.lockfile, Some(PathBuf::from("kayo.lock")));
                assert!(args.deny_assumed);
                assert_eq!(args.timeout, Some(Duration::from_secs(120)));
            }
            other => panic!("expected Command::Check, got {other:?}"),
        }

        let run_cli = Cli::try_parse_from([
            "kayo",
            "run",
            "build/bundle",
            "--search",
            "final-states",
            "--timeout",
            "500ms",
            "--max-steps",
            "50",
        ])
        .expect("parse kayo run");
        match run_cli.command {
            Command::Run(args) => {
                assert_eq!(args.bundle, PathBuf::from("build/bundle"));
                assert_eq!(args.search, SearchModeArg::FinalStates);
                assert_eq!(args.timeout, Some(Duration::from_millis(500)));
                assert_eq!(args.max_steps, Some(50));
            }
            other => panic!("expected Command::Run, got {other:?}"),
        }

        let compare_cli = Cli::try_parse_from([
            "kayo",
            "compare",
            "FLOW.toml",
            "--search",
            "all-states",
            "--timeout",
            "10s",
            "--deny-assumed",
        ])
        .expect("parse kayo compare");
        match compare_cli.command {
            Command::Compare(args) => {
                assert_eq!(args.search, SearchModeArg::AllStates);
                assert_eq!(args.timeout, Some(Duration::from_secs(10)));
                assert!(args.deny_assumed);
            }
            other => panic!("expected Command::Compare, got {other:?}"),
        }
    }

    #[test]
    fn end_to_end_compile_and_kore_execute_cleanly() {
        let dir = tempdir().expect("create tempdir");
        let k_file = dir.path().join("mini.k");
        fs::write(&k_file, SAMPLE_K).expect("write mini.k");
        let bundle_dir = dir.path().join("bundle");

        let compile_json = run_compile(
            &CompileArgs {
                file: k_file,
                main_module: Some("MINI".to_owned()),
                syntax_module: None,
                include_dirs: Vec::new(),
                out: Some(bundle_dir.clone()),
                bundle: None,
                allow_incomplete: false,
                emit_standard_kore: true,
                verify: true,
            },
            true,
        )
        .expect("compile succeeds");
        assert!(compile_json.contains("\"main_module\": \"MINI\""));
        assert!(bundle_dir.join(MANIFEST_FILE_NAME).is_file());
        assert!(bundle_dir.join(STANDARD_KORE_FILE_NAME).is_file());

        let kore_file = dir.path().join("sample.kore");
        fs::write(&kore_file, SAMPLE_KORE).expect("write sample.kore");
        let digest_out = run_kore(
            &KoreArgs {
                action: KoreAction::Digest {
                    file: kore_file.clone(),
                    pattern: false,
                    alpha_invariant: false,
                },
            },
            false,
        )
        .expect("kore digest succeeds");
        assert_eq!(digest_out.trim().len(), 64);

        let validate_out = run_kore(
            &KoreArgs {
                action: KoreAction::Validate {
                    file: kore_file.clone(),
                    pattern: false,
                },
            },
            true,
        )
        .expect("kore validate succeeds");
        assert!(validate_out.contains("\"valid\": true"));

        let kast_out = run_kore(
            &KoreArgs {
                action: KoreAction::Kast {
                    file: kore_file,
                    pattern: false,
                },
            },
            true,
        )
        .expect("kore kast succeeds");
        assert!(kast_out.contains("kore'Definition"));
    }

    #[test]
    fn end_to_end_gc_and_check_deny_assumed_execute_cleanly() {
        let dir = tempdir().expect("create tempdir");
        let cas_dir = dir.path().join("cas");
        let cas = CasStore::open(&cas_dir).expect("open cas");
        let _ = cas
            .put_blob(ArtifactKind::ProjectionValue, b"unreferenced")
            .expect("put blob");
        let refused = run_gc(
            &GcArgs {
                cache_dir: cas_dir.clone(),
                active_lockfiles: Vec::new(),
                active_digest_lists: Vec::new(),
                dry_run: true,
                all: false,
            },
            true,
        );
        assert!(
            refused.is_err(),
            "gc must refuse an empty root set unless --all is passed"
        );
        let gc_out = run_gc(
            &GcArgs {
                cache_dir: cas_dir.clone(),
                active_lockfiles: Vec::new(),
                active_digest_lists: Vec::new(),
                dry_run: true,
                all: true,
            },
            true,
        )
        .expect("gc dry-run with --all succeeds");
        assert!(gc_out.contains("\"swept_entries\": 1"));

        let manifest_path = dir.path().join("FLOW.toml");
        fs::write(&manifest_path, "").expect("write empty manifest");
        let lock_path = dir.path().join("kayo.lock");
        let lock = Lockfile {
            coverage_assumptions: ReachableAssumptions {
                assumed_totals: 1,
                underspecified: 0,
            },
            ..Lockfile::default()
        };
        lock.save_atomic(&lock_path).expect("save lockfile");

        let denied = run_check(
            &CheckArgs {
                manifest: manifest_path,
                cache_dir: Some(cas_dir),
                lockfile: Some(lock_path),
                snapshot: None,
                mutations: None,
                resolve_only: false,
                parse: false,
                profile: None,
                mutation_filter: None,
                mutation_ids: None,
                mutation_limit: None,
                workers: None,
                reserve_ram_gib: super::DEFAULT_RESERVE_RAM_GIB,
                max_polls: None,
                work_factor: None,
                hints: None,
                full: false,
                report_html: None,
                deny_assumed: true,
                legs: None,
                oracle: None,
                timeout: None,
            },
            true,
        );
        assert!(matches!(denied, Err(CliError::PolicyViolation(_))));
    }

    #[test]
    fn oracle_defaults_to_cached_tier() {
        let parsed = Cli::try_parse_from(["kayo", "oracle"]).expect("parse kayo oracle");
        match parsed.command {
            Command::Oracle(args) => {
                assert_eq!(args.tier, OracleTier::Cached);
                assert!(args.corpus.is_none());
                assert!(args.cache_dir.is_none());
                assert!(args.frozen_definition.is_none());
            }
            other => panic!("expected Command::Oracle, got {other:?}"),
        }
    }

    #[test]
    fn oracle_accepts_explicit_ref_k_live_tier_and_options() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "oracle",
            "--tier",
            "ref-k-live",
            "--corpus",
            "/tmp/native",
            "--cache-dir",
            "/tmp/cache",
            "--frozen-definition",
            "/tmp/definition.kore",
        ])
        .expect("parse kayo oracle with flags");
        assert!(parsed.json);
        match parsed.command {
            Command::Oracle(args) => {
                assert_eq!(args.tier, OracleTier::RefKLive);
                assert_eq!(args.corpus, Some(PathBuf::from("/tmp/native")));
                assert_eq!(args.cache_dir, Some(PathBuf::from("/tmp/cache")));
                assert_eq!(
                    args.frozen_definition,
                    Some(PathBuf::from("/tmp/definition.kore"))
                );
            }
            other => panic!("expected Command::Oracle, got {other:?}"),
        }
    }

    #[test]
    fn bench_list_parses_with_filter_and_semantics() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "bench",
            "--list",
            "--semantics",
            "kore",
            "--filter",
            "B-01",
        ])
        .expect("parse kayo bench --list");
        match parsed.command {
            Command::Bench(args) => {
                assert!(args.list);
                assert_eq!(args.semantics.as_deref(), Some("kore"));
                assert_eq!(args.filter.as_deref(), Some("B-01"));
                assert_eq!(args.engine, BenchEngineKind::Kayo);
            }
            other => panic!("expected Command::Bench, got {other:?}"),
        }
    }

    #[test]
    fn bench_command_engine_parses_for_ab_comparison() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "bench",
            "--engine",
            "command",
            "--binary",
            "/usr/local/bin/krust",
            "--semantics",
            "kore",
        ])
        .expect("parse kayo bench command engine");
        assert!(parsed.json);
        match parsed.command {
            Command::Bench(args) => {
                assert!(!args.list);
                assert_eq!(args.engine, BenchEngineKind::Command);
                assert_eq!(args.binary, Some(PathBuf::from("/usr/local/bin/krust")));
                assert_eq!(args.semantics.as_deref(), Some("kore"));
            }
            other => panic!("expected Command::Bench, got {other:?}"),
        }
    }

    #[test]
    fn migrate_corpus_subcommand_parses_source_dest_and_dry_run() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "kore",
            "migrate-corpus",
            "--source",
            "/tmp/k-rust/krs/semantics/kore/native",
            "--dest",
            "/tmp/kayo/semantics/kore",
            "--dry-run",
        ])
        .expect("parse kayo migrate-corpus");
        assert!(parsed.json);
        let Command::Kore(kore_args) = parsed.command else {
            panic!("expected Command::Kore");
        };
        match kore_args.action {
            KoreAction::MigrateCorpus(args) => {
                assert_eq!(
                    args.source,
                    PathBuf::from("/tmp/k-rust/krs/semantics/kore/native")
                );
                assert_eq!(args.dest, PathBuf::from("/tmp/kayo/semantics/kore"));
                assert!(args.dry_run);
            }
            other => panic!("expected KoreAction::MigrateCorpus, got {other:?}"),
        }
    }

    #[test]
    fn end_to_end_native_run_executes_compiled_kore_bundle() {
        let dir = tempdir().expect("create tempdir");
        let bundle_dir = dir.path().join("native-bundle");
        let definition = parse_definition(EXECUTABLE_KORE).expect("parse executable KORE");
        let bundle = CompiledBundle::build("MAIN", definition, Vec::new(), Vec::new(), Vec::new())
            .expect("build compiled bundle");
        let _ = bundle
            .save(&bundle_dir, None, BundleWriteOptions::default())
            .expect("save compiled bundle");

        let expected_two = parse_pattern(r#"done{}(\dv{SortInt{}}("2"))"#)
            .expect("parse done(2)")
            .to_kore_string();
        let expected_three = parse_pattern(r#"done{}(\dv{SortInt{}}("3"))"#)
            .expect("parse done(3)")
            .to_kore_string();

        // 1. Inline KORE pattern in single-path mode with coverage enabled (JSON output).
        let json_out = run_symbolic(
            &RunArgs {
                bundle: bundle_dir.clone(),
                module: None,
                pattern: Some(r#"st{}(\dv{SortInt{}}("0"))"#.to_owned()),
                search: SearchModeArg::SinglePath,
                max_steps: Some(10),
                max_polls: Some(10_000),
                timeout: None,
                coverage: true,
                wasm_hooks: Vec::new(),
            },
            true,
        )
        .expect("inline native run succeeds");
        let parsed_json: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse run JSON output");
        assert_eq!(parsed_json["stop_reason"], "Finished");
        assert_eq!(parsed_json["steps"], 2);
        assert_eq!(parsed_json["results"][0], expected_two);
        assert!(
            parsed_json["hit_rules"]
                .as_array()
                .is_some_and(|rules| rules.len() >= 3)
        );

        // 2. File-based KORE pattern in final-states search mode (text output).
        let pattern_file = dir.path().join("start.kore");
        fs::write(&pattern_file, r#"st{}(\dv{SortInt{}}("0"))"#).expect("write start.kore");
        let text_out = run_symbolic(
            &RunArgs {
                bundle: bundle_dir,
                module: None,
                pattern: Some(pattern_file.display().to_string()),
                search: SearchModeArg::FinalStates,
                max_steps: Some(10),
                max_polls: Some(10_000),
                timeout: None,
                coverage: false,
                wasm_hooks: Vec::new(),
            },
            false,
        )
        .expect("file-based final-states native run succeeds");
        assert!(text_out.contains("stop_reason: Finished"));
        assert!(text_out.contains(&expected_two));
        assert!(text_out.contains(&expected_three));
    }

    fn build_cli_test_oracle_wasm() -> Vec<u8> {
        let resp_99: &[u8] = &[1, 1, 1, 2, 0, 0, 0, b'9', b'9'];
        let mut wasm = vec![0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        wasm.extend_from_slice(&[
            1, 13, 2, 0x60, 1, 0x7F, 1, 0x7F, 0x60, 3, 0x7F, 0x7F, 0x7F, 1, 0x7E,
        ]);
        wasm.extend_from_slice(&[3, 3, 2, 0, 1]);
        wasm.extend_from_slice(&[5, 3, 1, 0, 1]);
        wasm.extend_from_slice(&[6, 7, 1, 0x7F, 1, 0x41, 0x80, 0x08, 0x0B]);
        let mut exp = vec![3];
        for (name, kind, idx) in [
            ("memory", 2_u8, 0_u8),
            ("kayo_alloc", 0_u8, 0_u8),
            ("kayo_hook_call", 0_u8, 1_u8),
        ] {
            exp.push(u8::try_from(name.len()).expect("len"));
            exp.extend_from_slice(name.as_bytes());
            exp.extend_from_slice(&[kind, idx]);
        }
        wasm.push(7);
        wasm.push(u8::try_from(exp.len()).expect("len"));
        wasm.extend_from_slice(&exp);
        let f0: &[u8] = &[
            1, 1, 0x7F, 0x23, 0x00, 0x22, 0x01, 0x20, 0x00, 0x6A, 0x24, 0x00, 0x20, 0x01, 0x0B,
        ];
        let f1: &[u8] = &[0, 0x42, 0x89, 0x80, 0x80, 0x80, 0x80, 0x08, 0x0B];
        let mut code = vec![2];
        code.push(u8::try_from(f0.len()).expect("len"));
        code.extend_from_slice(f0);
        code.push(u8::try_from(f1.len()).expect("len"));
        code.extend_from_slice(f1);
        wasm.push(10);
        wasm.push(u8::try_from(code.len()).expect("len"));
        wasm.extend_from_slice(&code);
        let mut data = vec![
            1,
            0,
            0x41,
            0xC0,
            0x00,
            0x0B,
            u8::try_from(resp_99.len()).expect("len"),
        ];
        data.extend_from_slice(resp_99);
        wasm.push(11);
        wasm.push(u8::try_from(data.len()).expect("len"));
        wasm.extend_from_slice(&data);
        wasm
    }

    #[test]
    fn wasm_hook_cli_spec_parsing_and_execution_behavior() {
        let parsed_default =
            parse_wasm_hook_spec("CRYPTO.hash=plugins/crypto.wasm").expect("default entry parses");
        assert_eq!(parsed_default.hook_name, "CRYPTO.hash");
        assert_eq!(parsed_default.wasm_path, PathBuf::from("plugins/crypto.wasm"));
        assert_eq!(parsed_default.entry, EntryIndex(0));

        let parsed_explicit =
            parse_wasm_hook_spec("CRYPTO.hash=plugins/crypto.wasm:3").expect("entry parses");
        assert_eq!(parsed_explicit.hook_name, "CRYPTO.hash");
        assert_eq!(parsed_explicit.wasm_path, PathBuf::from("plugins/crypto.wasm"));
        assert_eq!(parsed_explicit.entry, EntryIndex(3));

        assert!(parse_wasm_hook_spec("missing-equals").is_err());
        assert!(parse_wasm_hook_spec("=plugins/crypto.wasm").is_err());
        assert!(parse_wasm_hook_spec("CRYPTO.hash=").is_err());

        let cli = Cli::try_parse_from([
            "kayo",
            "run",
            "build/bundle",
            "--wasm-hook",
            "WASM.oracle=hook.wasm:0",
        ])
        .expect("parse --wasm-hook flag");
        match cli.command {
            Command::Run(args) => {
                assert_eq!(args.wasm_hooks, vec!["WASM.oracle=hook.wasm:0".to_owned()]);
            }
            other => panic!("expected Command::Run, got {other:?}"),
        }

        let dir = tempfile::tempdir().expect("tempdir");
        let kore = r#"
[]
module CLI-WASM-HOOK
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol wasmOracle{}(SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("WASM.oracle")]
endmodule []
"#;
        let def = parse_definition(kore).expect("KORE parses");
        let bundle = CompiledBundle::build("CLI-WASM-HOOK", def, Vec::new(), Vec::new(), Vec::new())
            .expect("bundle builds");
        let bundle_dir = dir.path().join("bundle");
        bundle
            .save(&bundle_dir, None, BundleWriteOptions::default())
            .expect("bundle saves");

        let wasm_path = dir.path().join("oracle.wasm");
        fs::write(&wasm_path, build_cli_test_oracle_wasm()).expect("write oracle.wasm");

        let run_args = RunArgs {
            bundle: bundle_dir,
            module: None,
            pattern: Some(r#"wasmOracle{}(\dv{SortInt{}}("1"))"#.to_owned()),
            search: SearchModeArg::SinglePath,
            max_steps: Some(0),
            max_polls: Some(1_000),
            timeout: None,
            coverage: false,
            wasm_hooks: vec![format!("WASM.oracle={}:0", wasm_path.display())],
        };

        let result = run_symbolic(&run_args, true);
        #[cfg(feature = "wasm-hooks")]
        {
            let json_out = result.expect("wasm-hook run succeeds when feature enabled");
            let parsed_json: serde_json::Value =
                serde_json::from_str(&json_out).expect("parse JSON");
            let expected_99 = parse_pattern(r#"\dv{SortInt{}}("99")"#)
                .expect("99 parses")
                .to_kore_string();
            assert_eq!(parsed_json["results"][0], expected_99);
        }
        #[cfg(not(feature = "wasm-hooks"))]
        {
            let err = result.expect_err("wasm-hook fails cleanly when feature disabled");
            assert!(
                err.to_string().contains("wasm-hooks"),
                "expected helpful wasm-hooks feature message, got: {err}"
            );
        }
    }

    #[test]
    fn check_with_snapshot_flag_evaluates_zero_subprocess_snapshot_lane() {
        use kayo_check::{AnswerLane, AnswerRecordKind, IndexedAnswer, PinBundle, SnapshotArchive, SnapshotEntry};

        let parsed = Cli::try_parse_from([
            "kayo",
            "check",
            "kayo.toml",
            "--snapshot",
            "snapshots/ref-k-7.1.337.zst",
        ])
        .expect("parse kayo check --snapshot");
        match parsed.command {
            Command::Check(args) => {
                assert_eq!(args.manifest, PathBuf::from("kayo.toml"));
                assert_eq!(
                    args.snapshot,
                    Some(PathBuf::from("snapshots/ref-k-7.1.337.zst"))
                );
            }
            other => panic!("expected Command::Check, got {other:?}"),
        }

        let dir = tempdir().expect("create tempdir");
        let case_dir = dir.path().join("controls/c1");
        fs::create_dir_all(&case_dir).expect("mkdir case");
        fs::write(case_dir.join("definition.kore"), SAMPLE_KORE).expect("write def");
        fs::write(case_dir.join("start.kore"), r#"f{}(\dv{SortInt{}}("1"))"#)
            .expect("write start.kore");

        let manifest_path = dir.path().join("kayo.toml");
        fs::write(
            &manifest_path,
            r#"
[corpus]
root = "."

[default_policy]
mode = "baseline_agreement"
reference = "adapter:reference-k"

[[projection]]
name = "answer"
kind = "cell"
target = "answer"

[[check]]
name = "ref-vs-krust"
projection = "answer"
evaluators = ["adapter:reference-k", "adapter:krust"]

[[discover]]
pattern = "controls/*"
"#,
        )
        .expect("write kayo.toml");

        let payload = br#"{"version":"kink-flow/implementation-answer/v1","request_sha256":"c1","identity_sha256":"id-1","answer":"{\"end\":\"final\",\"cells\":{\"answer\":\"done(1)\"}}"}"#.to_vec();
        let entries = vec![
            SnapshotEntry {
                lane: AnswerLane::ReferenceKHaskell,
                file_stem: "ref-c1".to_owned(),
                payload: payload.clone(),
                indexed: Some(IndexedAnswer {
                    lane: AnswerLane::ReferenceKHaskell,
                    file_stem: "ref-c1".to_owned(),
                    kind: AnswerRecordKind::ImplementationAnswer,
                    request_sha256: "c1".to_owned(),
                    identity_sha256: "id-1".to_owned(),
                    end_state: Some("final".to_owned()),
                    answer_cell: Some("done(1)".to_owned()),
                    call_count: 0,
                }),
            },
            SnapshotEntry {
                lane: AnswerLane::KrustDirect,
                file_stem: "krust-c1".to_owned(),
                payload,
                indexed: Some(IndexedAnswer {
                    lane: AnswerLane::KrustDirect,
                    file_stem: "krust-c1".to_owned(),
                    kind: AnswerRecordKind::ImplementationAnswer,
                    request_sha256: "c1".to_owned(),
                    identity_sha256: "id-2".to_owned(),
                    end_state: Some("final".to_owned()),
                    answer_cell: Some("done(1)".to_owned()),
                    call_count: 0,
                }),
            },
        ];
        let archive = SnapshotArchive::from_parts(PinBundle::default(), None, entries)
            .expect("build snapshot archive");
        let snapshot_path = dir.path().join("snapshots/ref-k-7.1.337.zst");
        archive.save_atomic(&snapshot_path).expect("save snapshot");

        let (clean, json_out) = run_check(
            &CheckArgs {
                manifest: manifest_path,
                cache_dir: None,
                lockfile: None,
                snapshot: Some(snapshot_path),
                mutations: None,
                resolve_only: false,
                parse: false,
                profile: None,
                mutation_filter: None,
                mutation_ids: None,
                mutation_limit: None,
                workers: None,
                reserve_ram_gib: super::DEFAULT_RESERVE_RAM_GIB,
                max_polls: None,
                work_factor: None,
                hints: None,
                full: false,
                report_html: None,
                deny_assumed: false,
                legs: None,
                oracle: None,
                timeout: None,
            },
            true,
        )
        .expect("check --snapshot succeeds");
        assert!(clean);
        let parsed_json: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse check JSON");
        assert_eq!(parsed_json["snapshot"]["archive_entries"], 2);
        assert_eq!(parsed_json["snapshot"]["checks_evaluated"], 1);
        assert_eq!(parsed_json["snapshot"]["passed"], 1);
        assert_eq!(parsed_json["snapshot"]["failed"], 0);
        assert_eq!(parsed_json["snapshot"]["cache_hits"], 2);
    }

    #[test]
    fn mutate_subcommand_parses_all_flags() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "mutate",
            "--catalog",
            "MUTATIONS.toml",
            "--manifest",
            "kayo.toml",
            "--hints",
            ".kayo/hints.json",
            "--snapshot",
            "snapshots/ref-k-7.1.337.zst",
            "--filter",
            "id-rule",
            "--limit",
            "5",
            "--dry-run",
            "--format",
            "json",
        ])
        .expect("parse kayo mutate --dry-run");
        match parsed.command {
            Command::Mutate(args) => {
                assert_eq!(args.catalog, PathBuf::from("MUTATIONS.toml"));
                assert_eq!(args.manifest, PathBuf::from("kayo.toml"));
                assert_eq!(args.hints, Some(PathBuf::from(".kayo/hints.json")));
                assert_eq!(
                    args.snapshot,
                    Some(PathBuf::from("snapshots/ref-k-7.1.337.zst"))
                );
                assert_eq!(args.filter.as_deref(), Some("id-rule"));
                assert_eq!(args.limit, Some(5));
                assert!(args.dry_run);
                assert_eq!(args.format, MutateFormat::Json);
            }
            other => panic!("expected Command::Mutate, got {other:?}"),
        }
    }

    #[test]
    fn mutate_dry_run_parses_catalog_verifies_patching_and_renders_json_stats() {
        let dir = tempdir().expect("create tempdir");
        fs::write(dir.path().join("mini.k"), SAMPLE_K).expect("write mini.k");
        let catalog_path = dir.path().join("MUTATIONS.toml");
        fs::write(
            &catalog_path,
            r#"
[[mutation]]
id = "id-rule-wrong-rhs"
misunderstanding = "return constant 0 instead of X"
[[mutation.edit]]
file = "mini.k"
rule = "id-int"
find = "=> X"
replace = "=> 0"

[[mutation]]
id = "extra-rule-insert"
misunderstanding = "insert extra comment rule"
expect = "survive"
[[mutation.insert]]
file = "mini.k"
module = "MINI"
text = "  // equivalent marker"
"#,
        )
        .expect("write MUTATIONS.toml");

        let (clean, json_out) = run_mutate(
            &MutateArgs {
                catalog: catalog_path.clone(),
                manifest: dir.path().join("kayo.toml"),
                hints: None,
                snapshot: None,
                filter: None,
                limit: None,
                dry_run: true,
                format: MutateFormat::Json,
                theory: None,
                cache_dir: None,
                search: SearchModeArg::SinglePath,
                timeout: None,
                deny_assumed: false,
            },
            false,
        )
        .expect("mutate --dry-run succeeds");
        assert!(clean);
        let parsed_json: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse mutate dry-run JSON");
        assert_eq!(parsed_json["dry_run"], true);
        assert_eq!(parsed_json["total_catalog_mutations"], 2);
        assert_eq!(parsed_json["selected_mutations"], 2);
        assert_eq!(parsed_json["patch_verified"], 2);
        assert_eq!(parsed_json["patch_failures"], serde_json::json!([]));
        assert_eq!(parsed_json["stats"]["total_mutations"], 2);
        assert_eq!(parsed_json["stats"]["total_edits"], 1);
        assert_eq!(parsed_json["stats"]["rule_anchored_edits"], 1);
        assert_eq!(parsed_json["stats"]["total_inserts"], 1);

        let (clean_filtered, text_out) = run_mutate(
            &MutateArgs {
                catalog: catalog_path,
                manifest: dir.path().join("kayo.toml"),
                hints: None,
                snapshot: None,
                filter: Some("id-rule".to_owned()),
                limit: Some(1),
                dry_run: true,
                format: MutateFormat::Text,
                theory: None,
                cache_dir: None,
                search: SearchModeArg::SinglePath,
                timeout: None,
                deny_assumed: false,
            },
            false,
        )
        .expect("filtered mutate --dry-run succeeds");
        assert!(clean_filtered);
        assert!(text_out.contains("selected 1/2 mutations"));
        assert!(text_out.contains("verified=1/1, failures=0"));
    }

    #[test]
    fn mutate_campaign_runs_with_hints_and_cas_end_to_end() {
        use kayo_check::HintsFile;

        let dir = tempdir().expect("create tempdir");
        fs::write(dir.path().join("mini.k"), SAMPLE_K).expect("write mini.k");
        let case_dir = dir.path().join("cases/c1");
        fs::create_dir_all(&case_dir).expect("mkdir case");
        fs::write(case_dir.join("definition.kore"), SAMPLE_KORE).expect("write def");
        fs::write(case_dir.join("start.kore"), r#"Lblid{}(\dv{SortInt{}}("7"))"#)
            .expect("write start.kore");

        let manifest_path = dir.path().join("kayo.toml");
        fs::write(
            &manifest_path,
            r#"
[spec]
entry = "mini.k"
main_module = "MINI"

[corpus]
root = "."

[[discover]]
pattern = "cases/*"
"#,
        )
        .expect("write kayo.toml");

        let catalog_path = dir.path().join("MUTATIONS.toml");
        fs::write(
            &catalog_path,
            r#"
[[mutation]]
id = "id-returns-zero"
misunderstanding = "return 0 instead of argument"
[[mutation.edit]]
file = "mini.k"
rule = "id-int"
find = "=> X"
replace = "=> 0"
"#,
        )
        .expect("write MUTATIONS.toml");

        let hints_path = dir.path().join(".kayo/hints.json");
        let store_dir = dir.path().join(".kayo/cas");

        let (clean, json_out) = run_mutate(
            &MutateArgs {
                catalog: catalog_path,
                manifest: manifest_path,
                hints: Some(hints_path.clone()),
                snapshot: None,
                filter: None,
                limit: None,
                dry_run: false,
                format: MutateFormat::Json,
                theory: None,
                cache_dir: Some(store_dir),
                search: SearchModeArg::SinglePath,
                timeout: None,
                deny_assumed: false,
            },
            false,
        )
        .expect("live mutate campaign succeeds");
        assert!(clean);
        let parsed_json: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse mutate campaign JSON");
        assert_eq!(parsed_json["campaign"]["total"], 1);
        assert_eq!(parsed_json["campaign"]["killed"], 1);
        assert_eq!(parsed_json["campaign"]["survived"], 0);

        let saved_hints = HintsFile::load(&hints_path).expect("hints saved atomically");
        assert_eq!(
            saved_hints.fastest_killers.get("id-returns-zero"),
            Some(&vec![kayo_check::CaseId("c1".to_owned())])
        );
    }

    #[test]
    fn oracle_accepts_snapshot_flag() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "oracle",
            "--snapshot",
            "snapshots/ref-k-7.1.337.zst",
            "--request",
            "req-001",
        ])
        .expect("parse kayo oracle --snapshot");
        assert!(parsed.json);
        match parsed.command {
            Command::Oracle(args) => {
                assert_eq!(
                    args.snapshot,
                    Some(PathBuf::from("snapshots/ref-k-7.1.337.zst"))
                );
                assert_eq!(args.request.as_deref(), Some("req-001"));
                assert_eq!(args.tier, OracleTier::Cached);
            }
            other => panic!("expected Command::Oracle, got {other:?}"),
        }
    }

    const SAMPLE_KAYO_CLEAN: &str = r"
        enum Bit { Zero, One }

        fn flip(b: Bit) -> Bit {
            match b {
                Bit::Zero => Bit::One,
                Bit::One => Bit::Zero,
            }
        }

        fn is_zero(b: Bit) -> Bool {
            match b {
                Bit::Zero => true,
                Bit::One => false,
            }
        }

        fn clamp_pos(x: Int) -> Int {
            if x < 0 {
                0 - x
            } else {
                x
            }
        }

        machine Counter {
            tapes { n: Int }
            rule step { n: x => x + 1 } where { requires x < 5; }
        }

        test check_clean {
            clamp_pos(0 - 7)
        }
    ";

    const SAMPLE_KAYO_OVERLAP: &str = r"
        machine Amb {
            tapes { x: Int }
            rule a { x: n => n + 1 }
            rule b { x: n => n + 2 }
        }
    ";

    fn kayo_compile_args(
        file: PathBuf,
        out: Option<PathBuf>,
        bundle: Option<PathBuf>,
        allow_incomplete: bool,
        emit_standard_kore: bool,
        verify: bool,
    ) -> CompileArgs {
        CompileArgs {
            file,
            main_module: None,
            syntax_module: None,
            include_dirs: Vec::new(),
            out,
            bundle,
            allow_incomplete,
            emit_standard_kore,
            verify,
        }
    }

    #[test]
    fn compile_kayo_source_emits_valid_kore_and_bundle() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "compile",
            "sample.KAYO",
            "-o",
            "out.kore",
            "--bundle",
            "build/bundle",
            "--emit-standard-kore",
            "--verify",
        ])
        .expect("parse kayo compile .kayo");
        match parsed.command {
            Command::Compile(args) => {
                assert_eq!(args.file, PathBuf::from("sample.KAYO"));
                assert!(args.main_module.is_none());
                assert_eq!(args.out, Some(PathBuf::from("out.kore")));
                assert_eq!(args.bundle, Some(PathBuf::from("build/bundle")));
                assert!(!args.allow_incomplete);
                assert!(args.emit_standard_kore);
                assert!(args.verify);
            }
            other => panic!("expected Command::Compile, got {other:?}"),
        }

        let dir = tempdir().expect("create tempdir");
        let kayo_file = dir.path().join("sample.KAYO");
        fs::write(&kayo_file, SAMPLE_KAYO_CLEAN).expect("write sample.KAYO");
        let kore_out = dir.path().join("emitted/sample.kore");
        let bundle_dir = dir.path().join("bundle");

        let json_out = run_compile(
            &kayo_compile_args(
                kayo_file,
                Some(kore_out.clone()),
                Some(bundle_dir.clone()),
                false,
                true,
                true,
            ),
            true,
        )
        .expect("compile .kayo succeeds");

        let report: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse compile JSON");
        assert_eq!(report["main_module"], "KAYO-SPEC");
        assert_eq!(report["verified"], true);
        assert!(report["theory_digest"].as_str().is_some_and(|d| d.len() == 64));

        let emitted_kore = fs::read_to_string(&kore_out).expect("read emitted .kore");
        let def = parse_definition(&emitted_kore).expect("parse emitted .kore");
        validate_definition(&def).expect("validate emitted .kore");
        assert_eq!(
            report["definition_digest"].as_str(),
            Some(digest_definition(&def).to_string().as_str())
        );

        assert!(bundle_dir.join(MANIFEST_FILE_NAME).is_file());
        assert!(bundle_dir.join(STANDARD_KORE_FILE_NAME).is_file());
        let loaded = CompiledBundle::load(&bundle_dir).expect("load compiled .kayo bundle");
        assert_eq!(loaded.manifest.main_module, "KAYO-SPEC");
        assert_eq!(loaded.manifest.definition_digest, digest_definition(&def));

        let overlap_file = dir.path().join("overlap.kayo");
        fs::write(&overlap_file, SAMPLE_KAYO_OVERLAP).expect("write overlap.kayo");
        let rejected = run_compile(
            &kayo_compile_args(overlap_file.clone(), None, None, false, false, false),
            false,
        );
        assert!(matches!(rejected, Err(CliError::Lang(_))));

        let allowed_json = run_compile(
            &kayo_compile_args(overlap_file, None, None, true, false, false),
            true,
        )
        .expect("compile .kayo with --allow-incomplete succeeds");
        let allowed_report: serde_json::Value =
            serde_json::from_str(&allowed_json).expect("parse allowed JSON");
        assert!(
            allowed_report["warnings"]
                .as_array()
                .is_some_and(|w| !w.is_empty())
        );
    }

    #[test]
    fn dsl_check_reports_clean_and_overlapping_kayo_specs() {
        let parsed = Cli::try_parse_from(["kayo", "--json", "dsl", "check", "sample.kayo"])
            .expect("parse kayo dsl check");
        assert!(parsed.json);
        match parsed.command {
            Command::Dsl(args) => match args.action {
                DslAction::Check { file } => assert_eq!(file, PathBuf::from("sample.kayo")),
                other => {
                    panic!("expected DslAction::Check, got {other:?}")
                }
            },
            other => panic!("expected Command::Dsl, got {other:?}"),
        }

        let dir = tempdir().expect("create tempdir");
        let clean_file = dir.path().join("clean.kayo");
        fs::write(&clean_file, SAMPLE_KAYO_CLEAN).expect("write clean.kayo");

        let (is_clean, clean_json) = run_dsl(
            &DslArgs {
                action: DslAction::Check {
                    file: clean_file.clone(),
                },
            },
            true,
        )
        .expect("dsl check clean succeeds");
        assert!(is_clean);
        let report: serde_json::Value =
            serde_json::from_str(&clean_json).expect("parse dsl check JSON");
        assert_eq!(report["clean"], true);
        assert_eq!(report["module"], "KAYO-SPEC");
        assert_eq!(report["type_count"], 1);
        assert_eq!(report["function_count"], 3);
        assert_eq!(report["machine_count"], 1);
        assert_eq!(report["rule_count"], 1);
        assert_eq!(report["unresolved_overlaps"], serde_json::json!([]));
        assert_eq!(
            report["kore_digest"].as_str().map(str::len),
            Some(64),
            "expected BLAKE3 hex digest"
        );

        let (text_clean, clean_text) = run_dsl(
            &DslArgs {
                action: DslAction::Check { file: clean_file },
            },
            false,
        )
        .expect("dsl check text succeeds");
        assert!(text_clean);
        assert!(clean_text.contains("module KAYO-SPEC): ok"));
        assert!(clean_text.contains("kore_digest:"));

        let overlap_file = dir.path().join("overlap.kayo");
        fs::write(&overlap_file, SAMPLE_KAYO_OVERLAP).expect("write overlap.kayo");
        let (ov_clean, ov_json) = run_dsl(
            &DslArgs {
                action: DslAction::Check {
                    file: overlap_file.clone(),
                },
            },
            true,
        )
        .expect("dsl check overlap reports diagnostics");
        assert!(!ov_clean);
        let ov_report: serde_json::Value =
            serde_json::from_str(&ov_json).expect("parse overlap JSON");
        assert_eq!(ov_report["clean"], false);
        assert_eq!(
            ov_report["unresolved_overlaps"].as_array().map(Vec::len),
            Some(1)
        );

        let (ov_text_clean, ov_text) = run_dsl(
            &DslArgs {
                action: DslAction::Check { file: overlap_file },
            },
            false,
        )
        .expect("dsl check overlap text succeeds");
        assert!(!ov_text_clean);
        assert!(ov_text.contains("overlap:"));
    }

    #[test]
    fn dsl_mutations_enumerates_core_ir_mutations_with_timing() {
        let parsed = Cli::try_parse_from(["kayo", "dsl", "mutations", "sample.kayo"])
            .expect("parse kayo dsl mutations");
        match parsed.command {
            Command::Dsl(args) => match args.action {
                DslAction::Mutations { file } => assert_eq!(file, PathBuf::from("sample.kayo")),
                other => {
                    panic!("expected DslAction::Mutations, got {other:?}")
                }
            },
            other => panic!("expected Command::Dsl, got {other:?}"),
        }

        let dir = tempdir().expect("create tempdir");
        let kayo_file = dir.path().join("sample.kayo");
        fs::write(&kayo_file, SAMPLE_KAYO_CLEAN).expect("write sample.kayo");

        let (ok, json_out) = run_dsl(
            &DslArgs {
                action: DslAction::Mutations {
                    file: kayo_file.clone(),
                },
            },
            true,
        )
        .expect("dsl mutations JSON succeeds");
        assert!(ok);
        let report: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse dsl mutations JSON");
        assert!(report["parse_micros"].is_u64());
        assert!(report["generation_micros"].is_u64());
        let mutations = report["mutations"].as_array().expect("mutations array");
        assert_eq!(
            report["mutation_count"].as_u64(),
            u64::try_from(mutations.len()).ok()
        );
        assert!(
            mutations
                .iter()
                .any(|m| m["id"].as_str().is_some_and(|s| s.contains("drop-requires")))
        );
        assert!(
            mutations
                .iter()
                .any(|m| m["id"].as_str().is_some_and(|s| s.contains("clamp_pos")))
        );

        let (text_ok, text_out) = run_dsl(
            &DslArgs {
                action: DslAction::Mutations { file: kayo_file },
            },
            false,
        )
        .expect("dsl mutations text succeeds");
        assert!(text_ok);
        assert!(text_out.contains("dsl mutations"));
        assert!(text_out.contains("generate:"));
    }

    #[test]
    fn dsl_emit_compiles_standalone_kayo_spec_across_all_three_backends() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "dsl",
            "emit",
            "spec.kayo",
            "--out-dir",
            "/tmp/out",
            "--mutants",
            "4",
        ])
        .expect("parse kayo dsl emit");
        assert!(parsed.json);
        match parsed.command {
            Command::Dsl(args) => match args.action {
                DslAction::Emit {
                    file,
                    out_dir,
                    mutants,
                } => {
                    assert_eq!(file, PathBuf::from("spec.kayo"));
                    assert_eq!(out_dir, Some(PathBuf::from("/tmp/out")));
                    assert_eq!(mutants, 4);
                }
                other => panic!("expected DslAction::Emit, got {other:?}"),
            },
            other => panic!("expected Command::Dsl, got {other:?}"),
        }

        let dir = tempdir().expect("create tempdir");
        let spec_file = dir.path().join("counter.kayo");
        let out_dir = dir.path().join("emitted");
        fs::write(
            &spec_file,
            r"
machine Counter {
    tapes { x: U8 }
    rule inc_lo { x: n => n + 1 } where { requires n < 10; }
    rule inc_hi { x: n => n + 2 } where { requires n >= 10; }
}
",
        )
        .expect("write counter.kayo");

        let (clean, json_out) = run_dsl(
            &DslArgs {
                action: DslAction::Emit {
                    file: spec_file.clone(),
                    out_dir: Some(out_dir.clone()),
                    mutants: 4,
                },
            },
            true,
        )
        .expect("dsl emit JSON succeeds");
        assert!(clean, "guard-disjoint rules must report clean");
        let report: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse dsl emit JSON");
        assert_eq!(report["machine_count"], 1);
        assert_eq!(report["rule_count"], 2);
        assert_eq!(report["unresolved_overlap_count"], 0);
        assert_eq!(report["proven_disjoint_count"], 1);
        assert!(report["mutant_count"].as_u64().unwrap_or(0) > 0);
        let native_file = report["native_files"][0]
            .as_str()
            .expect("native file listed");
        let symbolic_file = report["symbolic_files"][0]
            .as_str()
            .expect("symbolic file listed");
        let lean_file = report["lean_files"][0]
            .as_str()
            .expect("lean file listed");
        assert!(out_dir.join("native").join(native_file).exists());
        assert!(out_dir.join("symbolic").join(symbolic_file).exists());
        assert!(out_dir.join("lean").join(lean_file).exists());

        let (text_clean, text_out) = run_dsl(
            &DslArgs {
                action: DslAction::Emit {
                    file: spec_file,
                    out_dir: None,
                    mutants: 0,
                },
            },
            false,
        )
        .expect("dsl emit text succeeds");
        assert!(text_clean);
        assert!(text_out.contains("dsl emit "));
        assert!(text_out.contains("0 unresolved, 1 proven-disjoint"));
    }

    #[test]
    fn dsl_wit_and_run_work_on_kayo_toml_projects() {
        let dir = tempdir().expect("tempdir");
        fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"demo-hooks\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            dir.path().join("main.kayo"),
            r"
effect Hasher {
    fn hash_bytes(data: Bytes) -> U256;
}

test t_ok with { Hasher::hash_bytes(Bytes::empty()) => 7 } {
    Hasher::hash_bytes(Bytes::empty())
}
",
        )
        .expect("write main.kayo");

        let wit_out = dir.path().join("wit/hooks.wit");
        let (clean, msg) = run_dsl(
            &DslArgs {
                action: DslAction::Wit {
                    target: dir.path().to_path_buf(),
                    out: Some(wit_out.clone()),
                },
            },
            false,
        )
        .expect("dsl wit succeeds");
        assert!(clean);
        assert!(msg.contains("wrote "));
        let wit_src = fs::read_to_string(&wit_out).expect("read generated wit");
        assert!(wit_src.contains("package kayo:demo-hooks@0.1.0;"));
        assert!(wit_src.contains("hash-bytes: func(data: list<u8>) -> u256;"));

        let (run_clean, run_out) = run_dsl(
            &DslArgs {
                action: DslAction::Run {
                    target: dir.path().to_path_buf(),
                    legs: "core-eval,native,symbolic".to_owned(),
                },
            },
            false,
        )
        .expect("dsl run succeeds");
        assert!(run_clean);
        assert!(run_out.contains("[t_ok]"));
        assert!(run_out.contains("int(7)"));
    }

    #[test]
    fn check_subcommand_parses_gate_and_mutation_flags() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "check",
            "FLOW.toml",
            "--cache-dir",
            "/tmp/cas",
            "--mutations",
            "MUTATIONS.toml",
            "--resolve-only",
            "--mutation-filter",
            "ill-sorted",
            "--mutation-ids",
            "m1,m2",
            "--mutation-limit",
            "50",
            "--reserve-ram-gib",
            "24",
            "--max-polls",
            "1500000",
            "--work-factor",
            "7",
            "--hints",
            ".kayo/hints.json",
            "--full",
            "--report-html",
            "/tmp/report.html",
        ])
        .expect("parse kayo check gate flags");
        assert!(parsed.json);
        match parsed.command {
            Command::Check(args) => {
                assert_eq!(args.manifest, PathBuf::from("FLOW.toml"));
                assert_eq!(args.mutations, Some(PathBuf::from("MUTATIONS.toml")));
                assert!(args.resolve_only);
                assert_eq!(args.mutation_filter.as_deref(), Some("ill-sorted"));
                assert_eq!(args.mutation_ids.as_deref(), Some("m1,m2"));
                assert_eq!(args.mutation_limit, Some(50));
                assert_eq!(args.workers, None);
                assert_eq!(args.reserve_ram_gib, 24);
                assert_eq!(args.max_polls, Some(1_500_000));
                assert_eq!(args.work_factor, Some(7));
                assert_eq!(args.hints, Some(PathBuf::from(".kayo/hints.json")));
                assert!(args.full);
                assert_eq!(args.report_html, Some(PathBuf::from("/tmp/report.html")));
            }
            other => panic!("expected Command::Check, got {other:?}"),
        }

        let with_workers = Cli::try_parse_from(["kayo", "check", "FLOW.toml", "--workers", "4"])
            .expect("parse kayo check --workers 4");
        match with_workers.command {
            Command::Check(args) => assert_eq!(args.workers, Some(4)),
            other => panic!("expected Command::Check, got {other:?}"),
        }
        assert!(
            Cli::try_parse_from(["kayo", "check", "FLOW.toml", "--workers", "0"]).is_err(),
            "--workers 0 must be rejected"
        );
    }

    #[test]
    fn kore_tool_subcommands_sentence_label_and_vars() {
        let dir = tempdir().expect("create tempdir");
        let def_path = dir.path().join("def.kore");
        fs::write(
            &def_path,
            "[] module M sort S{} [] symbol a{}() : S{} [constructor{}()] endmodule []",
        )
        .expect("write def");

        let eq_json = run_kore(
            &KoreArgs {
                action: KoreAction::SentencesEqual {
                    file_a: r#"axiom{} \equals{S{}, S{}}(Var'Unds'Gen0:S{}, Var'Unds'Gen1:S{}) [label{}("x")]"#
                        .to_owned(),
                    file_b: r#"axiom{} \equals{S{}, S{}}(Var'Unds'Gen7:S{}, Var'Unds'Gen2:S{}) [label{}("y")]"#
                        .to_owned(),
                    drop_attrs: vec!["label".to_owned()],
                },
            },
            true,
        )
        .expect("sentences-equal");
        let eq_val: serde_json::Value = serde_json::from_str(&eq_json).expect("eq json");
        assert_eq!(eq_val["equal"], true);

        let replaced = run_kore(
            &KoreArgs {
                action: KoreAction::ReplaceAttributes {
                    file: def_path,
                    module: Some("M".to_owned()),
                    sentence_index: None,
                    sentence_name: None,
                    sentence_kind: None,
                    attrs: "[main{}()]".to_owned(),
                    out: None,
                },
            },
            false,
        )
        .expect("replace-attributes");
        assert!(replaced.contains("endmodule [main{}()]"));

        let decoded = run_kore(
            &KoreArgs {
                action: KoreAction::DecodeLabel {
                    symbol: "Lbl'-LT-'answer'-GT-'".to_owned(),
                },
            },
            false,
        )
        .expect("decode-label");
        assert_eq!(decoded.trim(), "<answer>");

        let fv_json = run_kore(
            &KoreArgs {
                action: KoreAction::FreeVars {
                    input: r"\exists{S{}}(X:S{}, f{}(X:S{}, Y:S{}))".to_owned(),
                },
            },
            true,
        )
        .expect("free-vars");
        let fv_val: serde_json::Value = serde_json::from_str(&fv_json).expect("fv json");
        assert_eq!(fv_val["element_vars"][0]["name"], "Y");
    }

    #[test]
    fn kore_tool_subcommands_diff_end_facts_and_boundary() {
        let dir = tempdir().expect("create tempdir");
        let def_path = dir.path().join("def.kore");
        let pat_a = dir.path().join("a.kore");
        let pat_b = dir.path().join("b.kore");
        fs::write(
            &def_path,
            "[] module M sort S{} [] symbol a{}() : S{} [constructor{}()] endmodule []",
        )
        .expect("write def");
        fs::write(&pat_a, "f{}(a{}())").expect("write a");
        fs::write(&pat_b, "f{}(b{}())").expect("write b");

        let diff_json = run_kore(
            &KoreArgs {
                action: KoreAction::KastDiff {
                    file_a: pat_a,
                    file_b: pat_b,
                    pattern: true,
                    kast_json: false,
                },
            },
            true,
        )
        .expect("kast-diff");
        let diff_val: serde_json::Value = serde_json::from_str(&diff_json).expect("diff json");
        assert_eq!(diff_val["equal"], false);
        assert!(diff_val["difference"].is_object());

        let end_json = run_kore(
            &KoreArgs {
                action: KoreAction::EndShape {
                    input: r#"Lblrefused{}(\dv{SortString{}}("example:ill-sorted"))"#.to_owned(),
                    kast_json: false,
                },
            },
            true,
        )
        .expect("end-shape");
        let end_val: serde_json::Value = serde_json::from_str(&end_json).expect("end json");
        assert_eq!(end_val["valid"], true);

        let sf_json = run_kore(
            &KoreArgs {
                action: KoreAction::StatedFacts {
                    file: def_path.clone(),
                    main_module: Some("M".to_owned()),
                },
            },
            true,
        )
        .expect("stated-facts");
        assert!(serde_json::from_str::<serde_json::Value>(&sf_json).is_ok());

        let boundary_json = run_kore(
            &KoreArgs {
                action: KoreAction::Boundary {
                    file: def_path,
                    main_module: Some("M".to_owned()),
                },
            },
            true,
        )
        .expect("boundary");
        let b_val: serde_json::Value = serde_json::from_str(&boundary_json).expect("boundary json");
        assert!(b_val["verdict"].is_string());
    }
}
