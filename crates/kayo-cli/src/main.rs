#![forbid(unsafe_code)]
//! Unified Kayo CLI (`check`, `run`, `prove`, `hillclimb`, `fuzz`, `build`, `fmt`, `diff`,
//! `inspect`, `serve`, `certify`, `kore`, `cache`, and hidden `internal`).

pub mod adequacy_cmd;
pub mod audit_cmd;
pub mod cache_adapter;
pub mod certify_cmd;
pub mod chain_html;
pub mod comparator_gate;
pub mod contract_diff;
pub mod dap_cmd;
pub mod diff_cmd;
pub mod explain_cmd;
pub mod fmt_cmd;
pub mod fuzz_cmd;
pub mod inspect_cmd;
pub mod inspect_diff;
pub mod jsonrpc_frame;
pub mod kore_corpus_cmd;
pub mod lean_cmd;
pub mod lsp_cmd;
pub mod lsp_watch;
pub mod mcp_cmd;
pub mod refine_cmd;
pub mod resolve_cmd;
pub mod revoke_cmd;
pub mod selftest_cmd;
pub mod signoff_cmd;
pub mod tlog_cmd;
pub mod tools_cmd;
pub mod trace_cmd;
pub mod trust_ledger;
pub mod v2_pkg;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::{Duration, Instant};

use clap::{Args, Parser, Subcommand, ValueEnum};
#[cfg(feature = "legacy-kore-k")]
use kayo_check::{
    CasStore, CheckError, CompiledFlowSpec, DEFAULT_PER_WORKER_MIB, DEFAULT_RESERVE_RAM_GIB,
    FlowConfig, FlowGateOptions, FlowGateReport, HintsFile, Lockfile, MutationCatalog,
    MutationGateOptions, MutationGateReport, MutationParseReport, MutationResolutionReport,
    MutationSpec, parse_check_flow_mutations, resolve_flow_mutations, resolve_profile_case,
    resolve_worker_count, run_flow_gate, run_flow_mutations,
};
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, compare_core_all_tests_with_hooks,
};
use kayo_dsl::lang::core_eval::EvalOutcome;
use kayo_dsl::lang::flow::{
    KayoFlowMutationInput, has_kayo_spec_entry, load_manifest_toml, load_mutations_toml,
    resolve_hillclimb_manifest, resolve_spec_root_dir, run_kayo_flow, run_kayo_flow_mutations,
};
use kayo_dsl::lang::hillclimb::{eval_outcome_to_canonical, generate_core_mutants};
use kayo_dsl::lang::project::{HookReplayError, WasmHooks, load_project};
use kayo_dsl::lang::prove::prove_core_laws_with_z3;
use kayo_dsl::lang::{
    LangError, build_spec_component_bytes, elaborate_project_or_path,
    elaborate_project_or_path_for_check, emit_editor_bundles_for_path, emit_spec_path_to_dir,
    emit_wit_for_path, render_lang_error,
};
use kayo_hooks::EntryIndex;
#[cfg(feature = "wasm-hooks")]
use kayo_hooks::{GuestHookDispatch, GuestPoolConfig, WasmGuestDispatcher};
#[cfg(feature = "legacy-kore-k")]
use kayo_k_frontend::FrontendError;
#[cfg(feature = "legacy-kore-k")]
use kayo_k_frontend::bundle::{BundleError, CompiledBundle};
use kayo_kore::{
    Attributes, KastBridgeError, KastTerm, KoreError, Pattern, SentenceKind, SentenceSelector,
    decode_kore_label, digest_definition, digest_pattern, digest_pattern_alpha_invariant,
    free_variables, kast_first_difference, kore_sentences_equal_str_modulo, parse_definition,
    parse_definition_to_kast, parse_pattern, parse_pattern_to_kast, replace_kore_attributes,
    validate_definition, validate_pattern,
};
#[cfg(feature = "wasm-hooks")]
use kayo_symbolic::ExternalHookRegistry;
#[cfg(feature = "legacy-kore-k")]
use kayo_symbolic::PollProfile;
use kayo_symbolic::{
    CoverageConfig, ExecutionBudget, NativeSymbolicEngine, RequestCacheKey, RunRequest,
    RuntimeConfig, SearchMode, StopReason, SymbolicEngine, SymbolicError,
};
#[cfg(feature = "legacy-kore-k")]
use kayo_telemetry::NullTelemetrySink;
use kayo_telemetry::{CollectingTelemetrySink, StageTimer};
#[cfg(feature = "legacy-kore-k")]
use kayo_verify_kore::{
    end_shape_violation, end_shape_violation_kore, kompile_boundary, load_kore_flow_with_cache,
    stated_fact_axioms,
};
use serde::Serialize;
use thiserror::Error;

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
    #[cfg(feature = "legacy-kore-k")]
    #[error("frontend error: {0}")]
    Frontend(#[source] Box<FrontendError>),
    /// Compiled bundle error.
    #[cfg(feature = "legacy-kore-k")]
    #[error("bundle error: {0}")]
    Bundle(#[source] Box<BundleError>),
    /// KORE parsing, printing, or validation error.
    #[error("KORE error: {0}")]
    Kore(#[source] Box<KoreError>),
    /// Structural KORE-to-KAST bridge error.
    #[error("KAST bridge error: {0}")]
    KastBridge(#[source] Box<KastBridgeError>),
    /// Corpus checking, CAS, or lockfile error.
    #[cfg(feature = "legacy-kore-k")]
    #[error("check error: {0}")]
    Check(#[source] Box<CheckError>),
    /// On-disk content-addressed store error.
    #[error("{0}")]
    Cas(#[source] Box<kayo_cas_core::store::StoreError>),
    /// KORE-in-K corpus maintenance command error.
    #[cfg(feature = "legacy-kore-k")]
    #[error("{0}")]
    Corpus(#[source] Box<kayo_kore_corpus::CorpusCommandError>),
    /// Standalone Kayo specification language compilation error.
    #[error("Kayo language error: {0}")]
    Lang(#[source] Box<LangError>),
    /// Native symbolic execution error.
    #[error("symbolic error: {0}")]
    Symbolic(#[source] Box<SymbolicError>),
    /// Invalid CLI flag value or unsupported optional feature request.
    #[error("invalid argument: {0}")]
    InvalidArgument(String),
    /// Policy gate rejected the command (for example `--deny-assumed`).
    #[error("policy violation: {0}")]
    PolicyViolation(String),
}

impl CliError {
    const fn wire_kind(&self) -> &'static str {
        match self {
            Self::Io(_) => "io",
            Self::Json(_) => "json",
            #[cfg(feature = "legacy-kore-k")]
            Self::Frontend(_) => "frontend",
            #[cfg(feature = "legacy-kore-k")]
            Self::Bundle(_) => "bundle",
            Self::Kore(_) => "kore",
            Self::KastBridge(_) => "kast-bridge",
            #[cfg(feature = "legacy-kore-k")]
            Self::Check(_) => "check",
            Self::Cas(_) => "cas",
            #[cfg(feature = "legacy-kore-k")]
            Self::Corpus(_) => "corpus",
            Self::Lang(_) => "lang",
            Self::Symbolic(_) => "symbolic",
            Self::InvalidArgument(_) => "invalid-argument",
            Self::PolicyViolation(_) => "policy-violation",
        }
    }
}

#[derive(Debug, Serialize)]
struct CliErrorEnvelope {
    schema: &'static str,
    kind: &'static str,
    message: String,
}

#[derive(Debug, Serialize)]
struct CliLangErrorEnvelope {
    schema: &'static str,
    #[serde(flatten)]
    diagnostic: kayo_dsl::lang::StructuredDiagnostic,
}

fn render_cli_error_json(err: &CliError) -> Result<String, serde_json::Error> {
    match err {
        CliError::Lang(lang_err) => serde_json::to_string_pretty(&CliLangErrorEnvelope {
            schema: "kayo-error/1",
            diagnostic: lang_err.to_diagnostic(),
        }),
        other => serde_json::to_string_pretty(&CliErrorEnvelope {
            schema: "kayo-error/1",
            kind: other.wire_kind(),
            message: other.to_string(),
        }),
    }
}

#[cfg(feature = "legacy-kore-k")]
impl From<FrontendError> for CliError {
    fn from(err: FrontendError) -> Self {
        Self::Frontend(Box::new(err))
    }
}

#[cfg(feature = "legacy-kore-k")]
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

#[cfg(feature = "legacy-kore-k")]
impl From<CheckError> for CliError {
    fn from(err: CheckError) -> Self {
        Self::Check(Box::new(err))
    }
}

impl From<kayo_cas_core::store::StoreError> for CliError {
    fn from(err: kayo_cas_core::store::StoreError) -> Self {
        Self::Cas(Box::new(err))
    }
}

impl From<LangError> for CliError {
    fn from(err: LangError) -> Self {
        Self::Lang(Box::new(err))
    }
}

impl From<SymbolicError> for CliError {
    fn from(err: SymbolicError) -> Self {
        Self::Symbolic(Box::new(err))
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

/// Subcommands for `kayo prove`.
#[derive(Debug, Subcommand)]
pub enum ProveCommand {
    /// Discharge `law` declarations via Z3 SMT, or check a single proposed law against mutants (`--check-law`).
    Laws {
        /// Path to a `.kayo` file, `kayo.toml`, project directory, or `hillclimb.toml` manifest.
        target: PathBuf,
        /// Check that the single `law` in this file holds on the specification and fails on a mutant.
        #[arg(long, value_name = "LAW_KAYO")]
        check_law: Option<PathBuf>,
    },
    /// Tree-shake, pin imports, check stutter refinement and adequacy, and verify Lean refinement obligations.
    Refine(Box<refine_cmd::RefineArgs>),
    /// Run standalone refinement and law adequacy checks on a `.kayo` package.
    Adequacy(adequacy_cmd::AdequacyArgs),
    /// Diff imported dependency symbols and classify each as `DropIn`, `Recheck`, or `Breaking` (optionally updating `kayo.lock`).
    Resolve(resolve_cmd::ResolveArgs),
    /// Emit, build, audit, generate meta-theorems, emit obligations, and compare Lean proof packages.
    #[command(subcommand)]
    Lean(lean_cmd::LeanCommand),
}

/// Subcommands for `kayo build`.
#[derive(Debug, Subcommand)]
pub enum BuildCommand {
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
    /// Compile a `.kayo` spec or `kayo.toml` project to a composable WebAssembly Component.
    Component {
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
    /// Wrap a `wit-bindgen` core `.wasm` module (`wasm32-unknown-unknown`) into a pure WebAssembly Component.
    Componentize {
        /// Input core `.wasm` file built with `wit-bindgen`.
        input: PathBuf,
        /// Output WebAssembly Component `.wasm` file path.
        #[arg(long, short = 'o')]
        out: PathBuf,
    },
    /// Compile a `.kayo` spec or `kayo.toml` machine into a `kayo:step-driver@0.1.0` WebAssembly Component.
    #[command(name = "step-driver")]
    StepDriver {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory.
        spec: PathBuf,
        /// Target machine name (required when the specification declares multiple machines).
        #[arg(long)]
        machine: Option<String>,
        /// Optional output `.wasm` component file path.
        #[arg(long, short = 'o')]
        out: Option<PathBuf>,
    },
    /// Package VS Code and Neovim Tree-sitter editor bundles for every `grammar` in a spec.
    Editors {
        /// Path to a `.kayo` file, `kayo.toml`, or project directory containing `grammar` blocks.
        target: PathBuf,
        /// Output directory where `vscode/<lang>/` and `nvim/<lang>/` bundles are written.
        #[arg(long, short = 'o')]
        out: PathBuf,
        /// Optional file extension (e.g. `.kayo` or `.minik`; defaults to `.<grammar-slug>`).
        #[arg(long)]
        ext: Option<String>,
    },
}

/// Command-line arguments for `kayo serve review-ui`.
#[derive(Debug, Args)]
#[expect(clippy::struct_excessive_bools, reason = "direct CLI flag mapping for `kayo serve review-ui`")]
pub struct ReviewUiArgs {
    /// Path to a `hillclimb.toml` manifest, project directory, or `.kayo` file (default `.`).
    #[arg(default_value = ".")]
    pub target: PathBuf,
    /// Localhost TCP port to listen on (default `7420`).
    #[arg(long, default_value_t = 7420)]
    pub port: u16,
    /// Comma-separated backend subjects overriding the manifest (`core-eval,native,symbolic,kore-lean,lean,tooling`).
    #[arg(long, alias = "subjects")]
    pub legs: Option<String>,
    /// Fast inner-loop mode (`core-eval` only + static coverage + mutations + Z3).
    #[arg(long)]
    pub fast: bool,
    /// Bypass the shared artifact cache.
    #[arg(long)]
    pub no_cache: bool,
    /// Skip surface AST + Core-IR mutation testing.
    #[arg(long)]
    pub no_mutations: bool,
    /// Skip live Z3 `law` proving.
    #[arg(long)]
    pub no_prove: bool,
    /// Skip deterministic generated & grammar differential fuzzing.
    #[arg(long)]
    pub no_fuzz: bool,
    /// Maximum surface AST mutants generated per valid spec.
    #[arg(long, default_value_t = 8)]
    pub per_spec_mutants: usize,
    /// Replay Lean proofs through every bundled external kernel checker.
    #[arg(long)]
    pub paranoid: bool,
    /// Transparency log file (or directory) to check for revoked certificates or verdicts.
    #[arg(long, value_name = "PATH")]
    pub log: Option<PathBuf>,
}

/// Subcommands for `kayo serve`.
#[derive(Debug, Subcommand)]
pub enum ServeCommand {
    /// Launch the Kayo LSP 3.17 language server over stdio (supports `--spec <spec.kayo>` for any user grammar DSL).
    Lsp(lsp_cmd::LspArgs),
    /// Launch the stateless MCP JSON-RPC 2.0 server over stdio backed by `kayo inspect` and trace tools.
    Mcp(mcp_cmd::McpArgs),
    /// Launch the Debug Adapter Protocol (DAP) time-travel trace stepper (`--stdio` or scripted `--steps`).
    Dap(dap_cmd::DapArgs),
    /// Start the localhost HTTP review server writing sign-offs directly to `REVIEW.toml`.
    #[command(name = "review-ui")]
    ReviewUi(Box<ReviewUiArgs>),
    /// Serve one execution subject as a `kayo-adapter/1` JSONL stdio adapter (`echo`, `step`, `run`).
    Adapter {
        /// Subject name (`core-eval`, `symbolic`, `native`, `lean`, `tooling`).
        #[arg(long, alias = "subject")]
        leg: String,
        /// Specification whose machine `step` runs: a manifest, package or `.kayo` file.
        #[arg(long)]
        spec: Option<PathBuf>,
        /// Machine that `step` runs, if the specification has several.
        #[arg(long, requires = "spec")]
        machine: Option<String>,
    },
}

/// Subcommands for `kayo certify`.
#[derive(Debug, Subcommand)]
pub enum CertifyCommand {
    /// Manage content-hashed corpus sign-offs and waivers in `REVIEW.toml` (`status`, `approve`, `waive`, `revoke`).
    Review(Box<ReviewArgs>),
    /// Write `trust-ledger.toml`, `contract-diff.kayo`, `chain.html`, and an optional transparency-log sign-off.
    #[command(name = "sign-off")]
    SignOff(Box<signoff_cmd::SignOffArgs>),
    /// Permanently revoke a certificate or verdict in the transparency log.
    Revoke(revoke_cmd::RevokeArgs),
    /// Generate, build, and audit a Stage-3 Lean machine trace certification project.
    Trace(certify_cmd::CertifyArgs),
}

/// Hidden internal compiler inspection and self-test commands (`kayo internal`).
#[derive(Debug, Subcommand)]
pub enum InternalCommand {
    /// Print canonical typed pure Core IR for a `.kayo` file.
    #[command(name = "core-dump")]
    CoreDump {
        /// Input `.kayo` file.
        file: PathBuf,
    },
    /// Built-in compiler self-tests (`prims`: 8-subject guarded-primitive parity; `frontend`: generated programs).
    #[command(subcommand)]
    Selftest(selftest_cmd::SelftestCommand),
    /// Enumerate Core-IR and grammar mutations from a `.kayo` specification file.
    Mutations {
        /// Path to the `.kayo` specification file.
        file: PathBuf,
    },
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
    Transform(kore_corpus_cmd::TransformArgs),
    /// Extract a structural feature census from a `.kore` definition file or corpus directory.
    Census(kore_corpus_cmd::CensusArgs),
    /// Derive KORE-in-K corpus boundary verdicts, owed/ruled indices, and snapshot diffs.
    CorpusBoundary(Box<kore_corpus_cmd::CorpusBoundaryArgs>),
    /// Check KORE-in-K expected-end coherence across control and malformed documents.
    Coherence(Box<kore_corpus_cmd::CoherenceArgs>),
    /// Validate KORE-in-K ruling catalogues, citations, mutation premises, stamps, and digests.
    Rulings(Box<kore_corpus_cmd::RulingsArgs>),
    /// Regenerate or check KORE-in-K control `kore-k*.toml` documents.
    Expect(kore_corpus_cmd::ExpectArgs),
}

/// Command-line arguments for `kayo hillclimb`.
#[derive(Debug, Args)]
#[expect(clippy::struct_excessive_bools, reason = "direct CLI flag mapping for `kayo hillclimb`")]
pub struct HillclimbArgs {
    /// Path to a `hillclimb.toml` manifest, project directory, or `.kayo` file (default `.`).
    #[arg(default_value = ".")]
    pub target: PathBuf,
    /// Comma-separated backend subjects overriding the manifest (`core-eval,native,symbolic,kore-lean,lean,tooling`).
    #[arg(long, alias = "subjects")]
    pub legs: Option<String>,
    /// Comma-separated object backends, `all`, or `none`.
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
    /// Report the corpus cases that no obligation needs; never modifies or deletes a file.
    #[arg(long, conflicts_with = "next")]
    pub prune: bool,
    /// Restrict the prune report to a domain (default `[coverage].domain`); implies `--prune`.
    #[arg(long, value_name = "DOMAIN", conflicts_with = "next")]
    pub prune_domain: Option<String>,
    /// Fail on soundness violations or unmet admission requirements.
    #[arg(long)]
    pub gate: bool,
    /// Skip surface AST + Core-IR mutation testing.
    #[arg(long)]
    pub no_mutations: bool,
    /// Skip live Z3 `law` proving.
    #[arg(long)]
    pub no_prove: bool,
    /// Skip deterministic generated & grammar differential fuzzing.
    #[arg(long)]
    pub no_fuzz: bool,
    /// Maximum surface AST mutants generated per valid spec.
    #[arg(long, default_value_t = 8)]
    pub per_spec_mutants: usize,
    /// Replay Lean proofs through every bundled external kernel checker (`lake check --paranoid`).
    #[arg(long)]
    pub paranoid: bool,
    /// Write a self-contained Lighthouse HTML report to this path.
    #[arg(long)]
    pub html: Option<PathBuf>,
    /// Transparency log file (or directory) to check for revoked certificates/verdicts;
    /// also auto-discovers `<target-dir>/transparency-log.ndjson` when present.
    #[arg(long, value_name = "PATH")]
    pub log: Option<PathBuf>,
}

/// Command-line arguments for `kayo certify review`.
#[derive(Debug, Args)]
pub struct ReviewArgs {
    /// Path to a `hillclimb.toml` manifest, project directory, or `.kayo` specification.
    pub target: PathBuf,
    /// Review ledger operation (`status`, `approve`, `waive`, `revoke`).
    #[command(subcommand)]
    pub action: audit_cmd::ReviewAction,
}

/// Command-line arguments for `kayo kore`.
#[derive(Debug, Args)]
pub struct KoreArgs {
    /// KORE operation to perform.
    #[command(subcommand)]
    pub action: KoreAction,
}

/// Command-line arguments for `kayo run`.
///
/// Dispatches cleanly by target kind: `.kayo`/`kayo.toml` specs (with `--legs` or hook tapes),
/// compiled WebAssembly Components (`.wasm` / `--component` with `--hook` and `--fuel`), or
/// `.kore` definitions / compiled KORE bundles.
#[derive(Debug, Default, Args)]
pub struct RunArgs {
    /// Path to a `.kayo` spec, `kayo.toml` project, `.wasm` component, `.kore` definition, or
    /// compiled KORE bundle directory.
    pub bundle: PathBuf,
    /// Comma-separated `.kayo` subjects to execute (`core-eval`, `symbolic`, `native`, `lean`).
    #[arg(
        long,
        alias = "subjects",
        conflicts_with_all = [
            "module", "pattern", "search", "max_steps", "max_polls", "timeout", "coverage",
            "wasm_hooks", "record_tape", "replay_tape", "rerun_hook", "component", "hooks", "fuel"
        ]
    )]
    pub legs: Option<String>,
    /// Treat the target as a compiled WebAssembly Component (inferred automatically for `.wasm`).
    #[arg(
        long,
        conflicts_with_all = [
            "module", "pattern", "search", "max_steps", "max_polls", "timeout", "coverage",
            "wasm_hooks", "record_tape", "replay_tape", "rerun_hook", "legs"
        ]
    )]
    pub component: bool,
    /// Pure hook provider `.component.wasm` file(s) linked when executing a WebAssembly Component.
    #[arg(
        long = "hook",
        conflicts_with_all = [
            "module", "pattern", "search", "max_steps", "max_polls", "timeout", "coverage",
            "wasm_hooks", "record_tape", "replay_tape", "rerun_hook", "legs"
        ]
    )]
    pub hooks: Vec<PathBuf>,
    /// Deterministic Wasmtime fuel ceiling when executing a WebAssembly Component (default `1_000_000_000`).
    #[arg(
        long,
        conflicts_with_all = [
            "module", "pattern", "search", "max_steps", "max_polls", "timeout", "coverage",
            "wasm_hooks", "record_tape", "replay_tape", "rerun_hook", "legs"
        ]
    )]
    pub fuel: Option<u64>,
    /// Optional main module name when running directly from a textual `.kore` definition file.
    #[arg(long)]
    pub module: Option<String>,
    /// Optional KORE initial pattern file path or inline KORE pattern text to execute natively.
    #[arg(long)]
    pub pattern: Option<String>,
    /// Branch exploration mode (`single-path`, `final-states`, `all-states`; default
    /// `single-path`).
    #[arg(long, value_enum)]
    pub search: Option<SearchModeArg>,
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
    /// Record every hook call of the project's tests to tapes in this directory.
    #[arg(long, value_name = "DIR", conflicts_with_all = ["replay_tape", "rerun_hook"])]
    pub record_tape: Option<PathBuf>,
    /// Answer the hook calls of the project's tests from the tapes in this directory.
    #[arg(long, value_name = "DIR", conflicts_with = "rerun_hook")]
    pub replay_tape: Option<PathBuf>,
    /// Run the one hook call of a repro file that `--record-tape` wrote.
    #[arg(long, num_args = 2, value_names = ["HOOK", "FILE"])]
    pub rerun_hook: Vec<String>,
    /// Write a time-travel machine execution trace to `PATH` (`.ktrc` by default, or `.itf.json` when ending in `.itf.json`).
    #[arg(
        long,
        value_name = "PATH",
        conflicts_with_all = [
            "module", "pattern", "search", "max_steps", "max_polls", "timeout", "coverage",
            "wasm_hooks", "component", "hooks", "fuel"
        ]
    )]
    pub trace_out: Option<PathBuf>,
}

impl RunArgs {
    const fn uses_tapes(&self) -> bool {
        self.record_tape.is_some() || self.replay_tape.is_some() || !self.rerun_hook.is_empty()
    }

    fn is_component_target(&self) -> bool {
        self.component
            || !self.hooks.is_empty()
            || self.fuel.is_some()
            || self
                .bundle
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("wasm"))
    }

    fn kore_only_flags(&self) -> Vec<&'static str> {
        [
            ("--module", self.module.is_some()),
            ("--pattern", self.pattern.is_some()),
            ("--search", self.search.is_some()),
            ("--max-steps", self.max_steps.is_some()),
            ("--max-polls", self.max_polls.is_some()),
            ("--timeout", self.timeout.is_some()),
            ("--coverage", self.coverage),
            ("--wasm-hook", !self.wasm_hooks.is_empty()),
        ]
        .into_iter()
        .filter_map(|(flag, given)| given.then_some(flag))
        .collect()
    }
}

/// Command-line arguments for `kayo check`.
#[derive(Clone, Debug, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "CLI argument struct exposes independent boolean flags"
)]
pub struct CheckArgs {
    /// Path to a `.kayo` file, `kayo.toml` project, `hillclimb.toml` manifest, or project directory.
    pub manifest: PathBuf,
    /// Run frontend elaboration and overlap checks only on a `.kayo` file or `kayo.toml` project
    /// (skips KORE lowering and sibling backend checks).
    #[arg(long, alias = "frontend-only")]
    pub fast: bool,
    /// Optional unified CAS directory path (defaults to the per-user cache directory).
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Disable the content-addressed run cache for this invocation.
    #[arg(long, conflicts_with = "cache_dir")]
    pub no_cache: bool,
    /// Optional canonical `flow-verdicts.lock` path to load and verify.
    #[arg(long)]
    pub lockfile: Option<PathBuf>,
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
    #[arg(long)]
    pub reserve_ram_gib: Option<u64>,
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
    /// Optional path to write a self-contained HTML report.
    #[arg(long)]
    pub report_html: Option<PathBuf>,
    /// Fail if any reachable assumed-total or underspecified rules are present.
    #[arg(long)]
    pub deny_assumed: bool,
    /// Optional comma-separated `.kayo` subjects override for manifest checks.
    #[arg(long, alias = "subjects")]
    pub legs: Option<String>,
    /// Optional external JSONL oracle command override for manifest checks.
    #[arg(long)]
    pub oracle: Option<String>,
}

impl CheckArgs {
    #[cfg(feature = "legacy-kore-k")]
    fn effective_reserve_ram_gib(&self) -> u64 {
        self.reserve_ram_gib.unwrap_or(DEFAULT_RESERVE_RAM_GIB)
    }

    fn k_only_flags(&self) -> Vec<&'static str> {
        [
            ("--cache-dir", self.cache_dir.is_some()),
            ("--no-cache", self.no_cache),
            ("--resolve-only", self.resolve_only),
            ("--parse", self.parse),
            ("--profile", self.profile.is_some()),
            ("--workers", self.workers.is_some()),
            ("--reserve-ram-gib", self.reserve_ram_gib.is_some()),
            ("--max-polls", self.max_polls.is_some()),
            ("--work-factor", self.work_factor.is_some()),
            ("--hints", self.hints.is_some()),
            ("--report-html", self.report_html.is_some()),
        ]
        .into_iter()
        .filter_map(|(flag, given)| given.then_some(flag))
        .collect()
    }

    fn manifest_only_flags(&self) -> Vec<&'static str> {
        let mut flags = self.k_only_flags();
        for (flag, given) in [
            ("--lockfile", self.lockfile.is_some()),
            ("--mutations", self.mutations.is_some()),
            ("--mutation-filter", self.mutation_filter.is_some()),
            ("--mutation-ids", self.mutation_ids.is_some()),
            ("--mutation-limit", self.mutation_limit.is_some()),
            ("--full", self.full),
            ("--deny-assumed", self.deny_assumed),
            ("--legs", self.legs.is_some()),
            ("--oracle", self.oracle.is_some()),
        ] {
            if given {
                flags.push(flag);
            }
        }
        flags
    }
}

/// Top-level Kayo subcommands.
#[derive(Debug, Subcommand)]
pub enum Command {
    /// Typecheck, overlap-check, and verify a `.kayo` file, project, or manifest.
    Check(Box<CheckArgs>),
    /// Execute a `.kayo` spec, project (with hook tapes), Wasm component, or `.kore` bundle.
    Run(Box<RunArgs>),
    /// Verify specifications via Z3 laws, refinement, adequacy, import pins, and Lean proofs.
    #[command(subcommand)]
    Prove(ProveCommand),
    /// Run specification conformance, coverage, mutation, and parity hillclimb checks.
    Hillclimb(Box<HillclimbArgs>),
    /// Fuzz specifications, replay findings, profile complexity cliffs, and test crash recovery.
    Fuzz(Box<fuzz_cmd::FuzzArgs>),
    /// Emit Native/Symbolic/Lean artifacts, WIT, WebAssembly Components, step drivers, and editor bundles.
    #[command(subcommand)]
    Build(BuildCommand),
    /// Format `.kayo` and grammar-defined DSL source files.
    Fmt(fmt_cmd::FmtArgs),
    /// Compare semantic digests, imported symbols, reviewed contracts, or spec corpora.
    #[command(subcommand)]
    Diff(diff_cmd::DiffCommand),
    /// Inspect diagnostics, symbols, hover, queries, refusal codes, traces, and `[tools]` handlers.
    Inspect(Box<inspect_cmd::InspectArgs>),
    /// Run protocol servers (`lsp`, `mcp`, `dap`, `review-ui`, `adapter`).
    #[command(subcommand)]
    Serve(ServeCommand),
    /// Manage corpus reviews, mechanized sign-offs, revocations, and Lean trace certificates.
    #[command(subcommand)]
    Certify(CertifyCommand),
    /// Low-level KORE wire tools and corpus utilities.
    Kore(Box<KoreArgs>),
    /// Maintain the content-addressed cache (`gc`, `verify`, `stats`, `pin`, `unpin`, `pins`).
    Cache(cache_adapter::CacheArgs),
    /// Internal compiler inspection and self-test commands.
    #[command(subcommand, hide = true)]
    Internal(InternalCommand),
}

#[derive(Debug, Serialize)]
struct DslCheckReport {
    schema: &'static str,
    file: PathBuf,
    module: String,
    world1_digest: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    kore_digest: Option<String>,
    type_count: usize,
    function_count: usize,
    machine_count: usize,
    rule_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    sentence_count: Option<usize>,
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
    schema: &'static str,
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
    schema: &'static str,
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
    schema: &'static str,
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

/// Reason the `kayo check` content-addressed cache is off for an invocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CacheBypass {
    /// `--no-cache` was passed.
    NoCacheFlag,
    /// Neither `--cache-dir` nor an absolute per-user cache directory is available.
    NoUserCacheDir,
    /// The running executable has no persistable fingerprint.
    EphemeralToolchain,
}

#[cfg(feature = "legacy-kore-k")]
impl CacheBypass {
    const fn as_str(self) -> &'static str {
        match self {
            Self::NoCacheFlag => "no-cache-flag",
            Self::NoUserCacheDir => "no-user-cache-dir",
            Self::EphemeralToolchain => "ephemeral-toolchain",
        }
    }
}

/// Resolved cache decision for one `kayo check` invocation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CheckCacheStatus {
    /// Enabled cache directory, when the cache is on.
    pub dir: Option<PathBuf>,
    /// Reason the cache is off, when it is off.
    pub bypass: Option<CacheBypass>,
}

impl CheckCacheStatus {
    /// The explicit cache mode handed to every cache consumer; any bypass is
    /// [`kayo_cas_core::fs::CacheMode::Disabled`].
    #[cfg(any(test, feature = "legacy-kore-k"))]
    fn mode(&self) -> kayo_cas_core::fs::CacheMode {
        match (&self.dir, &self.bypass) {
            (Some(dir), None) => kayo_cas_core::fs::CacheMode::Dir(dir.clone()),
            _ => kayo_cas_core::fs::CacheMode::Disabled,
        }
    }
}

#[cfg(any(test, feature = "legacy-kore-k"))]
fn resolve_check_cache(
    args: &CheckArgs,
    user_dir: Option<PathBuf>,
    exe_digest: Option<&str>,
) -> CheckCacheStatus {
    let off = |reason| CheckCacheStatus {
        dir: None,
        bypass: Some(reason),
    };
    if args.no_cache {
        return off(CacheBypass::NoCacheFlag);
    }
    if exe_digest.is_none() {
        return off(CacheBypass::EphemeralToolchain);
    }
    match args.cache_dir.clone().or(user_dir) {
        Some(dir) => CheckCacheStatus {
            dir: Some(dir),
            bypass: None,
        },
        None => off(CacheBypass::NoUserCacheDir),
    }
}

#[cfg(feature = "legacy-kore-k")]
#[derive(Debug, Serialize)]
struct FlowCheckCommandReport {
    schema: &'static str,
    manifest: PathBuf,
    wall_ms: u64,
    compile_ms: u64,
    cache: CheckCacheStatus,
    #[serde(skip_serializing_if = "Option::is_none")]
    baseline: Option<FlowGateReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutation_selection: Option<MutationSelectionStatus>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutation_resolution: Option<MutationResolutionReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutation_parse: Option<MutationParseReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutations: Option<MutationGateReport>,
}

/// Stack of the command thread. `kayo_par::with_worker_stack` allocates a stack segment for each
/// outermost evaluation unless half of its worker stack is still free.
const MAIN_STACK_BYTES: usize = 128 * 1024 * 1024;

fn main() -> ExitCode {
    let command = std::thread::Builder::new()
        .name("kayo-main".to_owned())
        .stack_size(MAIN_STACK_BYTES)
        .spawn(run_cli);
    match command {
        Ok(thread) => thread
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
        Err(_) => run_cli(),
    }
}

fn run_cli() -> ExitCode {
    let _ = kayo_par::install_global();
    let _ = kayo_cas_core::pin_current_exe();
    kayo_dsl::lang::prove::register_ide_law_prover();
    let cli = Cli::parse();
    match dispatch(&cli) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(err) => {
            if cli.json {
                if let Ok(json) = render_cli_error_json(&err) {
                    eprintln!("{json}");
                    return ExitCode::FAILURE;
                }
            } else if let CliError::Lang(lang_err) = &err {
                let styled = io::IsTerminal::is_terminal(&io::stderr());
                eprintln!("{}", render_lang_error(lang_err, styled));
                return ExitCode::FAILURE;
            }
            eprintln!("kayo error: {err}");
            ExitCode::FAILURE
        }
    }
}

fn dispatch(cli: &Cli) -> Result<bool, CliError> {
    match &cli.command {
        Command::Check(args) => {
            let (clean, rendered) = run_check(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Run(args) => {
            let (clean, rendered) = run_command(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Prove(cmd) => dispatch_prove(cmd, cli.json),
        Command::Hillclimb(args) => {
            let (clean, rendered) = audit_cmd::run_hillclimb(&audit_cmd::AuditCmdParams {
                target: &args.target,
                legs: args.legs.as_deref(),
                fast: args.fast,
                object_legs: args.object_legs.as_deref(),
                jobs: args.jobs,
                no_cache: args.no_cache,
                next: args.next,
                next_limit: args.next_limit,
                prune: args.prune,
                prune_domain: args.prune_domain.as_deref(),
                gate: args.gate,
                no_mutations: args.no_mutations,
                no_prove: args.no_prove,
                no_fuzz: args.no_fuzz,
                per_spec_mutants: args.per_spec_mutants,
                paranoid: args.paranoid,
                html_out: args.html.as_deref(),
                serve: false,
                port: 7420,
                check_law: None,
                log: args.log.as_deref(),
                json_output: cli.json,
            })?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Fuzz(args) => {
            let (clean, rendered) = fuzz_cmd::run(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Build(cmd) => {
            let (clean, rendered) = dispatch_build(cmd, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Fmt(args) => {
            let (clean, rendered) = fmt_cmd::run(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Diff(cmd) => {
            let (clean, rendered) = diff_cmd::run_command(cmd, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Inspect(args) => {
            let (clean, rendered) = inspect_cmd::run_inspect(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Serve(cmd) => dispatch_serve(cmd, cli.json),
        Command::Certify(cmd) => dispatch_certify(cmd, cli.json),
        Command::Kore(args) => {
            let (clean, rendered) = dispatch_kore(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Cache(args) => {
            let (clean, rendered) = cache_adapter::run_cache(args, cli.json)?;
            print!("{rendered}");
            Ok(clean)
        }
        Command::Internal(cmd) => dispatch_internal(cmd, cli.json),
    }
}

fn dispatch_prove(cmd: &ProveCommand, json: bool) -> Result<bool, CliError> {
    match cmd {
        ProveCommand::Laws { target, check_law } => {
            let (clean, rendered) = match check_law {
                Some(law_path) => audit_cmd::run_check_law(target, law_path, json)?,
                None => run_dsl_prove(target, json)?,
            };
            print!("{rendered}");
            Ok(clean)
        }
        ProveCommand::Refine(args) => {
            let (clean, rendered) = refine_cmd::run(args, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        ProveCommand::Adequacy(args) => {
            let (clean, rendered) = adequacy_cmd::run(args, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        ProveCommand::Resolve(args) => {
            let (clean, rendered) = resolve_cmd::run(args, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        ProveCommand::Lean(lean_cmd) => lean_cmd::run(lean_cmd, json),
    }
}

fn dispatch_build(cmd: &BuildCommand, json_output: bool) -> Result<(bool, String), CliError> {
    match cmd {
        BuildCommand::Emit {
            file,
            out_dir,
            mutants,
        } => run_dsl_emit(file, out_dir.as_deref(), *mutants, json_output),
        BuildCommand::Wit { target, out } => run_dsl_wit(target, out.as_deref(), json_output),
        BuildCommand::Component {
            target,
            out,
            test,
            strip_mocks,
        } => run_dsl_build_component(target, out, test.as_deref(), *strip_mocks, json_output),
        BuildCommand::Componentize { input, out } => run_dsl_componentize(input, out, json_output),
        BuildCommand::StepDriver { spec, machine, out } => {
            run_dsl_build_step_driver(spec, machine.as_deref(), out.as_deref(), json_output)
        }
        BuildCommand::Editors { target, out, ext } => {
            run_dsl_editor_bundle(target, out, ext.as_deref(), json_output)
        }
    }
}

fn dispatch_serve(cmd: &ServeCommand, json: bool) -> Result<bool, CliError> {
    match cmd {
        ServeCommand::Lsp(args) => lsp_cmd::run_lsp(args),
        ServeCommand::Mcp(args) => {
            mcp_cmd::run_mcp(args)?;
            Ok(true)
        }
        ServeCommand::Dap(args) => {
            let (clean, rendered) = dap_cmd::run(args, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        ServeCommand::ReviewUi(args) => {
            let (clean, rendered) = audit_cmd::run_hillclimb(&audit_cmd::AuditCmdParams {
                target: &args.target,
                legs: args.legs.as_deref(),
                fast: args.fast,
                object_legs: None,
                jobs: None,
                no_cache: args.no_cache,
                next: false,
                next_limit: 15,
                prune: false,
                prune_domain: None,
                gate: false,
                no_mutations: args.no_mutations,
                no_prove: args.no_prove,
                no_fuzz: args.no_fuzz,
                per_spec_mutants: args.per_spec_mutants,
                paranoid: args.paranoid,
                html_out: None,
                serve: true,
                port: args.port,
                check_law: None,
                log: args.log.as_deref(),
                json_output: json,
            })?;
            print!("{rendered}");
            Ok(clean)
        }
        ServeCommand::Adapter { leg, spec, machine } => {
            let (clean, rendered) = run_dsl_adapter(leg, spec.as_deref(), machine.as_deref())?;
            print!("{rendered}");
            Ok(clean)
        }
    }
}

fn dispatch_certify(cmd: &CertifyCommand, json: bool) -> Result<bool, CliError> {
    match cmd {
        CertifyCommand::Review(args) => {
            let (clean, rendered) = audit_cmd::run_review(&args.target, &args.action, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        CertifyCommand::SignOff(args) => {
            let (clean, rendered) = signoff_cmd::run(args, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        CertifyCommand::Revoke(args) => {
            let (clean, rendered) = revoke_cmd::run(args, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        CertifyCommand::Trace(args) => certify_cmd::run(args, json),
    }
}

fn dispatch_internal(cmd: &InternalCommand, json: bool) -> Result<bool, CliError> {
    match cmd {
        InternalCommand::CoreDump { file } => {
            let core = elaborate_project_or_path(file)?;
            let dump = kayo_dsl::lang::core_dump::dump_pure_core(&core)
                .map_err(|reason| CliError::InvalidArgument(format!("pure core dump: {reason}")))?;
            if json {
                let report = serde_json::json!({
                    "schema": "kayo-core-dump/1",
                    "file": file,
                    "core": dump,
                });
                println!("{}", serde_json::to_string_pretty(&report)?);
            } else {
                print!("{dump}");
            }
            Ok(true)
        }
        InternalCommand::Selftest(sub) => {
            let (clean, rendered) = selftest_cmd::run(sub, json)?;
            print!("{rendered}");
            Ok(clean)
        }
        InternalCommand::Mutations { file } => {
            let (clean, rendered) = run_dsl_mutations(file, json)?;
            print!("{rendered}");
            Ok(clean)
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

fn has_kore_extension(path: &Path) -> bool {
    path.extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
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

struct LoadedKoreTarget {
    main_module: String,
    definition: kayo_kore::Definition,
    definition_digest: kayo_kore::ContentDigest,
    sentence_count: u32,
}

fn load_kore_target_from_file(
    path: &Path,
    explicit_module: Option<&str>,
    telemetry: &CollectingTelemetrySink,
) -> Result<LoadedKoreTarget, CliError> {
    let parse_timer = StageTimer::start(telemetry, "kore.parse");
    let source = fs::read_to_string(path)?;
    let definition = parse_definition(&source)?;
    let _ = parse_timer.finish();

    let main_module = resolve_kore_main_module(&definition, explicit_module)?;
    let definition_digest = digest_definition(&definition);
    let sentence_count: u32 = definition
        .modules
        .iter()
        .map(|module| module.sentences.len())
        .sum::<usize>()
        .try_into()
        .unwrap_or(u32::MAX);
    Ok(LoadedKoreTarget {
        main_module,
        definition,
        definition_digest,
        sentence_count,
    })
}

#[cfg(feature = "legacy-kore-k")]
fn load_compiled_bundle_target(
    bundle_dir: &Path,
    telemetry: &CollectingTelemetrySink,
) -> Result<LoadedKoreTarget, CliError> {
    let bundle = CompiledBundle::load_with_telemetry(bundle_dir, telemetry)?;
    Ok(LoadedKoreTarget {
        main_module: bundle.manifest.main_module,
        definition: bundle.payload.definition,
        definition_digest: bundle.manifest.definition_digest,
        sentence_count: bundle.manifest.sentence_count,
    })
}

#[cfg(not(feature = "legacy-kore-k"))]
fn load_compiled_bundle_target(
    bundle_dir: &Path,
    _telemetry: &CollectingTelemetrySink,
) -> Result<LoadedKoreTarget, CliError> {
    Err(CliError::InvalidArgument(format!(
        "loading compiled K bundle directory `{}` requires building kayo-cli with `--features legacy-kore-k` (pass a `.kore` or `.kayo` file directly)",
        bundle_dir.display()
    )))
}

fn render_json_with_schema<T: Serialize>(schema: &str, value: &T) -> Result<String, CliError> {
    let mut val = serde_json::to_value(value)?;
    if let serde_json::Value::Object(ref mut map) = val {
        map.entry("schema".to_owned())
            .or_insert_with(|| serde_json::Value::String(schema.to_owned()));
    }
    let mut out = serde_json::to_string_pretty(&val)?;
    out.push('\n');
    Ok(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "single end-to-end dsl check pipeline including overlap policy and JSON/text output"
)]
fn run_dsl_check(file: &Path, fast: bool, json_output: bool) -> Result<(bool, String), CliError> {
    let start = Instant::now();
    let core = elaborate_project_or_path_for_check(file)?;

    let (module, kore_digest, sentence_count) = if fast {
        ("KAYO-SPEC".to_owned(), None, None)
    } else {
        use kayo_dsl::lang::backend::symbolic::{
            KoreProfile, emit_validated_kore_definition, emit_validated_kore_definition_with_digest,
        };
        kayo_dsl::lang::backend::dry_check_backends(&core)?;
        let (definition, kore_digest) = if json_output {
            let (definition, digest) =
                emit_validated_kore_definition_with_digest(&core, KoreProfile::Default)?;
            (definition, Some(digest.to_string()))
        } else {
            (emit_validated_kore_definition(&core, KoreProfile::Default)?, None)
        };
        let module = resolve_kore_main_module(&definition, None)?;
        let sentence_count: usize = definition.modules.iter().map(|m| m.sentences.len()).sum();
        (module, kore_digest, Some(sentence_count))
    };

    let loaded_manifest = if file.is_dir()
        || file.file_name().is_some_and(|n| n == "kayo.toml")
    {
        kayo_dsl::lang::manifest::KayoManifest::load(file).ok()
    } else {
        None
    };
    let (after_pairs, stale_pairs) = loaded_manifest
        .as_ref()
        .map_or_else(|| (core.overlaps.unresolved.clone(), Vec::new()), |m| {
            m.apply_ordered_pairs(&core.overlaps.unresolved)
        });
    if !stale_pairs.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "stale-ordered-pair: waiver(s) matched no unresolved overlap: {}",
            stale_pairs.join(", ")
        )));
    }
    let ordered_rules: BTreeSet<String> = loaded_manifest
        .map(|m| m.ordered_rules.into_iter().collect())
        .unwrap_or_default();
    let unresolved_overlaps: Vec<String> = after_pairs
        .iter()
        .filter(|entry| {
            if ordered_rules.is_empty() {
                return true;
            }
            let Some((machine, pair)) = entry.split_once(": ") else {
                return true;
            };
            let Some((a, b)) = pair.split_once(" <-> ") else {
                return true;
            };
            !ordered_rules.contains(&format!("{machine}::{a}"))
                && !ordered_rules.contains(&format!("{machine}::{b}"))
        })
        .cloned()
        .collect();
    let rule_count: usize = core.machines.iter().map(|m| m.rules.len()).sum();
    let clean = unresolved_overlaps.is_empty();

    let report = DslCheckReport {
        schema: "kayo-check/1",
        file: file.to_path_buf(),
        module,
        world1_digest: core.semantic_digest.clone(),
        kore_digest,
        type_count: core.structs.len() + core.enums.len(),
        function_count: core.world1_fns().count(),
        machine_count: core.machines.len(),
        rule_count,
        sentence_count,
        clean,
        unresolved_overlaps,
        proven_disjoint_count: core.overlaps.proven_disjoint,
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
    if let Some(sc) = report.sentence_count {
        let _ = writeln!(
            out,
            "  counts: {} types, {} fns, {} machines, {} rules ({sc} KORE sentences)",
            report.type_count, report.function_count, report.machine_count, report.rule_count,
        );
    } else {
        let _ = writeln!(
            out,
            "  counts: {} types, {} fns, {} machines, {} rules (fast/frontend-only)",
            report.type_count, report.function_count, report.machine_count, report.rule_count,
        );
    }
    if let Some(kd) = &report.kore_digest {
        let _ = writeln!(out, "  kore_digest: {kd}");
    }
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
    let core = elaborate_project_or_path(file)?;
    let parse_micros = duration_micros_u64(parse_start.elapsed());

    let gen_start = Instant::now();
    let mut generated = generate_core_mutants(&core, 256, &BTreeSet::new());
    let grammar_cap = 256_usize.saturating_sub(generated.len());
    generated.extend(
        kayo_dsl::lang::hillclimb::generate_grammar_auto_mutants_standalone(&core, grammar_cap),
    );
    let generation_micros = duration_micros_u64(gen_start.elapsed());

    let rule_count: usize = core.machines.iter().map(|m| m.rules.len()).sum();
    let mutations: Vec<DslMutationEntry> = generated
        .into_iter()
        .map(|(id, mutated)| DslMutationEntry {
            id,
            mutated_digest: mutated.compute_world1_digest(),
        })
        .collect();

    let report = DslMutationsReport {
        schema: "kayo-internal-mutations/1",
        file: file.to_path_buf(),
        world1_digest: core.semantic_digest.clone(),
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
        return Ok((clean, render_json_with_schema("kayo-build-emit/1", &report)?));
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
            "schema": "kayo-build-editors/1",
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

#[cfg(feature = "wit-validate")]
fn validate_emitted_wit(wit: &str) -> Result<(), CliError> {
    kayo_hooks::validate_wit_document(wit).map_err(|e| CliError::InvalidArgument(e.to_string()))
}

#[cfg(not(feature = "wit-validate"))]
fn validate_emitted_wit(_wit: &str) -> Result<(), CliError> {
    Err(CliError::InvalidArgument(
        "emitting WIT requires a kayo build with --features wit-validate".to_owned(),
    ))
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
    validate_emitted_wit(&wit)?;
    if let Some(path) = out_path {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, &wit)?;
        if json_output {
            let mut s = serde_json::to_string_pretty(&serde_json::json!({
                "schema": "kayo-build-wit/1",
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
            "schema": "kayo-build-wit/1",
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
            "schema": "kayo-build-componentize/1",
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
        let core = elaborate_project_or_path(target)?;
        let stem = target
            .file_stem()
            .and_then(|s| s.to_str())
            .map(str::to_owned);
        (core, stem)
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
            "schema": "kayo-build-component/1",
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

fn run_dsl_build_step_driver(
    spec: &Path,
    machine: Option<&str>,
    out_path: Option<&Path>,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let core = if (spec.is_dir() && spec.join("kayo.toml").is_file())
        || spec.file_name().is_some_and(|n| n == "kayo.toml")
    {
        load_project(spec)?.core
    } else {
        elaborate_project_or_path(spec)?
    };
    let artifact =
        kayo_lang_verify::lang::step_driver_wasm::build_step_driver_component(&core, machine)
            .map_err(|err| CliError::InvalidArgument(err.to_string()))?;
    if let Some(path) = out_path {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, &artifact.wasm_bytes)?;
    }
    if json_output {
        let describe: serde_json::Value = serde_json::from_str(&artifact.describe_json)
            .unwrap_or_else(|_| serde_json::Value::String(artifact.describe_json.clone()));
        let mut s = serde_json::to_string_pretty(&serde_json::json!({
            "schema": "kayo-build-step-driver/1",
            "spec": spec,
            "out": out_path,
            "machine": artifact.machine,
            "exec_digest": artifact.exec_digest,
            "component_digest": artifact.component_digest,
            "wasm_bytes": artifact.wasm_bytes.len(),
            "describe": describe,
        }))?;
        s.push('\n');
        return Ok((true, s));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "built step-driver component for machine `{}` ({} bytes)",
        artifact.machine,
        artifact.wasm_bytes.len()
    );
    if let Some(path) = out_path {
        let _ = writeln!(out, "out: {}", path.display());
    }
    let _ = writeln!(out, "exec_digest: {}", artifact.exec_digest);
    let _ = writeln!(out, "component_digest: {}", artifact.component_digest);
    let _ = writeln!(out, "describe: {}", artifact.describe_json);
    Ok((true, out))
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
            "schema": "kayo-run/1",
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

/// The program at `target`, and the hook runtimes of its `kayo.toml` when it is a project.
fn load_run_target(target: &Path) -> Result<(kayo_dsl::lang::core_ir::CoreProgram, WasmHooks), CliError> {
    if (target.is_dir() && target.join("kayo.toml").is_file())
        || target.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let proj = load_project(target)?;
        let hooks = proj.load_wasm_hooks()?;
        Ok((proj.core, hooks))
    } else {
        let core = elaborate_project_or_path(target)?;
        Ok((core, BTreeMap::new()))
    }
}

fn find_trace_expr_in_tests(
    core: &kayo_dsl::lang::core_ir::CoreProgram,
) -> Option<(String, kayo_dsl::lang::core_ir::Expr)> {
    use kayo_dsl::lang::core_ir::{CoreTy, Expr, MachineRef, for_each_child};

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

    fn collect(e: &Expr, ty: &CoreTy, out: &mut Vec<Expr>) {
        if e.ty() == ty && is_closed(e) {
            out.push(e.clone());
        } else {
            for_each_child(e, &mut |c| collect(c, ty, out));
        }
    }

    for machine in &core.machines {
        let trace_ty = CoreTy::Trace(MachineRef::plain(machine.name.clone()));
        let mut found = Vec::new();
        for t in core.tests.iter().filter(|t| t.hook_binds.is_empty()) {
            collect(&t.body, &trace_ty, &mut found);
        }
        if let Some(expr) = found.into_iter().next() {
            return Some((machine.name.clone(), expr));
        }
    }
    None
}

#[expect(
    clippy::too_many_lines,
    reason = "extracts machine trace from test expressions or evaluated Trace<M> values and emits .ktrc or .itf.json"
)]
fn write_dsl_run_trace_out(
    core: &kayo_dsl::lang::core_ir::CoreProgram,
    wasm_hooks: &WasmHooks,
    out_path: &Path,
) -> Result<(), CliError> {
    use kayo_dsl::lang::core_eval::{
        MachineTraceRecorder, NormativeLimits, PreparedProgram, StepTraceEntry, TraceAction,
        TraceEnd,
    };
    use kayo_dsl::lang::core_ir::{CoreTy, Expr, MachineRef};
    use kayo_dsl::lang::val::Val;
    use kayo_hooks::tape::TapeMode;
    use kayo_lang_verify::lang::itf_replay::{
        ReplayAction, ReplayItfMeta, collect_def_digests, machine_exec_digest,
    };
    use kayo_lang_verify::lang::kayotrc::{
        KayotrcReader, KayotrcWriteInput, export_ktrc_to_itf_json, write_kayotrc_bytes,
    };

    if core.machines.is_empty() {
        return Err(CliError::InvalidArgument(
            "`--trace-out` requires a `.kayo` spec declaring at least one `machine`".to_owned(),
        ));
    }

    let prepared = Box::new(PreparedProgram::new(core));
    let taped_hooks: WasmHooks = wasm_hooks
        .iter()
        .map(|(k, rt)| {
            let taped = rt.clone_with_hook_tape(kayo_hooks::SharedHookTape::new(
                TapeMode::FullCassette,
            ));
            (k.clone(), Arc::new(taped))
        })
        .collect();

    let mut write_input: Option<Box<KayotrcWriteInput>> = None;

    if let Some((machine_name, expr)) = find_trace_expr_in_tests(core)
        && let Some(machine) = core.resolve_machine(&machine_name)
    {
        let mut calls = Vec::new();
        let mut cur = &expr;
        while let Expr::MethodCall {
            base, method, args, ..
        } = cur
        {
            calls.push((method.as_str(), args.as_slice()));
            cur = base;
        }
        let (is_run, fields) = match cur {
            Expr::MachineInit { fields, .. } => (false, Some(fields)),
            Expr::MachineRun { fields, .. } => (true, Some(fields)),
            _ => (false, None),
        };
        if let Some(fields) = fields {
            let trace_ty = CoreTy::Trace(MachineRef::plain(machine.name.clone()));
            let init_expr = Expr::MachineInit {
                generic_args: Vec::new(),
                machine: machine.name.clone(),
                fields: fields.clone(),
                hook_binds: Vec::new(),
                result_ty: trace_ty,
            };
            if let EvalOutcome::Finished(Val::List(steps)) =
                prepared.eval_test_body(&init_expr, NormativeLimits::DEFAULT)
                && let Some(Val::Step(step0)) = steps.first()
            {
                let init_tapes = step0.tapes.clone();
                let mut actions: Vec<ReplayAction> = Vec::new();
                if is_run {
                    actions.push(ReplayAction::Resume);
                }
                let mut ok_actions = true;
                for (method, raw_args) in calls.into_iter().rev() {
                    if method == "resume" && raw_args.is_empty() {
                        actions.push(ReplayAction::Resume);
                        continue;
                    }
                    let known = machine
                        .rules
                        .iter()
                        .any(|r| r.name == method && (r.has_input_parens || r.input.is_some()));
                    if !known {
                        ok_actions = false;
                        break;
                    }
                    let mut vals = Vec::with_capacity(raw_args.len());
                    for arg in raw_args {
                        if let EvalOutcome::Finished(v) =
                            prepared.eval_test_body(arg, NormativeLimits::DEFAULT)
                        {
                            vals.push(v);
                        } else {
                            ok_actions = false;
                            break;
                        }
                    }
                    if !ok_actions {
                        break;
                    }
                    actions.push(ReplayAction::invoke(method, vals));
                }
                if ok_actions {
                    let trace_actions: Vec<TraceAction<'_>> =
                        actions.iter().map(ReplayAction::to_trace_action).collect();
                    let recorded = MachineTraceRecorder::record(
                        core,
                        &machine.name,
                        init_tapes.clone(),
                        &trace_actions,
                        &taped_hooks,
                        NormativeLimits::DEFAULT,
                    );
                    let cassettes = ReplayItfMeta::extract_hook_cassettes(&taped_hooks);
                    let meta = ReplayItfMeta::from_run(
                        core,
                        &machine.name,
                        init_tapes,
                        None,
                        NormativeLimits::DEFAULT,
                        actions,
                        cassettes,
                    )?
                    .with_def_digests(collect_def_digests(core));
                    write_input = Some(Box::new(KayotrcWriteInput::from_recorder_and_meta(
                        &recorded, &meta,
                    )));
                }
            }
        }
    }

    if write_input.is_none() {
        for test in core.tests.iter().filter(|t| t.hook_binds.is_empty()) {
            if let EvalOutcome::Finished(Val::List(items)) =
                prepared.eval_test_body(&test.body, NormativeLimits::DEFAULT)
                && !items.is_empty()
                && items.iter().all(|v| matches!(v, Val::Step(_)))
                && let Val::Step(first) = &items[0]
            {
                let machine_name = first.machine.clone();
                let init_tapes = first.tapes.clone();
                let spec_digest = machine_exec_digest(core, &machine_name)
                    .unwrap_or_else(|_| core.semantic_digest.clone());
                let steps: Vec<StepTraceEntry> = items
                    .iter()
                    .enumerate()
                    .map(|(idx, val)| {
                        let events = match val {
                            Val::Step(sv) => match &sv.event {
                                Val::Some(ev) => vec![(**ev).clone()],
                                _ => Vec::new(),
                            },
                            _ => Vec::new(),
                        };
                        StepTraceEntry {
                            step_index: idx,
                            rule_name: if idx == 0 {
                                "kayo::init".to_owned()
                            } else {
                                "kayo::step".to_owned()
                            },
                            inputs: Vec::new(),
                            emitted_events: events,
                            state_after: val.clone(),
                        }
                    })
                    .collect();
                write_input = Some(Box::new(KayotrcWriteInput {
                    machine: machine_name,
                    spec_digest,
                    schema: String::new(),
                    source_digest: None,
                    def_digests: collect_def_digests(core),
                    spec_snapshot_digest: None,
                    hook_tape_digests: BTreeMap::new(),
                    inline_hook_cassettes: BTreeMap::new(),
                    init_tapes,
                    init_state: None,
                    limits: NormativeLimits::DEFAULT,
                    actions: Vec::new(),
                    steps,
                    step_incarnations: Vec::new(),
                    incarnations: Vec::new(),
                    end: TraceEnd::Ok,
                    checkpoints: Vec::new(),
                    extensions: None,
                }));
                break;
            }
        }
    }

    let Some(input) = write_input else {
        return Err(CliError::InvalidArgument(
            "`--trace-out` requires a `.kayo` spec with a machine test producing a `Trace<M>` (for example `test t { M::init({...}).rule(...) }` or `M::run({...})`)"
                .to_owned(),
        ));
    };

    let ktrc_bytes = write_kayotrc_bytes(&input)
        .map_err(|e| CliError::InvalidArgument(format!("failed to encode trace: {e}")))?;
    if let Some(parent) = out_path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    if out_path.to_string_lossy().ends_with(".itf.json") {
        let mut reader = KayotrcReader::from_bytes(ktrc_bytes)
            .map_err(|e| CliError::InvalidArgument(format!("failed to decode trace: {e}")))?;
        let itf = export_ktrc_to_itf_json(&mut reader)
            .map_err(|e| CliError::InvalidArgument(format!("failed to export ITF trace: {e}")))?;
        let mut text = serde_json::to_string_pretty(&itf)?;
        text.push('\n');
        fs::write(out_path, text)?;
    } else {
        fs::write(out_path, ktrc_bytes)?;
    }
    Ok(())
}

fn run_dsl_run(
    target: &Path,
    legs_csv: &str,
    trace_out: Option<&Path>,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut parsed_legs = Vec::new();
    for raw in legs_csv.split(',').filter(|s| !s.trim().is_empty()) {
        let leg = CompareLeg::parse_name(raw).map_err(CliError::InvalidArgument)?;
        if !parsed_legs.contains(&leg) {
            parsed_legs.push(leg);
        }
    }
    let (core, wasm_hooks) = load_run_target(target)?;
    let results = compare_core_all_tests_with_hooks(&core, &parsed_legs, &wasm_hooks);
    if let Some(out_path) = trace_out {
        write_dsl_run_trace_out(&core, &wasm_hooks, out_path)?;
    }
    let mut clean = !results.is_empty() && !parsed_legs.is_empty();
    for (_, outcomes) in &results {
        if outcomes.is_empty() {
            clean = false;
            continue;
        }
        let mut baseline: Option<&CanonicalOutcome> = None;
        for out in outcomes.values() {
            match out {
                CanonicalOutcome::NotRun { .. }
                | CanonicalOutcome::Error { .. }
                | CanonicalOutcome::SoundnessFault { .. }
                | CanonicalOutcome::Incomplete { .. }
                | CanonicalOutcome::Refused { .. } => {
                    clean = false;
                }
                CanonicalOutcome::Finished { .. } | CanonicalOutcome::NotApplicable => {
                    if let Some(base) = baseline {
                        if out != base {
                            clean = false;
                        }
                    } else {
                        baseline = Some(out);
                    }
                }
            }
        }
    }
    if json_output {
        let mut payload = serde_json::json!({
            "schema": "kayo-run/1",
            "target": target,
            "hooks_loaded": wasm_hooks.keys().collect::<Vec<_>>(),
            "clean": clean,
            "tests": results,
        });
        if let Some(out_path) = trace_out
            && let Some(obj) = payload.as_object_mut()
        {
            obj.insert(
                "trace_out".to_owned(),
                serde_json::json!(out_path.display().to_string()),
            );
        }
        let mut s = serde_json::to_string_pretty(&payload)?;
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
    if let Some(out_path) = trace_out {
        let _ = writeln!(out, "  trace: {}", out_path.display());
    }
    for (tname, outcomes) in &results {
        for (leg, outcome) in outcomes {
            let _ = writeln!(out, "  [{tname}] {:<9} -> {outcome:?}", leg.as_str());
        }
    }
    Ok((clean, out))
}

fn run_dsl_prove(target: &Path, json_output: bool) -> Result<(bool, String), CliError> {
    let core = elaborate_project_or_path(target)?;
    let report = prove_core_laws_with_z3(&core)?;
    let clean = report.is_clean();
    if json_output {
        return Ok((clean, render_json_with_schema("kayo-prove-laws/1", &report)?));
    }
    Ok((clean, report.render_text()))
}

fn run_dsl_adapter(
    leg_name: &str,
    spec: Option<&Path>,
    machine: Option<&str>,
) -> Result<(bool, String), CliError> {
    let leg = CompareLeg::parse_name(leg_name).map_err(CliError::InvalidArgument)?;
    let mut endpoint = fuzz_cmd::leg_endpoint(leg, spec, machine)?;
    kayo_lang_verify::lang::adapter_proto::serve_jsonl(
        &mut *endpoint,
        io::stdin().lock(),
        io::stdout().lock(),
    )?;
    Ok((true, String::new()))
}

fn dispatch_kore(args: &KoreArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let rendered = match &args.action {
        KoreAction::Transform(a) => return kore_corpus_cmd::run_transform(a, json_output),
        KoreAction::Census(a) => return kore_corpus_cmd::run_census(a, json_output),
        KoreAction::CorpusBoundary(a) => {
            return kore_corpus_cmd::run_corpus_boundary(a, json_output);
        }
        KoreAction::Coherence(a) => return kore_corpus_cmd::run_coherence(a, json_output),
        KoreAction::Rulings(a) => return kore_corpus_cmd::run_rulings(a, json_output),
        KoreAction::Expect(a) => return kore_corpus_cmd::run_expect(a, json_output),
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
    }?;
    Ok((true, rendered))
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
            "schema": "kayo-kore/1",
            "action": "sentences_equal",
            "equal": equal,
            "drop_attributes": drop_attrs,
        }))?;
        out.push('\n');
        return Ok(out);
    }
    Ok(format!("{}\n", if equal { "equal" } else { "different" }))
}

/// Parses a KORE attribute list literal (`[...]` or comma-separated attribute patterns) using the
/// canonical `kayo-kore` parser.
fn parse_kore_attributes_str(raw: &str) -> Result<Attributes, KoreError> {
    let trimmed = raw.trim();
    let wrapped = if trimmed.starts_with('[') && trimmed.ends_with(']') {
        format!("{trimmed} module M endmodule []")
    } else {
        format!("[{trimmed}] module M endmodule []")
    };
    Ok(parse_definition(&wrapped)?.attributes)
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
            "schema": "kayo-kore/1",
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
            "schema": "kayo-kore/1",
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
        return render_json_with_schema("kayo-kore/1", &fv);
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
            "schema": "kayo-kore/1",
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

#[cfg(feature = "legacy-kore-k")]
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
            "schema": "kayo-kore/1",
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

#[cfg(not(feature = "legacy-kore-k"))]
fn run_kore_end_shape(
    _input: &str,
    _is_kast_json: bool,
    _json_output: bool,
) -> Result<String, CliError> {
    Err(CliError::InvalidArgument(
        "`kayo kore end-shape` requires building kayo-cli with `--features legacy-kore-k`"
            .to_owned(),
    ))
}

#[cfg(feature = "legacy-kore-k")]
fn run_kore_stated_facts(
    file: &Path,
    main_module: Option<&str>,
    json_output: bool,
) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let def = parse_definition(&source)?;
    let facts = stated_fact_axioms(&def, main_module);
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "schema": "kayo-kore/1",
            "action": "stated_facts",
            "facts": facts,
        }))?;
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

#[cfg(not(feature = "legacy-kore-k"))]
fn run_kore_stated_facts(
    _file: &Path,
    _main_module: Option<&str>,
    _json_output: bool,
) -> Result<String, CliError> {
    Err(CliError::InvalidArgument(
        "`kayo kore stated-facts` requires building kayo-cli with `--features legacy-kore-k`"
            .to_owned(),
    ))
}

#[cfg(feature = "legacy-kore-k")]
fn run_kore_boundary(
    file: &Path,
    main_module: Option<&str>,
    json_output: bool,
) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let def = parse_definition(&source)?;
    let report = kompile_boundary(&def, main_module);
    if json_output {
        return render_json_with_schema("kayo-kore/1", &report);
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

#[cfg(not(feature = "legacy-kore-k"))]
fn run_kore_boundary(
    _file: &Path,
    _main_module: Option<&str>,
    _json_output: bool,
) -> Result<String, CliError> {
    Err(CliError::InvalidArgument(
        "`kayo kore boundary` requires building kayo-cli with `--features legacy-kore-k`"
            .to_owned(),
    ))
}

fn run_kore_parse(file: &Path, is_pattern: bool, json_output: bool) -> Result<String, CliError> {
    let source = fs::read_to_string(file)?;
    let report = if is_pattern {
        let pat = parse_pattern(&source)?;
        let digest = digest_pattern(&pat).to_string();
        KoreOperationReport {
            schema: "kayo-kore/1",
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
            schema: "kayo-kore/1",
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
            schema: "kayo-kore/1",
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
        schema: "kayo-kore/1",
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
            schema: "kayo-kore/1",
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
    target: &LoadedKoreTarget,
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
        RequestCacheKey::compute(target.definition_digest, &runtime_config, &request)
            .to_string();

    let engine = NativeSymbolicEngine::from_kore_definition(
        &target.definition,
        &target.main_module,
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

/// Executes `kayo run`, returning `(clean, rendered)`.
///
/// Dispatches cleanly across `.wasm` components, `.kayo`/`kayo.toml` specs (with `--legs` or
/// hook tapes), and `.kore` definitions / compiled bundles, rejecting mismatched flags.
fn run_command(args: &RunArgs, json_output: bool) -> Result<(bool, String), CliError> {
    if args.is_component_target() {
        return run_dsl_run_component(
            &args.bundle,
            &args.hooks,
            args.fuel.unwrap_or(1_000_000_000),
            json_output,
        );
    }
    if !is_kayo_spec_target(&args.bundle) {
        if args.uses_tapes() {
            return Err(CliError::InvalidArgument(
                "--record-tape, --replay-tape and --rerun-hook need a `kayo.toml` project"
                    .to_owned(),
            ));
        }
        if args.legs.is_some() {
            return Err(CliError::InvalidArgument(
                "`--legs` applies only to `.kayo` specs or `kayo.toml` projects".to_owned(),
            ));
        }
        if args.trace_out.is_some() {
            return Err(CliError::InvalidArgument(
                "`--trace-out` applies only to `.kayo` specs or `kayo.toml` projects".to_owned(),
            ));
        }
        return run_symbolic(args, json_output);
    }
    let unsupported = args.kore_only_flags();
    if !unsupported.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "`kayo run {}` evaluates a Kayo spec, which does not support {}; \
             these flags apply only to compiled bundle and `.kore` targets",
            args.bundle.display(),
            unsupported.join(", ")
        )));
    }
    if args.uses_tapes() {
        return run_hook_tapes(args, json_output);
    }
    let legs = args.legs.as_deref().unwrap_or("core-eval");
    run_dsl_run(&args.bundle, legs, args.trace_out.as_deref(), json_output)
}

/// Records, replays or reruns the hook calls of a project. A run is clean when every test finishes.
fn run_hook_tapes(args: &RunArgs, json_output: bool) -> Result<(bool, String), CliError> {
    use serde_json::json;

    let target = &args.bundle;
    let is_project = target.join("kayo.toml").is_file()
        || target.file_name().is_some_and(|name| name == "kayo.toml");
    if !is_project {
        return Err(CliError::InvalidArgument(format!(
            "{}: --record-tape, --replay-tape and --rerun-hook need a `kayo.toml` project",
            target.display()
        )));
    }
    let project = load_project(target)?;
    if project.load_wasm_hooks()?.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "{}: no `[hooks]` entry has a compiled `.wasm` module",
            target.display()
        )));
    }
    let replayed = |e: HookReplayError| match e {
        HookReplayError::Lang(e) => CliError::from(e),
        e => CliError::PolicyViolation(e.to_string()),
    };
    if let [hook, file] = &args.rerun_hook[..] {
        project
            .rerun_hook_call(hook, Path::new(file))
            .map_err(replayed)?;
        return Ok((
            true,
            if json_output {
                format!(
                    "{:#}\n",
                    json!({ "schema": "kayo-run/1", "mode": "rerun", "hook": hook, "reproduced": true })
                )
            } else {
                format!("hook `{hook}`: {file} reproduces\n")
            },
        ));
    }
    let (mode, dir, outcomes) = if let Some(dir) = &args.record_tape {
        ("record", dir, project.record_hook_tapes(dir)?)
    } else if let Some(dir) = &args.replay_tape {
        (
            "replay",
            dir,
            project.replay_hook_tapes(dir).map_err(replayed)?,
        )
    } else {
        return Err(CliError::InvalidArgument(
            "--rerun-hook needs HOOK and FILE".to_owned(),
        ));
    };
    let clean = !outcomes.is_empty()
        && outcomes
            .iter()
            .all(|(_, o)| matches!(o, EvalOutcome::Finished(_)));
    let tests: Vec<(String, CanonicalOutcome)> = outcomes
        .into_iter()
        .map(|(name, outcome)| (name, eval_outcome_to_canonical(outcome)))
        .collect();
    if json_output {
        let tests: Vec<_> = tests
            .iter()
            .map(|(name, outcome)| json!({ "test": name, "outcome": outcome }))
            .collect();
        let report = json!({ "schema": "kayo-run/1", "mode": mode, "tapes": dir, "clean": clean, "tests": tests });
        return Ok((clean, format!("{report:#}\n")));
    }
    let mut out = format!("{mode} {}: {} test(s)\n", dir.display(), tests.len());
    for (name, outcome) in &tests {
        let _ = writeln!(out, "  {name}: {outcome:?}");
    }
    Ok((clean, out))
}

/// A native run is clean only when it reached a normal form with at least one result state;
/// budget exhaustion, deadline, open readings, host refusal, memory limit, incomplete runs,
/// and runs with no result state are not.
const fn native_run_is_clean(stop_reason: Option<StopReason>, result_count: usize) -> bool {
    match stop_reason {
        None => true,
        Some(StopReason::Finished) => result_count > 0,
        Some(
            StopReason::StepLimit
            | StopReason::PollLimit
            | StopReason::DeadlineExceeded
            | StopReason::OpenReading
            | StopReason::HostRefused
            | StopReason::MemoryLimit
            | StopReason::Incomplete,
        ) => false,
    }
}

fn run_symbolic(args: &RunArgs, json_output: bool) -> Result<(bool, String), CliError> {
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
    let target = if args.bundle.is_file() && has_kore_extension(&args.bundle) {
        load_kore_target_from_file(&args.bundle, args.module.as_deref(), &telemetry)?
    } else {
        load_compiled_bundle_target(&args.bundle, &telemetry)?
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

    let search = args.search.unwrap_or_default();
    let execution = match &args.pattern {
        Some(pattern_arg) => Some(execute_native_pattern(
            &target,
            pattern_arg,
            search,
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
        schema: "kayo-run/1",
        bundle_dir: args.bundle.clone(),
        main_module: target.main_module,
        definition_digest: target.definition_digest.to_string(),
        sentence_count: target.sentence_count,
        search_mode: search,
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

    let clean = native_run_is_clean(report.stop_reason, report.results.len());
    Ok((clean, render_run_report(&report, json_output)?))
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

/// How `--mutation-filter`, `--mutation-ids`, and `--mutation-limit` narrowed the catalog.
///
/// A narrowed run can only fail the mutation gate, never pass it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
struct MutationSelectionStatus {
    catalog_total: usize,
    selected: usize,
    narrowed_by: Vec<&'static str>,
}

impl MutationSelectionStatus {
    const fn is_narrowed(&self) -> bool {
        self.selected < self.catalog_total
    }

    fn render_line(&self) -> Option<String> {
        self.is_narrowed().then(|| {
            format!(
                "mutation gate: PARTIAL, {}/{} mutations selected by {}; a narrowed run never passes the gate",
                self.selected,
                self.catalog_total,
                self.narrowed_by.join(", ")
            )
        })
    }
}

fn select_kayo_mutations(
    mut inputs: Vec<KayoFlowMutationInput>,
    args: &CheckArgs,
) -> Result<(Vec<KayoFlowMutationInput>, MutationSelectionStatus), CliError> {
    let explicit_ids: Option<BTreeSet<String>> = args.mutation_ids.as_ref().map(|raw| {
        raw.split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect()
    });
    if let Some(ids) = &explicit_ids {
        let available: BTreeSet<&str> = inputs.iter().map(|m| m.id.as_str()).collect();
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

    let mut status = MutationSelectionStatus {
        catalog_total: inputs.len(),
        ..MutationSelectionStatus::default()
    };
    if let Some(needle) = args.mutation_filter.as_deref().map(str::to_ascii_lowercase) {
        inputs.retain(|m| {
            m.id.to_ascii_lowercase().contains(&needle)
                || m.misunderstanding.to_ascii_lowercase().contains(&needle)
        });
        if inputs.len() < status.catalog_total {
            status.narrowed_by.push("--mutation-filter");
        }
    }
    if let Some(ids) = &explicit_ids {
        let before = inputs.len();
        inputs.retain(|m| ids.contains(&m.id));
        if inputs.len() < before {
            status.narrowed_by.push("--mutation-ids");
        }
    }
    if let Some(limit) = args.mutation_limit {
        let before = inputs.len();
        inputs.truncate(limit);
        if inputs.len() < before {
            status.narrowed_by.push("--mutation-limit");
        }
    }
    status.selected = inputs.len();
    Ok((inputs, status))
}

#[cfg(feature = "legacy-kore-k")]
fn select_check_mutations(
    catalog: &MutationCatalog,
    args: &CheckArgs,
) -> Result<(MutationCatalog, BTreeSet<String>, MutationSelectionStatus), CliError> {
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

    let mut status = MutationSelectionStatus {
        catalog_total: catalog.mutation.len(),
        ..MutationSelectionStatus::default()
    };
    let mut filtered = filter_mutation_catalog(
        catalog,
        args.mutation_filter.as_deref(),
        None,
    );
    if filtered.mutation.len() < status.catalog_total {
        status.narrowed_by.push("--mutation-filter");
    }
    if let Some(ids) = &explicit_ids {
        let before = filtered.mutation.len();
        filtered.mutation.retain(|m| ids.contains(&m.id));
        if filtered.mutation.len() < before {
            status.narrowed_by.push("--mutation-ids");
        }
    }
    if let Some(limit) = args.mutation_limit {
        let before = filtered.mutation.len();
        filtered.mutation.truncate(limit);
        if filtered.mutation.len() < before {
            status.narrowed_by.push("--mutation-limit");
        }
    }
    status.selected = filtered.mutation.len();
    let selected_ids: BTreeSet<String> = filtered.mutation.iter().map(|m| m.id.clone()).collect();
    Ok((filtered, selected_ids, status))
}

#[cfg(feature = "legacy-kore-k")]
#[inline(never)]
fn compile_flow_spec_boxed(flow: &FlowConfig) -> Result<Box<CompiledFlowSpec>, CliError> {
    Ok(Box::new(CompiledFlowSpec::compile(
        flow,
        &NullTelemetrySink,
    )?))
}

#[cfg(feature = "legacy-kore-k")]
#[inline(never)]
fn run_flow_check_resolve_only(
    args: &CheckArgs,
    flow: &FlowConfig,
    cache: CheckCacheStatus,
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
    let (selected_catalog, _, selection) = select_check_mutations(&full_catalog, args)?;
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
        schema: "kayo-check/1",
        manifest: args.manifest.clone(),
        wall_ms,
        compile_ms: 0,
        cache,
        baseline: None,
        mutation_selection: Some(selection),
        mutation_resolution: Some(resolution),
        mutation_parse: parse_report,
        mutations: None,
    };
    if let Some(html_path) = &args.report_html {
        write_flow_check_html_report(html_path, &report)?;
    }
    Ok((ok, render_flow_check_report(&report, json_output)?))
}

#[cfg(feature = "legacy-kore-k")]
#[inline(never)]
fn run_flow_check_mutations(
    args: &CheckArgs,
    flow: &FlowConfig,
    compiled: &CompiledFlowSpec,
    baseline: &FlowGateReport,
    mutations_path: &Path,
) -> Result<
    (
        MutationSelectionStatus,
        MutationResolutionReport,
        MutationGateReport,
        bool,
    ),
    CliError,
> {
    let full_catalog = MutationCatalog::load(mutations_path)?;
    full_catalog.validate()?;
    let (selected_catalog, selected_ids, selection) =
        select_check_mutations(&full_catalog, args)?;
    let resolution = resolve_flow_mutations(flow, &selected_catalog)?;
    let hints = match &args.hints {
        Some(path) if path.is_file() => Some(HintsFile::load(path)?),
        _ => None,
    };
    let mut_opts = MutationGateOptions {
        reserve_ram_gib: args.effective_reserve_ram_gib(),
        max_workers: args.workers,
        full: args.full,
        filter_mutations: selected_ids,
        hints,
        ..MutationGateOptions::default()
    };
    let mut_report = run_flow_mutations(flow, compiled, baseline, &selected_catalog, &mut_opts)?;
    let mut_ok =
        resolution.unresolved == 0 && mut_report.passed() && !selection.is_narrowed();
    Ok((selection, resolution, mut_report, mut_ok))
}

#[cfg(feature = "legacy-kore-k")]
fn run_flow_check(args: &CheckArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let total_started = Instant::now();
    let cache_status = resolve_check_cache(
        args,
        cache_adapter::default_user_cas_dir(),
        kayo_cas_core::exe_fingerprint(),
    );
    let mut flow = Box::new(load_kore_flow_with_cache(
        &args.manifest,
        &cache_status.mode(),
    )?);
    if let Some(wf) = args.work_factor {
        flow.budget.work_factor = wf.max(1);
    }

    if args.resolve_only {
        return run_flow_check_resolve_only(args, &flow, cache_status, total_started, json_output);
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
    let _resolved_workers = resolve_worker_count(
        args.workers,
        args.effective_reserve_ram_gib(),
        DEFAULT_PER_WORKER_MIB,
    )?;

    let cas = if profiling {
        None
    } else {
        cache_status.mode().dir().map(CasStore::open).transpose()?
    };

    let compile_started = Instant::now();
    let compiled = compile_flow_spec_boxed(&flow)?;
    let compile_ms = duration_millis_u64(compile_started.elapsed());

    let baseline_opts = FlowGateOptions {
        reserve_ram_gib: args.effective_reserve_ram_gib(),
        max_workers: args.workers,
        poll_limit_override: args.max_polls,
        profile_polls: profiling,
        ..FlowGateOptions::default()
    };
    let baseline = run_flow_gate(&flow, &compiled, cas.as_ref(), &baseline_opts)?;
    let baseline_ok = baseline.passed();

    let (mutation_selection, mutation_resolution, mutations_report, mutations_ok) =
        if let Some(mutations_path) = &args.mutations {
            let (selection, res, mut_rep, ok) =
                run_flow_check_mutations(args, &flow, &compiled, &baseline, mutations_path)?;
            (Some(selection), Some(res), Some(mut_rep), ok)
        } else {
            (None, None, None, true)
        };

    let wall_ms = duration_millis_u64(total_started.elapsed());
    let report = FlowCheckCommandReport {
        schema: "kayo-check/1",
        manifest: args.manifest.clone(),
        wall_ms,
        compile_ms,
        cache: cache_status,
        baseline: Some(baseline),
        mutation_selection,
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

#[cfg(not(feature = "legacy-kore-k"))]
fn run_flow_check(args: &CheckArgs, _json_output: bool) -> Result<(bool, String), CliError> {
    Err(CliError::InvalidArgument(format!(
        "checking legacy K manifest `{}` requires building kayo-cli with `--features legacy-kore-k`",
        args.manifest.display()
    )))
}

#[cfg(feature = "legacy-kore-k")]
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
    match (&report.cache.dir, report.cache.bypass) {
        (Some(dir), _) => {
            let _ = writeln!(out, "cache: {}", dir.display());
        }
        (None, Some(CacheBypass::EphemeralToolchain)) => {
            let reason = kayo_cas_core::exe_fingerprint_status()
                .err()
                .map_or_else(String::new, |err| format!(": {err}"));
            let _ = writeln!(
                out,
                "cache: off ({}){reason}",
                CacheBypass::EphemeralToolchain.as_str()
            );
        }
        (None, Some(bypass)) => {
            let _ = writeln!(out, "cache: off ({})", bypass.as_str());
        }
        (None, None) => {
            let _ = writeln!(out, "cache: off");
        }
    }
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
    if let Some(line) = report
        .mutation_selection
        .as_ref()
        .and_then(MutationSelectionStatus::render_line)
    {
        let _ = writeln!(out, "{line}");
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

#[cfg(feature = "legacy-kore-k")]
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

#[cfg(feature = "legacy-kore-k")]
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
    let unsupported = args.k_only_flags();
    if !unsupported.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "flag(s) {} apply only to legacy K manifests and are not supported for `.kayo` manifests (`{}`)",
            unsupported.join(", "),
            args.manifest.display()
        )));
    }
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

    let mut mutation_selection = None;
    let mut_report = if let Some(mutations_path) = &args.mutations {
        let spec_root = resolve_spec_root_dir(&args.manifest, &manifest);
        let full_inputs = load_mutations_toml(mutations_path, &spec_root)?;
        let (mut_inputs, selection) = select_kayo_mutations(full_inputs, args)?;
        mutation_selection = Some(selection);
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

    let clean = baseline.is_clean()
        && mut_report.as_ref().is_none_or(|m| m.does_not_hold == 0)
        && mutation_selection
            .as_ref()
            .is_none_or(|selection| !selection.is_narrowed());
    if json_output {
        let mut out = serde_json::to_string_pretty(&serde_json::json!({
            "schema": "kayo-check/1",
            "baseline": baseline,
            "mutation_selection": mutation_selection,
            "mutations": mut_report,
        }))?;
        out.push('\n');
        return Ok((clean, out));
    }
    let mut text = baseline.render_text();
    if let Some(m) = &mut_report {
        text.push_str(&m.render_text());
    }
    if let Some(line) = mutation_selection
        .as_ref()
        .and_then(MutationSelectionStatus::render_line)
    {
        text.push_str(&line);
        text.push('\n');
    }
    Ok((clean, text))
}

fn enforce_check_lockfile_policy(args: &CheckArgs) -> Result<(), CliError> {
    let Some(lock_path) = &args.lockfile else {
        if args.deny_assumed {
            return Err(CliError::InvalidArgument(
                "--deny-assumed requires --lockfile <flow-verdicts.lock>: without a lockfile there are no \
                 assumptions to check, so the policy cannot be enforced"
                    .to_owned(),
            ));
        }
        return Ok(());
    };
    #[cfg(feature = "legacy-kore-k")]
    {
        let lock = Lockfile::load(lock_path)?;
        let _digests = lock.referenced_digests()?;
        if args.deny_assumed && lock.has_reachable_assumptions() {
            let (assumed, underspec) = aggregate_lock_assumptions(&lock);
            return Err(CliError::PolicyViolation(format!(
                "--deny-assumed rejected lockfile `{}` ({assumed} assumed-total, {underspec} underspecified)",
                lock_path.display()
            )));
        }
        Ok(())
    }
    #[cfg(not(feature = "legacy-kore-k"))]
    {
        Err(CliError::InvalidArgument(format!(
            "`--lockfile {}` requires building kayo-cli with `--features legacy-kore-k`",
            lock_path.display()
        )))
    }
}

fn is_direct_kayo_check_target(path: &Path, fast: bool) -> bool {
    if is_kayo_source(path) || path.file_name().is_some_and(|n| n == "kayo.toml") {
        return true;
    }
    if path.is_dir() && path.join("kayo.toml").is_file() {
        let has_manifest = path.join("hillclimb.toml").is_file() || path.join("FLOW.toml").is_file();
        return fast || !has_manifest;
    }
    false
}

fn run_check(args: &CheckArgs, json_output: bool) -> Result<(bool, String), CliError> {
    if is_direct_kayo_check_target(&args.manifest, args.fast) {
        let unsupported = args.manifest_only_flags();
        if !unsupported.is_empty() {
            return Err(CliError::InvalidArgument(format!(
                "flag(s) {} apply only to manifest checks and are not supported for direct `.kayo`/`kayo.toml` checks (`{}`)",
                unsupported.join(", "),
                args.manifest.display()
            )));
        }
        return run_dsl_check(&args.manifest, args.fast, json_output);
    }
    if args.fast {
        return Err(CliError::InvalidArgument(format!(
            "`--fast` applies only to direct `.kayo` files or `kayo.toml` projects (`{}`)",
            args.manifest.display()
        )));
    }
    let resolved_manifest = resolve_hillclimb_manifest(&args.manifest);
    if resolved_manifest != args.manifest {
        let mut resolved_args = args.clone();
        resolved_args.manifest = resolved_manifest;
        return run_check(&resolved_args, json_output);
    }
    enforce_check_lockfile_policy(args)?;
    match classify_check_manifest(&args.manifest)? {
        CheckManifestKind::KayoFlow => run_kayo_flow_check(args, json_output),
        CheckManifestKind::KFlow => run_flow_check(args, json_output),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CheckManifestKind {
    KayoFlow,
    KFlow,
}

fn classify_check_manifest(manifest_path: &Path) -> Result<CheckManifestKind, CliError> {
    let not_a_manifest = || {
        CliError::InvalidArgument(format!(
            "`{}` is not a FLOW manifest: expected a `[spec]` table naming a `.kayo` or K entry",
            manifest_path.display()
        ))
    };
    let table = load_manifest_toml(manifest_path)?.ok_or_else(not_a_manifest)?;
    if has_kayo_spec_entry(&table) {
        Ok(CheckManifestKind::KayoFlow)
    } else if table.get("spec").is_some_and(toml::Value::is_table) {
        Ok(CheckManifestKind::KFlow)
    } else {
        Err(not_a_manifest())
    }
}

#[cfg(feature = "legacy-kore-k")]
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

fn duration_millis_u64(duration: Duration) -> u64 {
    u64::try_from(duration.as_millis()).unwrap_or(u64::MAX)
}

fn duration_micros_u64(duration: Duration) -> u64 {
    u64::try_from(duration.as_micros()).unwrap_or(u64::MAX)
}

#[cfg(feature = "legacy-kore-k")]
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
    use std::path::{Path, PathBuf};
    use std::time::Duration;

    use clap::Parser;
    #[cfg(feature = "legacy-kore-k")]
    use kayo_check::{CasStore, Lockfile, MutationCatalog, ReachableAssumptions};
    use kayo_hooks::EntryIndex;
    #[cfg(feature = "legacy-kore-k")]
    use kayo_k_frontend::bundle::{BundleWriteOptions, CompiledBundle};
    use kayo_kore::{parse_definition, parse_pattern};
    use kayo_symbolic::StopReason;
    use tempfile::tempdir;

    #[cfg(feature = "legacy-kore-k")]
    use super::select_check_mutations;
    use super::{
        BuildCommand, CacheBypass, CheckArgs, CheckManifestKind, Cli, CliError, Command,
        InternalCommand, KoreAction, KoreArgs, ProveCommand, RunArgs, SearchModeArg, ServeCommand,
        classify_check_manifest, dispatch, dispatch_build, dispatch_kore,
        enforce_check_lockfile_policy, lsp_cmd, native_run_is_clean, parse_human_duration,
        parse_wasm_hook_spec, resolve_check_cache, run_check, run_command, run_dsl_check,
        run_dsl_mutations, run_symbolic, select_kayo_mutations,
    };

    fn run_kore(args: &KoreArgs, json_output: bool) -> Result<String, CliError> {
        dispatch_kore(args, json_output).map(|(_, rendered)| rendered)
    }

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
    fn check_and_symbolic_subcommands_parse_shared_flags() {
        let check_cli = Cli::try_parse_from([
            "kayo",
            "check",
            "FLOW.toml",
            "--cache-dir",
            "/tmp/cas",
            "--lockfile",
            "flow-verdicts.lock",
            "--deny-assumed",
        ])
        .expect("parse kayo check --deny-assumed");
        match check_cli.command {
            Command::Check(args) => {
                assert_eq!(args.manifest, PathBuf::from("FLOW.toml"));
                assert_eq!(args.cache_dir, Some(PathBuf::from("/tmp/cas")));
                assert_eq!(args.lockfile, Some(PathBuf::from("flow-verdicts.lock")));
                assert!(args.deny_assumed);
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
                assert_eq!(args.search, Some(SearchModeArg::FinalStates));
                assert_eq!(args.timeout, Some(Duration::from_millis(500)));
                assert_eq!(args.max_steps, Some(50));
            }
            other => panic!("expected Command::Run, got {other:?}"),
        }

    }

    fn parse_check_args(extra: &[&str]) -> CheckArgs {
        let mut argv = vec!["kayo", "check", "FLOW.toml"];
        argv.extend_from_slice(extra);
        match Cli::try_parse_from(argv).expect("parse kayo check").command {
            Command::Check(check_args) => *check_args,
            other => panic!("expected Command::Check, got {other:?}"),
        }
    }

    #[test]
    fn resolve_check_cache_decision_table() {
        let hex = "a".repeat(64);
        let user = Some(PathBuf::from("/tmp/kayo-test-user/.cache/kayo/cas"));

        let no_cache = parse_check_args(&["--no-cache"]);
        assert!(no_cache.no_cache);
        let status = resolve_check_cache(&no_cache, user.clone(), Some(&hex));
        assert_eq!(status.dir, None);
        assert_eq!(status.bypass, Some(CacheBypass::NoCacheFlag));

        let default_args = parse_check_args(&[]);
        let status = resolve_check_cache(&default_args, user.clone(), None);
        assert_eq!(status.dir, None);
        assert_eq!(status.bypass, Some(CacheBypass::EphemeralToolchain));

        let status = resolve_check_cache(&default_args, None, Some(&hex));
        assert_eq!(status.dir, None);
        assert_eq!(status.bypass, Some(CacheBypass::NoUserCacheDir));

        let status = resolve_check_cache(&default_args, user.clone(), Some(&hex));
        assert_eq!(status.dir, user);
        assert_eq!(status.bypass, None);

        let explicit = parse_check_args(&["--cache-dir", "/tmp/cas"]);
        let status = resolve_check_cache(&explicit, None, Some(&hex));
        assert_eq!(status.dir, Some(PathBuf::from("/tmp/cas")));
        assert_eq!(status.bypass, None);

        assert!(
            Cli::try_parse_from(["kayo", "check", "FLOW.toml", "--no-cache", "--cache-dir", "x"])
                .is_err(),
            "--no-cache conflicts with --cache-dir"
        );
    }

    #[test]
    fn no_cache_hands_consumers_an_explicit_disabled_mode() {
        let hex = "a".repeat(64);
        let user_path = PathBuf::from("/tmp/kayo-test-user/.cache/kayo/cas");
        let user = Some(user_path.clone());
        let no_cache = parse_check_args(&["--no-cache"]);
        assert_eq!(
            resolve_check_cache(&no_cache, user.clone(), Some(&hex)).mode(),
            kayo_cas_core::fs::CacheMode::Disabled
        );
        let default_args = parse_check_args(&[]);
        assert_eq!(
            resolve_check_cache(&default_args, None, Some(&hex)).mode(),
            kayo_cas_core::fs::CacheMode::Disabled
        );
        assert_eq!(
            resolve_check_cache(&default_args, user.clone(), None).mode(),
            kayo_cas_core::fs::CacheMode::Disabled
        );
        assert_eq!(
            resolve_check_cache(&default_args, user, Some(&hex)).mode(),
            kayo_cas_core::fs::CacheMode::Dir(user_path)
        );
    }

    #[test]
    fn deny_assumed_without_a_lockfile_is_rejected() {
        let args = parse_check_args(&["--deny-assumed"]);
        assert!(args.deny_assumed && args.lockfile.is_none());
        assert!(matches!(
            enforce_check_lockfile_policy(&args),
            Err(CliError::InvalidArgument(msg)) if msg.contains("--lockfile")
        ));
        assert!(enforce_check_lockfile_policy(&parse_check_args(&[])).is_ok());
    }

    #[test]
    fn direct_kayo_check_refuses_manifest_only_flags() {
        let dir = tempdir().expect("create tempdir");
        let spec = dir.path().join("case.kayo");
        fs::write(&spec, "test t { 1 }\n").expect("write case");
        let Command::Check(args) = Cli::try_parse_from([
            "kayo",
            "check",
            spec.to_str().expect("utf8"),
            "--oracle",
            "oracle-cmd",
        ])
        .expect("parse check")
        .command
        else {
            panic!("expected Command::Check");
        };
        assert!(matches!(
            run_check(&args, false),
            Err(CliError::InvalidArgument(msg)) if msg.contains("--oracle")
        ));
    }

    #[test]
    fn end_to_end_kore_tools_execute_cleanly() {
        let dir = tempdir().expect("create tempdir");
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

    #[cfg(feature = "legacy-kore-k")]
    #[test]
    fn end_to_end_check_deny_assumed_rejects_lockfile() {
        let dir = tempdir().expect("create tempdir");
        let cas_dir = dir.path().join("cas");
        let _cas = CasStore::open(&cas_dir).expect("open cas");

        let manifest_path = dir.path().join("FLOW.toml");
        fs::write(&manifest_path, "").expect("write empty manifest");
        let lock_path = dir.path().join(kayo_check::DEFAULT_LOCKFILE);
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
                fast: false,
                cache_dir: Some(cas_dir),
                no_cache: false,
                lockfile: Some(lock_path),
                mutations: None,
                resolve_only: false,
                parse: false,
                profile: None,
                mutation_filter: None,
                mutation_ids: None,
                mutation_limit: None,
                workers: None,
                reserve_ram_gib: None,
                max_polls: None,
                work_factor: None,
                hints: None,
                full: false,
                report_html: None,
                deny_assumed: true,
                legs: None,
                oracle: None,
            },
            true,
        );
        assert!(matches!(denied, Err(CliError::PolicyViolation(_))));
    }

    #[test]
    fn check_manifest_classifier_surfaces_toml_parse_errors() {
        let dir = tempdir().expect("create tempdir");
        let malformed = dir.path().join("hillclimb.toml");
        fs::write(&malformed, "[spec]\nentry = \"spec.kayo\nlegs = [\"core-eval\"]\n")
            .expect("write malformed manifest");

        let err = classify_check_manifest(&malformed).expect_err("malformed TOML must surface");
        assert!(matches!(err, CliError::Lang(_)), "{err}");
        let rendered = err.to_string();
        assert!(rendered.contains("TOML parse error at line 2"), "{rendered}");
        assert!(rendered.contains("column"), "{rendered}");
        assert!(!rendered.contains("expected a `[spec]` table"), "{rendered}");

        let manifest_arg = malformed.to_str().expect("utf-8 tempdir");
        let Command::Check(args) = Cli::try_parse_from(["kayo", "check", manifest_arg])
            .expect("parse kayo check")
            .command
        else {
            panic!("expected Command::Check");
        };
        let err = run_check(&args, false).expect_err("kayo check must surface the TOML error");
        assert!(err.to_string().contains("TOML parse error at line 2"), "{err}");

        let kayo_flow = dir.path().join("FLOW.toml");
        fs::write(&kayo_flow, "[spec]\nentry = \"spec.kayo\"\n").expect("write manifest");
        assert_eq!(
            classify_check_manifest(&kayo_flow).expect("valid manifest"),
            CheckManifestKind::KayoFlow
        );
        let k_flow = dir.path().join("k-flow.toml");
        fs::write(&k_flow, "[spec]\nentry = \"main.k\"\n").expect("write manifest");
        assert_eq!(
            classify_check_manifest(&k_flow).expect("valid manifest"),
            CheckManifestKind::KFlow
        );
        let no_spec = dir.path().join("no-spec.toml");
        fs::write(&no_spec, "[package]\nname = \"x\"\n").expect("write manifest");
        let err = classify_check_manifest(&no_spec).expect_err("no [spec] table");
        assert!(err.to_string().contains("expected a `[spec]` table"), "{err}");
    }

    #[test]
    fn end_to_end_native_run_executes_kore_definition() {
        let dir = tempdir().expect("create tempdir");
        let kore_file = dir.path().join("native.kore");
        fs::write(&kore_file, EXECUTABLE_KORE).expect("write native.kore");

        let expected_two = parse_pattern(r#"done{}(\dv{SortInt{}}("2"))"#)
            .expect("parse done(2)")
            .to_kore_string();
        let expected_three = parse_pattern(r#"done{}(\dv{SortInt{}}("3"))"#)
            .expect("parse done(3)")
            .to_kore_string();

        // 1. Inline KORE pattern in single-path mode with coverage enabled (JSON output).
        let (clean, json_out) = run_symbolic(
            &RunArgs {
                bundle: kore_file.clone(),
                module: Some("MAIN".to_owned()),
                pattern: Some(r#"st{}(\dv{SortInt{}}("0"))"#.to_owned()),
                search: Some(SearchModeArg::SinglePath),
                max_steps: Some(10),
                max_polls: Some(10_000),
                timeout: None,
                coverage: true,
                wasm_hooks: Vec::new(),
                ..RunArgs::default()
            },
            true,
        )
        .expect("inline native run succeeds");
        assert!(clean, "a finished native run exits zero");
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
        let (clean, text_out) = run_symbolic(
            &RunArgs {
                bundle: kore_file,
                module: Some("MAIN".to_owned()),
                pattern: Some(pattern_file.display().to_string()),
                search: Some(SearchModeArg::FinalStates),
                max_steps: Some(10),
                max_polls: Some(10_000),
                timeout: None,
                coverage: false,
                wasm_hooks: Vec::new(),
                ..RunArgs::default()
            },
            false,
        )
        .expect("file-based final-states native run succeeds");
        assert!(clean, "a finished native search exits zero");
        assert!(text_out.contains("stop_reason: Finished"));
        assert!(text_out.contains(&expected_two));
        assert!(text_out.contains(&expected_three));
    }

    #[cfg(feature = "legacy-kore-k")]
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
        let (clean, text_out) = run_symbolic(
            &RunArgs {
                bundle: bundle_dir,
                module: None,
                pattern: Some(r#"st{}(\dv{SortInt{}}("0"))"#.to_owned()),
                search: Some(SearchModeArg::SinglePath),
                max_steps: Some(10),
                max_polls: Some(10_000),
                timeout: None,
                coverage: false,
                wasm_hooks: Vec::new(),
                ..RunArgs::default()
            },
            false,
        )
        .expect("compiled bundle native run succeeds");
        assert!(clean);
        assert!(text_out.contains("stop_reason: Finished"));
    }

    #[test]
    fn native_run_exits_nonzero_unless_it_finishes_with_a_result() {
        let dir = tempdir().expect("create tempdir");
        let kore_file = dir.path().join("native.kore");
        fs::write(&kore_file, EXECUTABLE_KORE).expect("write native.kore");

        let cli = Cli::try_parse_from([
            "kayo",
            "--json",
            "run",
            kore_file.to_str().expect("utf-8 tempdir"),
            "--module",
            "MAIN",
            "--pattern",
            r#"st{}(\dv{SortInt{}}("0"))"#,
            "--max-steps",
            "1",
        ])
        .expect("parse kayo run");
        let Command::Run(args) = &cli.command else {
            panic!("expected Command::Run");
        };
        let (clean, out) = run_command(args, true).expect("budget-limited run still reports");
        let parsed: serde_json::Value = serde_json::from_str(&out).expect("parse run JSON");
        assert_eq!(parsed["stop_reason"], "StepLimit", "{out}");
        assert!(!clean, "a step-limited native run must exit non-zero");
        assert!(!dispatch(&cli).expect("dispatch kayo run"), "dispatch maps it to failure");

        let load_only = RunArgs {
            bundle: kore_file,
            module: Some("MAIN".to_owned()),
            ..RunArgs::default()
        };
        let (clean, _) = run_command(&load_only, false).expect("bundle load succeeds");
        assert!(clean, "loading a bundle without a pattern exits zero");

        assert!(native_run_is_clean(None, 0));
        assert!(native_run_is_clean(Some(StopReason::Finished), 1));
        assert!(!native_run_is_clean(Some(StopReason::Finished), 0));
        for reason in [
            StopReason::StepLimit,
            StopReason::PollLimit,
            StopReason::DeadlineExceeded,
            StopReason::OpenReading,
            StopReason::HostRefused,
            StopReason::MemoryLimit,
            StopReason::Incomplete,
        ] {
            assert!(!native_run_is_clean(Some(reason), 1), "{reason:?} must exit non-zero");
        }
    }

    #[test]
    fn kayo_run_rejects_kore_only_flags_on_kayo_spec_targets() {
        let dir = tempdir().expect("create tempdir");
        let spec = dir.path().join("smoke.kayo");
        fs::write(&spec, "fn add1(x: Int) -> Int { x + 1 }\ntest t { add1(2) }\n")
            .expect("write spec");
        let spec_arg = spec.to_str().expect("utf-8 tempdir");
        let parse_run = |extra: &[&str]| {
            let argv = ["kayo", "run", spec_arg].into_iter().chain(extra.iter().copied());
            match Cli::try_parse_from(argv).expect("parse kayo run").command {
                Command::Run(run_args) => run_args,
                other => panic!("expected Command::Run, got {other:?}"),
            }
        };

        let flagged = parse_run(&[
            "--pattern",
            "x",
            "--search",
            "single-path",
            "--timeout",
            "1s",
            "--coverage",
        ]);
        assert_eq!(
            flagged.kore_only_flags(),
            vec!["--pattern", "--search", "--timeout", "--coverage"]
        );
        let err = run_command(&flagged, false).expect_err("KORE-only flags must be rejected");
        assert!(matches!(err, CliError::InvalidArgument(_)), "{err}");
        let message = err.to_string();
        for flag in ["--pattern", "--search", "--timeout", "--coverage"] {
            assert!(message.contains(flag), "{message}");
        }
        assert!(!message.contains("--max-steps"), "{message}");

        for extra in [
            &["--module", "M"][..],
            &["--max-steps", "5"],
            &["--max-polls", "5"],
            &["--wasm-hook", "H=hook.wasm"],
        ] {
            let args = parse_run(extra);
            let err = run_command(&args, false).expect_err("KORE-only flag must be rejected");
            assert!(err.to_string().contains(extra[0]), "{err}");
        }

        let (clean, _) = run_command(&parse_run(&[]), false).expect("plain Kayo run succeeds");
        assert!(clean);
    }

    #[test]
    fn kayo_run_trace_out_emits_replayable_ktrc_and_itf() {
        use kayo_lang_verify::lang::itf_replay::replay_itf_trace;
        use kayo_lang_verify::lang::kayotrc::{KayotrcReader, verify_ktrc_replay};
        use kayo_lang_verify::lang::trace_engine::TraceEngine;

        let dir = tempdir().expect("create tempdir");
        let spec = dir.path().join("counter.kayo");
        fs::write(
            &spec,
            "machine Counter {\n\
                 tapes { x: U8, }\n\
                 states { Idle, Busy, }\n\
                 rule add(k: U8): Idle -> Busy { x: v => v + k, }\n\
                 rule done: Busy -> Idle { x: v => v, }\n\
             }\n\
             test run_counter { Counter::init({ x: 1 }).add(4).resume() }\n",
        )
        .expect("write counter.kayo");

        let ktrc_path = dir.path().join("out/counter.ktrc");
        let itf_path = dir.path().join("out/counter.itf.json");

        let cli_ktrc = Cli::try_parse_from([
            "kayo",
            "run",
            spec.to_str().expect("spec"),
            "--trace-out",
            ktrc_path.to_str().expect("ktrc"),
            "--json",
        ])
        .expect("parse kayo run --trace-out ktrc");
        let Command::Run(run_ktrc) = cli_ktrc.command else {
            panic!("expected Command::Run");
        };
        let (clean, rendered) = run_command(&run_ktrc, cli_ktrc.json).expect("run --trace-out ktrc");
        assert!(clean, "{rendered}");
        let v: serde_json::Value = serde_json::from_str(&rendered).expect("valid json");
        assert_eq!(v["trace_out"], ktrc_path.display().to_string());

        let mut engine = TraceEngine::open(&ktrc_path).expect("TraceEngine::open");
        assert_eq!(engine.source_kind(), "ktrc");
        assert_eq!(engine.recorded_machine().as_deref(), Some("Counter"));
        assert_eq!(engine.total_steps(), 3);
        let step2 = engine.read_step(2).expect("step 2");
        assert_eq!(step2.rule, "done");
        assert_eq!(step2.state_vars["x"], serde_json::json!({ "#bigint": "5" }));

        let core = super::elaborate_project_or_path(&spec).expect("elaborate");
        let mut reader = KayotrcReader::open(&ktrc_path).expect("open ktrc");
        verify_ktrc_replay(&mut reader, &core, &super::BTreeMap::new(), None)
            .expect("kayo run --trace-out .ktrc must replay cleanly");

        let cli_itf = Cli::try_parse_from([
            "kayo",
            "run",
            spec.to_str().expect("spec"),
            "--trace-out",
            itf_path.to_str().expect("itf"),
            "--json",
        ])
        .expect("parse kayo run --trace-out itf");
        let Command::Run(run_itf) = cli_itf.command else {
            panic!("expected Command::Run");
        };
        let (clean_itf, _) = run_command(&run_itf, cli_itf.json).expect("run --trace-out itf");
        assert!(clean_itf);
        let parsed_itf: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&itf_path).expect("read itf"))
                .expect("parse itf");
        assert_eq!(parsed_itf["#meta"]["format"], "ITF");
        assert_eq!(parsed_itf["states"].as_array().map(Vec::len), Some(3));
        replay_itf_trace(&core, &parsed_itf, None).expect("kayo run --trace-out .itf.json must replay");
    }

    fn parse_tape_run(target: &Path, extra: &[&str]) -> Result<RunArgs, clap::Error> {
        let base = ["kayo", "run", target.to_str().expect("utf-8 tempdir")];
        let cli = Cli::try_parse_from(base.into_iter().chain(extra.iter().copied()))?;
        match cli.command {
            Command::Run(args) => Ok(*args),
            other => panic!("expected Command::Run, got {other:?}"),
        }
    }

    #[test]
    fn run_tape_flags_need_a_project_with_a_compiled_hook() {
        let dir = tempdir().expect("create tempdir");
        let spec = dir.path().join("main.kayo");
        fs::write(&spec, "test t { 1 }\n").expect("write spec");
        fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"plain\"\nentry = \"main.kayo\"\n",
        )
        .expect("write project");
        let conflict = ["--record-tape", "a", "--replay-tape", "b"];
        assert!(parse_tape_run(dir.path(), &conflict).is_err());
        assert!(parse_tape_run(dir.path(), &["--rerun-hook", "H"]).is_err());
        for flags in [
            &["--record-tape", "tapes"][..],
            &["--replay-tape", "tapes"],
            &["--rerun-hook", "H", "H.0.kayocall"],
        ] {
            for (target, text) in [
                (Path::new("build/bundle"), "need a `kayo.toml` project"),
                (&spec, "need a `kayo.toml` project"),
                (dir.path(), "no `[hooks]` entry"),
            ] {
                let args = parse_tape_run(target, flags).expect("parse");
                let err = run_command(&args, false).expect_err("rejected").to_string();
                assert!(err.contains(text), "{err}");
            }
        }
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn run_records_replays_and_reruns_hook_calls() {
        let dir = tempdir().expect("create tempdir");
        let write = |name: &str, bytes: &[u8]| {
            fs::write(dir.path().join(name), bytes).expect("write project file");
        };
        write(
            "kayo.toml",
            b"[package]\nname = \"sensor\"\nentry = \"main.kayo\"\n\n[hooks.Sensor]\nwasm = \"sensor.wasm\"\n",
        );
        let effect = "effect Sensor { fn read(n: Int) -> Int; fn crash(n: Int) -> Int; }\n";
        write(
            "main.kayo",
            format!("{effect}test t {{ Sensor::read(1) }}\n").as_bytes(),
        );
        write("sensor.wasm", &sensor_wasm());
        let tapes = dir.path().join("tapes");
        let tapes = tapes.to_str().expect("utf-8 tempdir");
        let run = |flags: &[&str], json: bool| {
            run_command(&parse_tape_run(dir.path(), flags).expect("parse"), json)
        };
        let (clean, out) = run(&["--record-tape", tapes], true).expect("record");
        assert!(clean && out.contains("int(42)"), "{out}");
        assert!(Path::new(tapes).join("Sensor.kayotape").is_file());
        let (clean, out) = run(&["--replay-tape", tapes], false).expect("replay");
        assert!(clean && out.contains("int(42)"), "{out}");

        write(
            "main.kayo",
            format!("{effect}test t {{ Sensor::read(2) }}\n").as_bytes(),
        );
        let err = run(&["--replay-tape", tapes], false).expect_err("different call");
        assert!(matches!(err, CliError::PolicyViolation(_)), "{err}");

        write(
            "main.kayo",
            format!("{effect}test t {{ Sensor::crash(3) }}\n").as_bytes(),
        );
        let (clean, out) = run(&["--record-tape", tapes], false).expect("record");
        assert!(!clean, "a refused test is not clean: {out}");
        let repro = Path::new(tapes).join("Sensor.0.kayocall");
        let repro = repro.to_str().expect("utf-8 tempdir");
        let (clean, out) = run(&["--rerun-hook", "Sensor", repro], false).expect("rerun");
        assert!(clean && out.contains("reproduces"), "{out}");
        assert!(run(&["--rerun-hook", "Missing", repro], false).is_err());
    }

    /// Core-module guest: entry 0 answers `Int(42)` and entry 1 traps.
    #[cfg(feature = "wasm-hooks")]
    fn sensor_wasm() -> Vec<u8> {
        let sections: [(u8, &[u8]); 7] = [
            (
                1,
                &[
                    2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7e,
                ],
            ),
            (3, &[2, 0, 1]),
            (5, &[1, 0, 1]),
            (6, &[1, 0x7f, 1, 0x41, 0x80, 0x08, 0x0b]),
            (
                7,
                b"\x03\x06memory\x02\x00\x0akayo_alloc\x00\x00\x0ekayo_hook_call\x00\x01",
            ),
            (
                10,
                &[
                    2, 15, 1, 1, 0x7f, 0x23, 0, 0x22, 1, 0x20, 0, 0x6a, 0x24, 0, 0x20, 1, 0x0b, 18,
                    0, 0x20, 0, 0x41, 1, 0x46, 0x04, 0x40, 0x00, 0x0b, 0x42, 0x89, 0x80, 0x80,
                    0x80, 0x80, 0x08, 0x0b,
                ],
            ),
            (
                11,
                &[
                    1, 0, 0x41, 0xc0, 0, 0x0b, 9, 1, 1, 1, 2, 0, 0, 0, b'4', b'2',
                ],
            ),
        ];
        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        for (id, body) in sections {
            wasm.push(id);
            wasm.push(u8::try_from(body.len()).expect("short section"));
            wasm.extend(body);
        }
        wasm
    }

    #[test]
    fn prove_laws_check_law_parses_cleanly() {
        let Command::Prove(ProveCommand::Laws { target, check_law }) = Cli::try_parse_from([
            "kayo",
            "prove",
            "laws",
            "hillclimb.toml",
            "--check-law",
            "law.kayo",
        ])
        .expect("parse prove laws --check-law")
        .command
        else {
            panic!("expected Command::Prove(Laws)");
        };
        assert_eq!(target, PathBuf::from("hillclimb.toml"));
        assert_eq!(check_law.as_deref(), Some(Path::new("law.kayo")));
        assert!(
            Cli::try_parse_from([
                "kayo",
                "hillclimb",
                "--check-law",
                "law.kayo",
                "hillclimb.toml",
            ])
            .is_err(),
            "legacy hillclimb --check-law must not parse"
        );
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
        let kore_file = dir.path().join("hook.kore");
        fs::write(&kore_file, kore).expect("write hook.kore");

        let wasm_path = dir.path().join("oracle.wasm");
        fs::write(&wasm_path, build_cli_test_oracle_wasm()).expect("write oracle.wasm");

        let run_args = RunArgs {
            bundle: kore_file,
            module: Some("CLI-WASM-HOOK".to_owned()),
            pattern: Some(r#"wasmOracle{}(\dv{SortInt{}}("1"))"#.to_owned()),
            search: Some(SearchModeArg::SinglePath),
            max_steps: Some(0),
            max_polls: Some(1_000),
            timeout: None,
            coverage: false,
            wasm_hooks: vec![format!("WASM.oracle={}:0", wasm_path.display())],
            ..RunArgs::default()
        };

        let result = run_symbolic(&run_args, true);
        #[cfg(feature = "wasm-hooks")]
        {
            let (_, json_out) = result.expect("wasm-hook run succeeds when feature enabled");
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

    #[test]
    fn dsl_check_reports_clean_and_overlapping_kayo_specs() {
        let parsed = Cli::try_parse_from(["kayo", "--json", "check", "sample.kayo"])
            .expect("parse kayo check");
        assert!(parsed.json);
        match parsed.command {
            Command::Check(args) => {
                assert_eq!(args.manifest, PathBuf::from("sample.kayo"));
                assert!(!args.fast);
            }
            other => panic!("expected Command::Check, got {other:?}"),
        }

        let dir = tempdir().expect("create tempdir");
        let clean_file = dir.path().join("clean.kayo");
        fs::write(&clean_file, SAMPLE_KAYO_CLEAN).expect("write clean.kayo");

        let (is_clean, clean_json) =
            run_dsl_check(&clean_file, false, true).expect("check clean succeeds");
        assert!(is_clean);
        let report: serde_json::Value =
            serde_json::from_str(&clean_json).expect("parse check JSON");
        assert_eq!(report["schema"], "kayo-check/1");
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

        let (text_clean, clean_text) =
            run_dsl_check(&clean_file, false, false).expect("check text succeeds");
        assert!(text_clean);
        assert!(clean_text.contains("module KAYO-SPEC): ok"));
        assert!(clean_text.contains("KORE sentences)"));
        assert!(!clean_text.contains("kore_digest:"));

        let core = kayo_dsl::lang::elaborate_spec(SAMPLE_KAYO_CLEAN).expect("sample elaborates");
        let definition = kayo_dsl::lang::backend::symbolic::emit_validated_kore_definition(
            &core,
            kayo_dsl::lang::backend::symbolic::KoreProfile::Default,
        )
        .expect("sample emits");
        assert_eq!(
            report["kore_digest"].as_str(),
            Some(kayo_kore::digest_definition(&definition).to_string().as_str())
        );
        assert_eq!(
            report["sentence_count"].as_u64(),
            u64::try_from(definition.modules.iter().map(|m| m.sentences.len()).sum::<usize>()).ok()
        );

        let overlap_file = dir.path().join("overlap.kayo");
        fs::write(&overlap_file, SAMPLE_KAYO_OVERLAP).expect("write overlap.kayo");
        let (ov_clean, ov_json) =
            run_dsl_check(&overlap_file, false, true).expect("check overlap reports diagnostics");
        assert!(!ov_clean);
        let ov_report: serde_json::Value =
            serde_json::from_str(&ov_json).expect("parse overlap JSON");
        assert_eq!(ov_report["clean"], false);
        assert_eq!(
            ov_report["unresolved_overlaps"].as_array().map(Vec::len),
            Some(1)
        );

        let (ov_text_clean, ov_text) =
            run_dsl_check(&overlap_file, false, false).expect("check overlap text succeeds");
        assert!(!ov_text_clean);
        assert!(ov_text.contains("overlap:"));
    }

    #[test]
    fn dsl_check_fast_omits_kore_digest_and_sentences() {
        let parsed = Cli::try_parse_from(["kayo", "check", "--fast", "sample.kayo"])
            .expect("parse --fast");
        match parsed.command {
            Command::Check(args) => assert!(args.fast),
            other => panic!("expected Check, got {other:?}"),
        }
        let dir = tempdir().expect("create tempdir");
        let clean_file = dir.path().join("clean.kayo");
        fs::write(&clean_file, SAMPLE_KAYO_CLEAN).expect("write clean.kayo");
        let (fast_clean, fast_json) =
            run_dsl_check(&clean_file, true, true).expect("check --fast succeeds");
        assert!(fast_clean);
        let fast_report: serde_json::Value =
            serde_json::from_str(&fast_json).expect("parse fast JSON");
        assert_eq!(fast_report["schema"], "kayo-check/1");
        assert_eq!(fast_report["clean"], true);
        assert!(fast_report.get("kore_digest").is_none());
        assert!(fast_report.get("sentence_count").is_none());
    }

    #[test]
    fn dsl_mutations_enumerates_core_ir_mutations_with_timing() {
        let parsed = Cli::try_parse_from(["kayo", "internal", "mutations", "sample.kayo"])
            .expect("parse kayo internal mutations");
        match parsed.command {
            Command::Internal(InternalCommand::Mutations { file }) => {
                assert_eq!(file, PathBuf::from("sample.kayo"));
            }
            other => panic!("expected Command::Internal(Mutations), got {other:?}"),
        }

        let dir = tempdir().expect("create tempdir");
        let kayo_file = dir.path().join("sample.kayo");
        fs::write(&kayo_file, SAMPLE_KAYO_CLEAN).expect("write sample.kayo");

        let (ok, json_out) =
            run_dsl_mutations(&kayo_file, true).expect("internal mutations JSON succeeds");
        assert!(ok);
        let report: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse mutations JSON");
        assert_eq!(report["schema"], "kayo-internal-mutations/1");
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

        let (text_ok, text_out) =
            run_dsl_mutations(&kayo_file, false).expect("internal mutations text succeeds");
        assert!(text_ok);
        assert!(text_out.contains("dsl mutations"));
        assert!(text_out.contains("generate:"));
    }

    #[test]
    fn dsl_emit_compiles_standalone_kayo_spec_across_all_three_backends() {
        let parsed = Cli::try_parse_from([
            "kayo",
            "--json",
            "build",
            "emit",
            "spec.kayo",
            "--out-dir",
            "/tmp/out",
            "--mutants",
            "4",
        ])
        .expect("parse kayo build emit");
        assert!(parsed.json);
        match parsed.command {
            Command::Build(BuildCommand::Emit {
                file,
                out_dir,
                mutants,
            }) => {
                assert_eq!(file, PathBuf::from("spec.kayo"));
                assert_eq!(out_dir, Some(PathBuf::from("/tmp/out")));
                assert_eq!(mutants, 4);
            }
            other => panic!("expected Command::Build(Emit), got {other:?}"),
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

        let (clean, json_out) = dispatch_build(
            &BuildCommand::Emit {
                file: spec_file.clone(),
                out_dir: Some(out_dir.clone()),
                mutants: 4,
            },
            true,
        )
        .expect("build emit JSON succeeds");
        assert!(clean, "guard-disjoint rules must report clean");
        let report: serde_json::Value =
            serde_json::from_str(&json_out).expect("parse build emit JSON");
        assert_eq!(report["schema"], "kayo-build-emit/1");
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

        let (text_clean, text_out) = dispatch_build(
            &BuildCommand::Emit {
                file: spec_file,
                out_dir: None,
                mutants: 0,
            },
            false,
        )
        .expect("build emit text succeeds");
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
        let (clean, msg) = dispatch_build(
            &BuildCommand::Wit {
                target: dir.path().to_path_buf(),
                out: Some(wit_out.clone()),
            },
            false,
        )
        .expect("build wit succeeds");
        assert!(clean);
        assert!(msg.contains("wrote "));
        let wit_src = fs::read_to_string(&wit_out).expect("read generated wit");
        assert!(wit_src.contains("package kayo:demo-hooks@0.1.0;"));
        assert!(wit_src.contains("hash-bytes: func(data: list<u8>) -> u256;"));

        let (run_clean, run_out) = run_command(
            &RunArgs {
                bundle: dir.path().to_path_buf(),
                legs: Some("core-eval,native,symbolic".to_owned()),
                ..RunArgs::default()
            },
            false,
        )
        .expect("run --legs succeeds");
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
                assert_eq!(args.reserve_ram_gib, Some(24));
                #[cfg(feature = "legacy-kore-k")]
                assert_eq!(args.effective_reserve_ram_gib(), 24);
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

    #[cfg(feature = "legacy-kore-k")]
    #[test]
    fn narrowed_mutation_selection_is_recorded_and_never_green() {
        let catalog: MutationCatalog = toml::from_str(
            r#"
[[mutation]]
id = "m1"
misunderstanding = "alpha"
[[mutation]]
id = "m2"
misunderstanding = "beta"
[[mutation]]
id = "m3"
misunderstanding = "alpha again"
"#,
        )
        .expect("catalog");
        let select = |extra: &[&str]| {
            let parsed = Cli::try_parse_from(
                ["kayo", "check", "FLOW.toml"]
                    .into_iter()
                    .chain(extra.iter().copied()),
            )
            .expect("parse kayo check");
            let Command::Check(args) = parsed.command else {
                panic!("expected Command::Check");
            };
            select_check_mutations(&catalog, &args).expect("select").2
        };

        let full = select(&[]);
        assert!(!full.is_narrowed());
        assert!(full.render_line().is_none());
        assert_eq!(select(&["--mutation-limit", "3"]), full);

        let narrowed = select(&["--mutation-filter", "alpha", "--mutation-limit", "1"]);
        assert_eq!((narrowed.catalog_total, narrowed.selected), (3, 1));
        assert_eq!(narrowed.narrowed_by, ["--mutation-filter", "--mutation-limit"]);
        assert!(narrowed.is_narrowed());
        assert!(
            narrowed
                .render_line()
                .is_some_and(|line| line.contains("PARTIAL, 1/3"))
        );
        assert_eq!(select(&["--mutation-ids", "m2"]).narrowed_by, ["--mutation-ids"]);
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

        #[cfg(feature = "legacy-kore-k")]
        {
            let end_json = run_kore(
                &KoreArgs {
                    action: KoreAction::EndShape {
                        input: r#"Lblrefused{}(\dv{SortString{}}("example:ill-sorted"))"#
                            .to_owned(),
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
            let b_val: serde_json::Value =
                serde_json::from_str(&boundary_json).expect("boundary json");
            assert!(b_val["verdict"].is_string());
        }
        #[cfg(not(feature = "legacy-kore-k"))]
        {
            for action in [
                KoreAction::EndShape {
                    input: r#"Lblrefused{}(\dv{SortString{}}("example:ill-sorted"))"#.to_owned(),
                    kast_json: false,
                },
                KoreAction::StatedFacts {
                    file: def_path.clone(),
                    main_module: Some("M".to_owned()),
                },
                KoreAction::Boundary {
                    file: def_path,
                    main_module: Some("M".to_owned()),
                },
            ] {
                let err = run_kore(&KoreArgs { action }, false)
                    .expect_err("legacy-kore-k subcommand must fail cleanly when disabled");
                assert!(err.to_string().contains("--features legacy-kore-k"), "{err}");
            }
        }
    }

    #[test]
    fn narrowed_kayo_mutation_selection_is_recorded_and_never_green() {
        let mk = |id: &str, mis: &str| kayo_dsl::lang::flow::KayoFlowMutationInput {
            id: id.to_owned(),
            misunderstanding: mis.to_owned(),
            expect_survive: false,
            overrides: std::collections::BTreeMap::new(),
        };
        let inputs = vec![
            mk("m1", "alpha"),
            mk("m2", "beta"),
            mk("m3", "alpha again"),
        ];
        let select = |extra: &[&str]| {
            let parsed = Cli::try_parse_from(
                ["kayo", "check", "FLOW.toml"]
                    .into_iter()
                    .chain(extra.iter().copied()),
            )
            .expect("parse kayo check");
            let Command::Check(args) = parsed.command else {
                panic!("expected Command::Check");
            };
            select_kayo_mutations(inputs.clone(), &args).expect("select").1
        };

        let full = select(&[]);
        assert!(!full.is_narrowed());
        assert!(full.render_line().is_none());
        assert_eq!(select(&["--mutation-limit", "3"]), full);

        let narrowed = select(&["--mutation-filter", "alpha", "--mutation-limit", "1"]);
        assert_eq!((narrowed.catalog_total, narrowed.selected), (3, 1));
        assert_eq!(narrowed.narrowed_by, ["--mutation-filter", "--mutation-limit"]);
        assert!(narrowed.is_narrowed());
        assert_eq!(select(&["--mutation-ids", "m2"]).narrowed_by, ["--mutation-ids"]);
    }

    #[cfg(not(feature = "legacy-kore-k"))]
    #[test]
    fn legacy_kore_k_commands_report_opt_in_feature_when_disabled() {
        let dir = tempdir().expect("create tempdir");
        let k_flow = dir.path().join("FLOW.toml");
        fs::write(&k_flow, "[spec]\nentry = \"kore.k\"\nmain_module = \"M\"\n")
            .expect("write legacy K flow");
        let Command::Check(args) = Cli::try_parse_from([
            "kayo",
            "check",
            k_flow.to_str().expect("utf-8"),
        ])
        .expect("parse check")
        .command
        else {
            panic!("expected Command::Check");
        };
        let err = run_check(&args, false).expect_err("legacy K flow must require feature");
        assert!(err.to_string().contains("--features legacy-kore-k"), "{err}");

        let bundle_dir = dir.path().join("bundle");
        fs::create_dir(&bundle_dir).expect("mkdir bundle");
        let err = run_symbolic(
            &RunArgs {
                bundle: bundle_dir,
                ..RunArgs::default()
            },
            false,
        )
        .expect_err("compiled bundle dir must require feature");
        assert!(err.to_string().contains("--features legacy-kore-k"), "{err}");
    }

    #[test]
    fn cli_error_wrappers_expose_error_source() {
        use std::error::Error as _;

        let io_err: CliError = std::io::Error::other("disk").into();
        let json_err: CliError =
            serde_json::from_str::<serde_json::Value>("{").unwrap_err().into();
        let kore_err: CliError = parse_definition("not kore").unwrap_err().into();
        let kast_err: CliError =
            kayo_kore::KastBridgeError::InvalidKast("bad".to_owned()).into();
        let cas_err: CliError =
            kayo_cas_core::store::StoreError::Io(std::io::Error::other("cas")).into();
        let lang_err: CliError = kayo_dsl::lang::LangError::Io {
            context: "spec.kayo".to_owned(),
            detail: "missing".to_owned(),
        }
        .into();
        let sym_err: CliError = kayo_symbolic::SymbolicError::Engine("boom".to_owned()).into();

        let wrapped: Vec<(&str, CliError)> = vec![
            ("Io", io_err),
            ("Json", json_err),
            ("Kore", kore_err),
            ("KastBridge", kast_err),
            ("Cas", cas_err),
            ("Lang", lang_err),
            ("Symbolic", sym_err),
            #[cfg(feature = "legacy-kore-k")]
            (
                "Frontend",
                kayo_k_frontend::FrontendError::Parse("bad".to_owned()).into(),
            ),
            #[cfg(feature = "legacy-kore-k")]
            (
                "Bundle",
                kayo_k_frontend::bundle::BundleError::Io(std::io::Error::other("bundle")).into(),
            ),
            #[cfg(feature = "legacy-kore-k")]
            (
                "Check",
                kayo_check::CheckError::Serialization("bad".to_owned()).into(),
            ),
            #[cfg(feature = "legacy-kore-k")]
            (
                "Corpus",
                CliError::Corpus(Box::new(kayo_kore_corpus::CorpusCommandError::Io(
                    std::io::Error::other("corpus"),
                ))),
            ),
        ];
        for (label, err) in wrapped {
            assert!(
                err.source().is_some(),
                "CliError::{label} must expose Error::source"
            );
        }
        assert!(CliError::InvalidArgument("x".to_owned()).source().is_none());
        assert!(CliError::PolicyViolation("x".to_owned()).source().is_none());
    }

    #[test]
    fn cli_error_json_envelope_covers_all_variants() {
        let cases: [(&str, CliError, &str); 4] = [
            (
                "invalid-arg",
                CliError::InvalidArgument("bad flag".to_owned()),
                "invalid-argument",
            ),
            (
                "policy",
                CliError::PolicyViolation("denied".to_owned()),
                "policy-violation",
            ),
            ("io", CliError::Io(std::io::Error::other("io fail")), "io"),
            (
                "lang",
                CliError::Lang(Box::new(kayo_dsl::lang::LangError::refusal(
                    "readonly-tape-mutation",
                    kayo_dsl::lang::Span::new(0, 1, 1, 1),
                    "cannot write readonly tape",
                ))),
                "refusal",
            ),
        ];
        for (name, err, expected_kind) in cases {
            let rendered = super::render_cli_error_json(&err).expect("serialize error json");
            let val: serde_json::Value =
                serde_json::from_str(&rendered).expect("valid error JSON");
            assert_eq!(val["schema"], "kayo-error/1", "{name}: {val}");
            assert_eq!(val["kind"], expected_kind, "{name}: {val}");
            assert!(val["message"].is_string(), "{name}: {val}");
            if expected_kind == "refusal" {
                assert_eq!(val["code"], "readonly-tape-mutation");
                assert_eq!(val["explain"], "kayo explain readonly-tape-mutation");
            }
        }
    }

    #[test]
    fn kayo_flow_check_rejects_all_11_k_only_flags() {
        let dir = tempdir().expect("tempdir");
        let manifest = dir.path().join("hillclimb.toml");
        fs::write(&manifest, "[spec]\nentry = \"spec.kayo\"\n").expect("write manifest");
        let m = manifest.to_str().expect("utf8 path");

        let k_only_invocations: [(&str, Vec<&str>); 11] = [
            ("--cache-dir", vec!["kayo", "check", m, "--cache-dir", "/tmp/c"]),
            ("--no-cache", vec!["kayo", "check", m, "--no-cache"]),
            ("--resolve-only", vec!["kayo", "check", m, "--resolve-only"]),
            ("--parse", vec!["kayo", "check", m, "--parse"]),
            ("--profile", vec!["kayo", "check", m, "--profile", "case1"]),
            ("--workers", vec!["kayo", "check", m, "--workers", "2"]),
            ("--reserve-ram-gib", vec!["kayo", "check", m, "--reserve-ram-gib", "4"]),
            ("--max-polls", vec!["kayo", "check", m, "--max-polls", "100"]),
            ("--work-factor", vec!["kayo", "check", m, "--work-factor", "3"]),
            ("--hints", vec!["kayo", "check", m, "--hints", "hints.json"]),
            ("--report-html", vec!["kayo", "check", m, "--report-html", "out.html"]),
        ];
        for (flag, argv) in k_only_invocations {
            let Command::Check(args) = Cli::try_parse_from(argv).expect("parse").command else {
                panic!("expected Command::Check");
            };
            let err = run_check(&args, false).expect_err("must reject K-only flag");
            assert!(
                matches!(err, CliError::InvalidArgument(_)),
                "{flag}: expected InvalidArgument, got {err:?}"
            );
            assert!(
                err.to_string().contains(flag),
                "{flag}: error message should name the rejected flag, got {err}"
            );
        }
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "verifies all 13 visible commands, hidden internal, and every subcommand route")]
    fn consolidated_cli_exposes_exact_13_visible_commands_and_safe_defaults() {
        use clap::CommandFactory as _;

        let cmd = Cli::command();
        let visible: Vec<&str> = cmd
            .get_subcommands()
            .filter(|sub| !sub.is_hide_set() && sub.get_name() != "help")
            .map(clap::Command::get_name)
            .collect();
        assert_eq!(
            visible,
            vec![
                "check",
                "run",
                "prove",
                "hillclimb",
                "fuzz",
                "build",
                "fmt",
                "diff",
                "inspect",
                "serve",
                "certify",
                "kore",
                "cache",
            ]
        );
        assert!(
            cmd.get_subcommands()
                .any(|sub| sub.get_name() == "internal" && sub.is_hide_set()),
            "`internal` must be registered and hidden"
        );
        assert!(
            Cli::try_parse_from(["kayo", "dsl", "check", "a.kayo"]).is_err(),
            "`kayo dsl` must be dissolved"
        );

        let lsp = Cli::try_parse_from(["kayo", "serve", "lsp"]).expect("parse serve lsp");
        let Command::Serve(ServeCommand::Lsp(lsp_args)) = lsp.command else {
            panic!("expected Serve::Lsp");
        };
        assert_ne!(
            lsp_args.sandbox,
            lsp_cmd::IdeSandbox::Native,
            "serve lsp must never default to unsandboxed native execution"
        );

        let mcp = Cli::try_parse_from(["kayo", "serve", "mcp"]).expect("parse serve mcp");
        let Command::Serve(ServeCommand::Mcp(mcp_args)) = mcp.command else {
            panic!("expected Serve::Mcp");
        };
        assert_ne!(
            mcp_args.sandbox,
            lsp_cmd::IdeSandbox::Native,
            "serve mcp must never default to unsandboxed native execution"
        );

        for argv in [
            vec!["kayo", "prove", "laws", "a.kayo"],
            vec!["kayo", "prove", "laws", "a.kayo", "--check-law", "l.kayo"],
            vec!["kayo", "prove", "refine", "a.kayo"],
            vec!["kayo", "prove", "adequacy", "a.kayo"],
            vec!["kayo", "prove", "resolve", "a.kayo"],
            vec!["kayo", "prove", "lean", "audit", "dir"],
            vec!["kayo", "build", "emit", "a.kayo"],
            vec!["kayo", "build", "wit", "a.kayo"],
            vec!["kayo", "build", "component", "a.kayo", "-o", "out.wasm"],
            vec!["kayo", "build", "componentize", "in.wasm", "-o", "out.wasm"],
            vec!["kayo", "build", "step-driver", "a.kayo"],
            vec!["kayo", "build", "editors", "a.kayo", "-o", "out"],
            vec!["kayo", "diff", "semantic", "a.kayo", "b.kayo"],
            vec!["kayo", "diff", "imports", "a.kayo", "--against", "b.kayo"],
            vec!["kayo", "diff", "contract", "a.kayo", "b.kayo"],
            vec![
                "kayo",
                "diff",
                "spec-corpus",
                "--old-spec",
                "a.kayo",
                "--new-spec",
                "b.kayo",
                "--corpus",
                "dir",
            ],
            vec!["kayo", "inspect", "a.kayo", "--diagnostics"],
            vec!["kayo", "inspect", "explain", "--list"],
            vec!["kayo", "inspect", "trace", "t.itf.json"],
            vec!["kayo", "inspect", "tools", "list", "--spec", "kayo.toml"],
            vec!["kayo", "serve", "lsp", "--sandbox", "native"],
            vec!["kayo", "serve", "mcp", "--sandbox", "native"],
            vec!["kayo", "serve", "dap", "--spec", "kayo.toml", "--trace", "t.itf.json"],
            vec!["kayo", "serve", "review-ui", ".", "--port", "7421"],
            vec!["kayo", "serve", "adapter", "--leg", "core-eval"],
            vec!["kayo", "certify", "review", ".", "status"],
            vec!["kayo", "certify", "sign-off", "a.kayo", "--out-dir", "out"],
            vec![
                "kayo",
                "certify",
                "revoke",
                "blake3:00",
                "--log",
                "t.ndjson",
                "--reason",
                "test",
            ],
            vec![
                "kayo",
                "certify",
                "trace",
                "a.kayo",
                "--machine",
                "M",
                "--out",
                "out",
            ],
            vec!["kayo", "internal", "core-dump", "a.kayo"],
            vec!["kayo", "internal", "selftest", "prims"],
        ] {
            Cli::try_parse_from(&argv).unwrap_or_else(|e| panic!("failed to parse {argv:?}: {e}"));
        }
    }
}
