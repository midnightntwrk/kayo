#![forbid(unsafe_code)]
//! Slim synchronous, document-stateless JSON-RPC 2.0 `kayo mcp --stdio` server backed by
//! `kayo inspect`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read as _, Seek as _, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::time::UNIX_EPOCH;

use clap::Args;
use kayo_dsl::lang::core_eval::{HostBudgetLimits, NormativeLimits};
use kayo_dsl::lang::core_ir::{CoreProgram, IfaceKind, TypeExpr};
use kayo_dsl::lang::manifest::KayoManifest;
use kayo_dsl::lang::tool_contract::{EffectContractId, ToolRuleInfo, extract_tool_handlers};
use kayo_dsl::lang::{
    LoadMode, load_and_elaborate_with_mode_confined,
    load_and_elaborate_with_sources_confined_and_mode,
};
use kayo_lang_verify::lang::kayotrc::KAYOTRC_MAGIC;
use kayo_lang_verify::lang::prove::{TRY_LAW_DEFAULT_RLIMIT, TRY_LAW_MAX_RLIMIT};
use kayo_lang_verify::lang::slicing::{ThinSliceOptions, thin_slice, why_not_rule, why_value};
use kayo_lang_verify::lang::tool_provider::{
    ToolSandbox, WasmToolLimits, call_tool_rule_with_wasm_limits,
};
use kayo_lang_verify::lang::tool_registry::DiscoveredToolHandler;
use kayo_lang_verify::lang::trace_engine::{
    BisectMode, LARGE_ITF_THRESHOLD_BYTES, ProbeAction, ReplayProbeOptions, SummaryMode,
    TraceEngine, TracePredicate, WatchDirection, truncate_json_strings, truncate_utf8_bytes,
};
use serde_json::{Map as JsonMap, Value, json};

use crate::CliError;
use crate::inspect_cmd::{
    self, InspectArgs, LoadedSpecEngine, check_path_confined, collect_dep_manifest_bytes_confined,
    collect_tool_sources_confined, load_spec_engine_with_options_confined, read_bounded_bytes,
};
use crate::lsp_cmd::{IdeSandbox, validate_ide_sandbox, warn_non_wasm_default_sandbox};

const BUILTIN_IDE_EFFECTS: &[&str] = &[
    "IdeCore",
    "IdeHoverProvider",
    "IdeFormatProvider",
    "DebugView",
    "DebugResugar",
    "DebugMoldableView",
    "DebugMultiverse",
];
const MAX_MCP_TOOL_NAME_LEN: usize = 64;

const SUPPORTED_MCP_PROTOCOL_VERSIONS: &[&str] = &[
    "2025-11-25",
    "2025-06-18",
    "2025-03-26",
    "2024-11-05",
];
const DEFAULT_MCP_PROTOCOL_VERSION: &str = "2025-11-25";
const STRUCTURED_CONTENT_MIN_VERSION: &str = "2025-06-18";

const JSONRPC_PARSE_ERROR: i64 = -32700;
const JSONRPC_INVALID_REQUEST: i64 = -32600;
const JSONRPC_METHOD_NOT_FOUND: i64 = -32601;
const JSONRPC_INVALID_PARAMS: i64 = -32602;
const JSONRPC_INTERNAL_ERROR: i64 = -32603;
const MCP_SPEC_DRIFT_ERROR: i64 = -32001;
const MCP_SERVER_NOT_INITIALIZED: i64 = -32002;
const SPEC_DRIFT_MESSAGE: &str = "spec digest mismatch or drift detected";
/// Maximum MCP wire frame body or line length (64 MiB).
const MAX_MCP_FRAME_BYTES: usize = 64 * 1024 * 1024;
/// Maximum cached `TraceEngine` instances per MCP server session.
const MAX_TRACE_CACHE_ENTRIES: usize = 16;
/// Maximum cached elaborated `CoreProgram` instances per MCP server session.
const MAX_SPEC_CACHE_ENTRIES: usize = 8;
/// Hard cap on dependency files hashed per `SpecCache` entry (entries exceeding this bypass caching).
const MAX_SPEC_CACHE_DEP_FILES: usize = 256;
/// Hard cap on total bytes hashed per `SpecCache` entry (16 MiB; entries exceeding this bypass caching).
const MAX_SPEC_CACHE_TOTAL_HASH_BYTES: u64 = 16 * 1024 * 1024;
/// Maximum estimated RAM bytes retained across cached `TraceEngine` instances (128 MiB).
const MAX_TRACE_CACHE_RAM_BYTES: usize = 128 * 1024 * 1024;
/// Head and tail sample window size for O(1) trace cache fingerprint hashing.
const TRACE_FINGERPRINT_WINDOW_BYTES: usize = 4_096;
/// Default byte budget for bounded MCP trace tool responses.
const DEFAULT_TRACE_MAX_BYTES: usize = 32_768;
/// Minimum configurable byte budget for bounded MCP trace tool responses.
const MIN_TRACE_MAX_BYTES: usize = 512;
/// Maximum configurable byte budget for bounded MCP trace tool responses.
const MAX_TRACE_MAX_BYTES: usize = 262_144;
/// Default counterfactual step cap for `kayo_trace_replay_probe`.
const DEFAULT_MCP_PROBE_STEPS: u64 = 256;
/// Hard upper bound on counterfactual steps for `kayo_trace_replay_probe`.
const MAX_MCP_PROBE_STEPS: u64 = 2_048;
/// Hard upper bound on explicit `actions` items accepted by `kayo_trace_replay_probe`.
const MAX_MCP_PROBE_ACTIONS: usize = 2_048;
/// Hard upper bound on `tape_overrides` entries accepted by `kayo_trace_replay_probe`.
const MAX_MCP_TAPE_OVERRIDES: usize = 256;
/// Default host budget work-step cap for `kayo_trace_replay_probe`.
const DEFAULT_MCP_PROBE_WORK_STEPS: u64 = 100_000;
/// Hard upper bound on host budget work steps for `kayo_trace_replay_probe`.
const MAX_MCP_PROBE_WORK_STEPS: u64 = 1_000_000;
/// Host heap byte cap for `kayo_trace_replay_probe` (32 MiB).
const MCP_PROBE_MAX_HEAP_BYTES: usize = 32 * 1024 * 1024;
/// Host bigint limb cap for `kayo_trace_replay_probe`.
const MCP_PROBE_MAX_LIMBS: usize = 4_096;
/// Maximum backward thin-slice depth in `kayo_trace_step`.
const MAX_MCP_SLICE_DEPTH: usize = 32;
/// Maximum backward thin-slice nodes in `kayo_trace_step`.
const MAX_MCP_SLICE_NODES: usize = 128;

/// Command-line arguments for `kayo serve mcp`.
#[derive(Debug, Clone, Default, Args)]
pub struct McpArgs {
    /// Run MCP over standard input/output (default transport).
    #[arg(long, default_value_t = true)]
    pub stdio: bool,
    /// Optional `.kayo` specification or `kayo.toml` for generic DSL inspection.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
    /// Explicit `[tools]` `IdeCore` handler name (`<Handler>` or `<tool>::<Handler>`) when `--spec` exports multiple `IdeCore` handlers.
    #[arg(long)]
    pub handler: Option<String>,
    /// Semantic provider sandbox backend (`wasm` by default when `wasm-hooks` is enabled, else `core`; `native` requires explicit opt-in).
    #[arg(long, value_enum, default_value_t = IdeSandbox::default())]
    pub sandbox: IdeSandbox,
    /// Optional per-call Wasmtime fuel ceiling when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_fuel: Option<u64>,
    /// Optional per-call Wasmtime linear-memory cap in bytes when `--sandbox wasm` is active.
    #[arg(long)]
    pub wasm_max_memory_bytes: Option<usize>,
    /// Optional canonicalized workspace root confining all `file`, `corpus`, and spec paths.
    #[arg(long)]
    pub workspace_root: Option<PathBuf>,
}

/// Runs `kayo serve mcp --stdio` until stdin closes.
///
/// # Errors
/// Returns [`CliError`] when CLI arguments are invalid or stdio I/O fails.
pub fn run_mcp(args: &McpArgs) -> Result<(), CliError> {
    if !args.stdio {
        return Err(CliError::InvalidArgument(
            "`kayo serve mcp` only supports `--stdio` transport".to_owned(),
        ));
    }
    if args.spec.is_none() && args.grammar.is_some() {
        return Err(CliError::InvalidArgument(
            "`--grammar <Name>` requires `--spec <spec>`".to_owned(),
        ));
    }
    if args.spec.is_none() && args.handler.is_some() {
        return Err(CliError::InvalidArgument(
            "`--handler <Name>` requires `--spec <spec>`".to_owned(),
        ));
    }
    validate_ide_sandbox(args.sandbox)?;
    warn_non_wasm_default_sandbox("kayo serve mcp", args.spec.is_some(), args.sandbox);
    if let Some(root) = args.workspace_root.as_deref()
        && !root.is_dir()
    {
        return Err(CliError::InvalidArgument(format!(
            "`--workspace-root` `{}` is not an existing directory",
            root.display()
        )));
    }
    let stdout = io::stdout();
    let mut reader = BufReader::new(io::stdin());
    let mut writer = stdout.lock();
    serve_mcp_loop(&mut reader, &mut writer, args)
}

/// Runs the synchronous, document-stateless MCP JSON-RPC 2.0 loop over `reader` and `writer`.
///
/// Accepts both newline-delimited JSON and `Content-Length`-framed JSON-RPC messages and writes
/// newline-delimited JSON-RPC 2.0 responses.
///
/// # Errors
/// Returns [`CliError`] on underlying reader or writer I/O failures.
pub fn serve_mcp_loop<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    args: &McpArgs,
) -> Result<(), CliError> {
    let workspace_root = args
        .workspace_root
        .as_deref()
        .map(|root| fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf()));
    let pinned_spec_confined_root = workspace_root.as_ref().and_then(|canon_root| {
        let spec = args.spec.as_deref()?;
        let norm_abs_spec = std::path::absolute(spec).ok().map(|p| normalize_lexical(&p));
        let norm_abs_raw_root = args
            .workspace_root
            .as_deref()
            .and_then(|r| std::path::absolute(r).ok())
            .map(|p| normalize_lexical(&p));
        let canon_spec = fs::canonicalize(spec).ok();
        let canon_parent = spec.parent().and_then(|p| fs::canonicalize(p).ok());
        let inside = norm_abs_spec
            .as_deref()
            .is_some_and(|p| p.starts_with(canon_root))
            || norm_abs_spec
                .as_deref()
                .zip(norm_abs_raw_root.as_deref())
                .is_some_and(|(p, r)| p.starts_with(r))
            || canon_spec
                .as_deref()
                .is_some_and(|c| c.starts_with(canon_root))
            || canon_parent
                .as_deref()
                .is_some_and(|p| p.starts_with(canon_root));
        inside.then(|| canon_root.clone())
    });

    let mut session = McpSession {
        args,
        workspace_root,
        pinned_spec_confined_root,
        initialized: false,
        protocol_version: DEFAULT_MCP_PROTOCOL_VERSION,
        pinned_digest: None,
        loaded_spec: None,
        custom_tools: Vec::new(),
        custom_tool_files: WatchedToolFiles::default(),
        pending_notifications: Vec::new(),
        trace_cache: TraceEngineCache::default(),
        spec_cache: SpecCache::default(),
    };

    loop {
        match read_mcp_message(reader)? {
            ReadOutcome::Eof => break,
            ReadOutcome::ParseError(detail) => {
                let err = RpcError::new(JSONRPC_PARSE_ERROR, format!("parse error: {detail}"));
                write_mcp_message(writer, &err.into_response(&Value::Null))?;
            }
            ReadOutcome::OversizedFrame(detail) => {
                let err = RpcError::new(JSONRPC_INVALID_REQUEST, detail);
                write_mcp_message(writer, &err.into_response(&Value::Null))?;
                break;
            }
            ReadOutcome::Message(msg) => {
                if let Some(resp) = session.handle_message(&msg) {
                    write_mcp_message(writer, &resp)?;
                }
                for notif in session.drain_notifications() {
                    write_mcp_message(writer, &notif)?;
                }
            }
        }
    }

    Ok(())
}

#[derive(Debug)]
struct RpcError {
    code: i64,
    message: String,
    data: Option<Value>,
}

impl RpcError {
    fn new(code: i64, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            data: None,
        }
    }

    fn invalid_params(message: impl Into<String>) -> Self {
        Self::new(JSONRPC_INVALID_PARAMS, message)
    }

    fn spec_drift(data: Value) -> Self {
        Self {
            code: MCP_SPEC_DRIFT_ERROR,
            message: SPEC_DRIFT_MESSAGE.to_owned(),
            data: Some(data),
        }
    }

    fn into_response(self, id: &Value) -> Value {
        let mut err_obj = JsonMap::new();
        err_obj.insert("code".to_owned(), Value::from(self.code));
        err_obj.insert("message".to_owned(), Value::String(self.message));
        if let Some(data) = self.data {
            err_obj.insert("data".to_owned(), data);
        }
        json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": Value::Object(err_obj),
        })
    }
}

#[derive(Default)]
struct WatchedToolFiles {
    files: BTreeMap<PathBuf, [u8; 32]>,
    absent_manifests: BTreeSet<PathBuf>,
}

impl WatchedToolFiles {
    fn clear(&mut self) {
        self.files.clear();
        self.absent_manifests.clear();
    }
}

struct PinnedSpecBundle {
    loaded: LoadedSpecEngine,
    custom_tools: Vec<DynamicMcpTool>,
    custom_tool_files: WatchedToolFiles,
    spec_digest: String,
}

struct DynamicMcpTool {
    mcp_name: String,
    schema: Value,
    handler: DiscoveredToolHandler,
    rule_name: String,
    params: Vec<(String, bool)>,
    stateless: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct TraceCacheKey {
    canonical_path: PathBuf,
    file_len: u64,
    mtime_nanos: u128,
    head_tail_blake3: [u8; 32],
}

struct TraceCacheEntry {
    engine: TraceEngine,
    estimated_bytes: usize,
    last_used: u64,
}

#[derive(Default)]
struct TraceEngineCache {
    entries: BTreeMap<TraceCacheKey, TraceCacheEntry>,
    total_estimated_bytes: usize,
    access_clock: u64,
}

impl TraceEngineCache {
    fn fingerprint(path: &Path) -> Result<(TraceCacheKey, bool), io::Error> {
        let canonical_path = fs::canonicalize(path)?;
        let pre_meta = fs::metadata(&canonical_path)?;
        if !pre_meta.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "trace path `{}` is not a regular file",
                    canonical_path.display()
                ),
            ));
        }
        let mut file = File::open(&canonical_path)?;
        let meta = file.metadata()?;
        if !meta.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "trace path `{}` is not a regular file",
                    canonical_path.display()
                ),
            ));
        }
        let file_len = meta.len();
        let mtime_nanos = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_nanos());

        let head_len = usize::try_from(file_len.min(TRACE_FINGERPRINT_WINDOW_BYTES as u64))
            .unwrap_or(TRACE_FINGERPRINT_WINDOW_BYTES);
        let mut head = vec![0_u8; head_len];
        if head_len > 0 {
            file.read_exact(&mut head)?;
        }

        let is_ktrc = (head.len() >= 8 && head[..8] == KAYOTRC_MAGIC)
            || canonical_path.extension().and_then(|e| e.to_str()) == Some("ktrc");

        let mut hasher = blake3::Hasher::new();
        hasher.update(b"kayo-mcp:trace-fp:v1\0");
        hasher.update(&file_len.to_le_bytes());
        hasher.update(&head);

        if file_len > TRACE_FINGERPRINT_WINDOW_BYTES as u64 {
            let tail_offset = file_len - TRACE_FINGERPRINT_WINDOW_BYTES as u64;
            file.seek(SeekFrom::Start(tail_offset))?;
            let mut tail = vec![0_u8; TRACE_FINGERPRINT_WINDOW_BYTES];
            file.read_exact(&mut tail)?;
            hasher.update(&tail);
        }

        let key = TraceCacheKey {
            canonical_path,
            file_len,
            mtime_nanos,
            head_tail_blake3: *hasher.finalize().as_bytes(),
        };
        Ok((key, is_ktrc))
    }

    fn estimate_ram_bytes(file_len: u64, is_ktrc: bool, total_steps: u64) -> usize {
        if is_ktrc {
            usize::try_from(file_len)
                .unwrap_or(usize::MAX)
                .min(4 * 1024 * 1024)
                .saturating_add(64 * 1024)
        } else if file_len >= LARGE_ITF_THRESHOLD_BYTES {
            usize::try_from(total_steps)
                .unwrap_or(usize::MAX)
                .saturating_mul(16)
                .saturating_add(64 * 1024)
        } else {
            usize::try_from(file_len.saturating_mul(4))
                .unwrap_or(usize::MAX)
                .saturating_add(64 * 1024)
        }
    }

    fn evict_path_stale(&mut self, canonical_path: &Path) {
        let stale_keys: Vec<TraceCacheKey> = self
            .entries
            .keys()
            .filter(|k| k.canonical_path == canonical_path)
            .cloned()
            .collect();
        for key in stale_keys {
            if let Some(removed) = self.entries.remove(&key) {
                self.total_estimated_bytes = self
                    .total_estimated_bytes
                    .saturating_sub(removed.estimated_bytes);
            }
        }
    }

    fn evict_lru_one(&mut self) -> bool {
        let victim = self
            .entries
            .iter()
            .min_by_key(|(_, entry)| entry.last_used)
            .map(|(k, _)| k.clone());
        let Some(key) = victim else {
            return false;
        };
        if let Some(removed) = self.entries.remove(&key) {
            self.total_estimated_bytes = self
                .total_estimated_bytes
                .saturating_sub(removed.estimated_bytes);
            true
        } else {
            false
        }
    }

    fn with_engine<T, F>(&mut self, path: &Path, f: F) -> Result<T, String>
    where
        F: FnOnce(&mut TraceEngine) -> Result<T, String>,
    {
        let (key, is_ktrc) = Self::fingerprint(path)
            .map_err(|e| format!("failed to open trace `{}`: {e}", path.display()))?;
        self.access_clock = self.access_clock.wrapping_add(1);
        let tick = self.access_clock;

        if let Some(entry) = self.entries.get_mut(&key) {
            entry.last_used = tick;
            return f(&mut entry.engine);
        }

        self.evict_path_stale(&key.canonical_path);

        let mut engine = TraceEngine::open(&key.canonical_path).map_err(|e| e.to_string())?;
        let est_bytes = Self::estimate_ram_bytes(key.file_len, is_ktrc, engine.total_steps());
        let outcome = f(&mut engine);

        if est_bytes <= MAX_TRACE_CACHE_RAM_BYTES {
            while self.entries.len() >= MAX_TRACE_CACHE_ENTRIES
                || self.total_estimated_bytes.saturating_add(est_bytes) > MAX_TRACE_CACHE_RAM_BYTES
            {
                if !self.evict_lru_one() {
                    break;
                }
            }
            self.total_estimated_bytes = self.total_estimated_bytes.saturating_add(est_bytes);
            self.entries.insert(
                key,
                TraceCacheEntry {
                    engine,
                    estimated_bytes: est_bytes,
                    last_used: tick,
                },
            );
        }

        outcome
    }
}

fn check_spec_path_confined(path: &Path, confined_root: Option<&Path>) -> Result<(), RpcError> {
    if let Some(root) = confined_root {
        let canon_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        let joined = if path.is_absolute() {
            path.to_path_buf()
        } else {
            canon_root.join(path)
        };
        let normalized = normalize_lexical(&joined);
        if !normalized.starts_with(&canon_root) {
            return Err(RpcError::invalid_params(format!(
                "path `{}` escapes configured `--workspace-root`",
                path.display()
            )));
        }
    }
    check_path_confined(path, confined_root).map_err(|e| {
        let msg = e.to_string();
        if msg.contains("escapes configured `--workspace-root`")
            || msg.contains("escapes confined root")
        {
            RpcError::invalid_params(msg)
        } else {
            RpcError::new(JSONRPC_INTERNAL_ERROR, msg)
        }
    })
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SpecCacheKey {
    canonical_spec_path: PathBuf,
    canonical_confined_root: Option<PathBuf>,
}

struct SpecCacheEntry {
    core: Arc<CoreProgram>,
    dep_files: Vec<PathBuf>,
    fingerprint: [u8; 32],
    last_used: u64,
}

#[derive(Default)]
struct SpecCache {
    entries: BTreeMap<SpecCacheKey, SpecCacheEntry>,
    access_clock: u64,
}

impl SpecCache {
    /// Hashes the exact dependency file list after verifying confinement on every path before
    /// any stat/read. Returns:
    /// - `Ok(Some(digest))` when every dependency is confined, readable, and within hard caps.
    /// - `Ok(None)` when caps are exceeded or a dependency is no longer readable (caller should
    ///   bypass cache / reload).
    /// - `Err(RpcError)` when any dependency escapes `confined_root` (`-32602`).
    fn hash_dep_files(
        dep_files: &[PathBuf],
        confined_root: Option<&Path>,
    ) -> Result<Option<[u8; 32]>, RpcError> {
        if dep_files.is_empty() || dep_files.len() > MAX_SPEC_CACHE_DEP_FILES {
            return Ok(None);
        }
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"kayo-mcp:spec-deps-fp:v2\0");
        let mut total_bytes = 0_u64;
        for dep in dep_files {
            if let Err(err) = check_spec_path_confined(dep, confined_root) {
                if err.code == JSONRPC_INVALID_PARAMS {
                    return Err(err);
                }
                return Ok(None);
            }
            let Ok(canon) = fs::canonicalize(dep) else {
                return Ok(None);
            };
            let Ok(meta) = fs::metadata(&canon) else {
                return Ok(None);
            };
            if !meta.is_file() {
                return Ok(None);
            }
            let file_len = meta.len();
            total_bytes = total_bytes.saturating_add(file_len);
            if total_bytes > MAX_SPEC_CACHE_TOTAL_HASH_BYTES {
                return Ok(None);
            }
            let mtime_nanos = meta
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos());
            let Ok(file) = File::open(&canon) else {
                return Ok(None);
            };
            let mut bytes = Vec::with_capacity(usize::try_from(file_len).unwrap_or(0));
            let cap_plus_one = MAX_SPEC_CACHE_TOTAL_HASH_BYTES
                .saturating_sub(total_bytes.saturating_sub(file_len))
                .saturating_add(1);
            if file.take(cap_plus_one).read_to_end(&mut bytes).is_err() {
                return Ok(None);
            }
            if bytes.len() as u64 > file_len.max(MAX_SPEC_CACHE_TOTAL_HASH_BYTES)
                || total_bytes
                    .saturating_sub(file_len)
                    .saturating_add(bytes.len() as u64)
                    > MAX_SPEC_CACHE_TOTAL_HASH_BYTES
            {
                return Ok(None);
            }
            let path_bytes = canon.as_os_str().as_encoded_bytes();
            hasher.update(&(path_bytes.len() as u64).to_le_bytes());
            hasher.update(path_bytes);
            hasher.update(&(bytes.len() as u64).to_le_bytes());
            hasher.update(&mtime_nanos.to_le_bytes());
            hasher.update(&bytes);
        }
        Ok(Some(*hasher.finalize().as_bytes()))
    }

    fn evict_lru_one(&mut self) -> bool {
        let victim = self
            .entries
            .iter()
            .min_by_key(|(_, entry)| entry.last_used)
            .map(|(k, _)| k.clone());
        let Some(key) = victim else {
            return false;
        };
        self.entries.remove(&key).is_some()
    }

    fn get_or_load(
        &mut self,
        spec_path: &Path,
        confined_root: Option<&Path>,
    ) -> Result<Arc<CoreProgram>, RpcError> {
        // Confined-first check BEFORE any canonicalize/stat/read on `spec_path`.
        check_spec_path_confined(spec_path, confined_root)?;

        let canonical_spec_path = fs::canonicalize(spec_path).map_err(|e| {
            RpcError::new(
                JSONRPC_INTERNAL_ERROR,
                format!("failed to stat spec `{}`: {e}", spec_path.display()),
            )
        })?;
        let canonical_confined_root = confined_root
            .map(|root| fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf()));
        let key = SpecCacheKey {
            canonical_spec_path,
            canonical_confined_root,
        };

        self.access_clock = self.access_clock.wrapping_add(1);
        let tick = self.access_clock;

        if let Some((dep_files, recorded_fp)) = self
            .entries
            .get(&key)
            .map(|e| (e.dep_files.clone(), e.fingerprint))
        {
            match Self::hash_dep_files(&dep_files, confined_root) {
                Ok(Some(current_fp)) if current_fp == recorded_fp => {
                    if let Some(entry) = self.entries.get_mut(&key) {
                        entry.last_used = tick;
                        return Ok(Arc::clone(&entry.core));
                    }
                }
                Ok(_) => {
                    self.entries.remove(&key);
                }
                Err(confinement_err) => {
                    self.entries.remove(&key);
                    return Err(confinement_err);
                }
            }
        }

        let (core, dep_files) = load_trace_spec_confined(spec_path, confined_root)?;
        let core = Arc::new(core);

        if let Some(fingerprint) = Self::hash_dep_files(&dep_files, confined_root)? {
            while self.entries.len() >= MAX_SPEC_CACHE_ENTRIES {
                if !self.evict_lru_one() {
                    break;
                }
            }
            self.entries.insert(
                key,
                SpecCacheEntry {
                    core: Arc::clone(&core),
                    dep_files,
                    fingerprint,
                    last_used: tick,
                },
            );
        }
        Ok(core)
    }
}

struct McpSession<'a> {
    args: &'a McpArgs,
    workspace_root: Option<PathBuf>,
    pinned_spec_confined_root: Option<PathBuf>,
    initialized: bool,
    protocol_version: &'static str,
    pinned_digest: Option<String>,
    loaded_spec: Option<LoadedSpecEngine>,
    custom_tools: Vec<DynamicMcpTool>,
    custom_tool_files: WatchedToolFiles,
    pending_notifications: Vec<Value>,
    trace_cache: TraceEngineCache,
    spec_cache: SpecCache,
}

impl McpSession<'_> {
    fn drain_notifications(&mut self) -> Vec<Value> {
        std::mem::take(&mut self.pending_notifications)
    }
    fn handle_message(&mut self, msg: &Value) -> Option<Value> {
        if let Value::Array(items) = msg {
            if self.initialized && self.protocol_version >= STRUCTURED_CONTENT_MIN_VERSION {
                return Some(
                    RpcError::new(
                        JSONRPC_INVALID_REQUEST,
                        format!(
                            "JSON-RPC batch requests are not supported in MCP {}",
                            self.protocol_version
                        ),
                    )
                    .into_response(&Value::Null),
                );
            }
            if items.is_empty() {
                return Some(
                    RpcError::new(JSONRPC_INVALID_REQUEST, "empty JSON-RPC batch")
                        .into_response(&Value::Null),
                );
            }
            let responses: Vec<Value> = items
                .iter()
                .filter_map(|item| self.handle_single_message(item))
                .collect();
            return (!responses.is_empty()).then_some(Value::Array(responses));
        }
        self.handle_single_message(msg)
    }

    fn handle_single_message(&mut self, msg: &Value) -> Option<Value> {
        let id = msg.get("id").cloned();
        let Some(method) = msg.get("method").and_then(Value::as_str) else {
            return Some(
                RpcError::new(JSONRPC_INVALID_REQUEST, "missing JSON-RPC `method`")
                    .into_response(id.as_ref().unwrap_or(&Value::Null)),
            );
        };

        let req_id = id?;

        let params = msg.get("params");
        let outcome = match method {
            "initialize" => self.handle_initialize(params),
            "ping" => Ok(json!({})),
            "tools/list" => Ok(json!({ "tools": self.list_tool_schemas() })),
            "tools/call" => self.handle_tools_call(params),
            "shutdown" => Ok(Value::Null),
            _ => Err(RpcError::new(
                JSONRPC_METHOD_NOT_FOUND,
                format!("method not found: {method}"),
            )),
        };

        Some(match outcome {
            Ok(result) => json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": result,
            }),
            Err(err) => err.into_response(&req_id),
        })
    }

    fn list_tool_schemas(&self) -> Value {
        let mut tools = match tool_schemas() {
            Value::Array(items) => items,
            _ => Vec::new(),
        };
        for dyn_tool in &self.custom_tools {
            tools.push(dyn_tool.schema.clone());
        }
        Value::Array(tools)
    }

    fn load_pinned_spec_bundle(
        &self,
        spec_path: &Path,
        is_reload: bool,
    ) -> Result<PinnedSpecBundle, RpcError> {
        let map_err = |e: CliError| {
            let msg = e.to_string();
            if msg.contains("escapes configured `--workspace-root`") {
                RpcError::invalid_params(msg)
            } else if is_reload {
                RpcError::spec_drift(json!({
                    "pinned_digest": self.pinned_digest,
                    "error": msg,
                }))
            } else {
                RpcError::new(JSONRPC_INTERNAL_ERROR, msg)
            }
        };
        let loaded = load_spec_engine_with_options_confined(
            spec_path,
            self.args.grammar.as_deref(),
            self.args.handler.as_deref(),
            self.args.sandbox,
            self.args.wasm_fuel,
            self.args.wasm_max_memory_bytes,
            self.pinned_spec_confined_root.as_deref(),
        )
        .map_err(map_err)?;
        let (custom_tools, custom_tool_files) =
            discover_custom_mcp_tools_confined(spec_path, self.pinned_spec_confined_root.as_deref())
                .map_err(map_err)?;
        let spec_digest = compute_effective_spec_digest(
            &loaded.fingerprint.spec_digest,
            &custom_tools,
            &custom_tool_files,
        );
        Ok(PinnedSpecBundle {
            loaded,
            custom_tools,
            custom_tool_files,
            spec_digest,
        })
    }

    fn handle_initialize(&mut self, params: Option<&Value>) -> Result<Value, RpcError> {
        let requested_version = params
            .and_then(|p| p.get("protocolVersion"))
            .and_then(Value::as_str);

        let mut meta = JsonMap::new();

        if let Some(spec_path) = self.args.spec.as_deref() {
            let bundle = self.load_pinned_spec_bundle(spec_path, false)?;
            let world1_digest = bundle.loaded.fingerprint.world1_digest.clone();
            meta.insert(
                "spec_digest".to_owned(),
                Value::String(bundle.spec_digest.clone()),
            );
            meta.insert("world1_digest".to_owned(), Value::String(world1_digest));
            self.pinned_digest = Some(bundle.spec_digest);
            self.loaded_spec = Some(bundle.loaded);
            self.custom_tools = bundle.custom_tools;
            self.custom_tool_files = bundle.custom_tool_files;
        } else {
            self.pinned_digest = None;
            self.loaded_spec = None;
            self.custom_tools.clear();
            self.custom_tool_files.clear();
        }

        self.protocol_version = negotiate_protocol_version(requested_version);
        self.initialized = true;

        Ok(json!({
            "protocolVersion": self.protocol_version,
            "capabilities": {
                "tools": { "listChanged": true }
            },
            "serverInfo": {
                "name": "kayo-mcp",
                "version": env!("CARGO_PKG_VERSION"),
            },
            "_meta": Value::Object(meta),
        }))
    }

    fn format_tool_ok(&self, payload: Value) -> Result<Value, RpcError> {
        let text = serde_json::to_string(&payload)
            .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?;
        let mut result = JsonMap::new();
        result.insert(
            "content".to_owned(),
            json!([{ "type": "text", "text": text }]),
        );
        if self.protocol_version >= STRUCTURED_CONTENT_MIN_VERSION {
            result.insert("structuredContent".to_owned(), payload);
        }
        result.insert("isError".to_owned(), Value::Bool(false));
        if let Some(digest) = &self.pinned_digest {
            result.insert("_meta".to_owned(), json!({ "spec_digest": digest }));
        }
        Ok(Value::Object(result))
    }

    fn handle_tools_call(&mut self, params: Option<&Value>) -> Result<Value, RpcError> {
        if !self.initialized {
            return Err(RpcError::new(
                MCP_SERVER_NOT_INITIALIZED,
                "server not initialized: call `initialize` before `tools/call`",
            ));
        }

        let params_obj = params
            .and_then(Value::as_object)
            .ok_or_else(|| RpcError::invalid_params("`tools/call` params must be a JSON object"))?;
        let name = params_obj
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| RpcError::invalid_params("`tools/call` requires string `name`"))?;
        let empty = JsonMap::new();
        let arguments = match params_obj.get("arguments") {
            None | Some(Value::Null) => &empty,
            Some(Value::Object(map)) => map,
            Some(_) => {
                return Err(RpcError::invalid_params(
                    "`tools/call` `arguments` must be a JSON object",
                ));
            }
        };

        if is_trace_mcp_tool(name) {
            validate_tool_arguments(name, arguments)?;
            self.verify_spec_pin(arguments)?;
            return self.handle_trace_tool_call(name, arguments);
        }

        if is_builtin_mcp_tool(name) {
            validate_tool_arguments(name, arguments)?;
            self.verify_spec_pin(arguments)?;
            let inspect_args = self.build_inspect_args(name, arguments)?;
            if let Some(loaded) = self.loaded_spec.as_mut() {
                loaded
                    .reset_stateful_engine()
                    .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?;
            }

            return match inspect_cmd::inspect_report_json_with_loaded(
                &inspect_args,
                self.loaded_spec.as_mut(),
            ) {
                Ok((_clean, payload)) => self.format_tool_ok(payload),
                Err(err) => {
                    let text = err.to_string();
                    if text.contains("escapes configured `--workspace-root`") {
                        return Err(RpcError::invalid_params(text));
                    }
                    Ok(json!({
                        "content": [{ "type": "text", "text": text }],
                        "isError": true,
                    }))
                }
            };
        }

        self.verify_spec_pin(arguments)?;
        self.call_dynamic_tool(name, arguments)
    }

    fn call_dynamic_tool(
        &self,
        name: &str,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Value, RpcError> {
        let Some(dyn_tool) = self.custom_tools.iter().find(|t| t.mcp_name == name) else {
            return Err(RpcError::invalid_params(format!("unknown tool `{name}`")));
        };

        for key in arguments.keys() {
            let k = key.as_str();
            if k == "expected_spec_digest" || k == "allow_reload" {
                continue;
            }
            if k == "tapes" && !dyn_tool.stateless {
                continue;
            }
            if !dyn_tool.params.iter().any(|(pname, _)| pname == k) {
                return Err(RpcError::invalid_params(format!(
                    "unknown argument `{key}` for tool `{name}`"
                )));
            }
        }

        let mut positional = Vec::with_capacity(dyn_tool.params.len());
        for (pname, is_optional) in &dyn_tool.params {
            if let Some(val) = arguments.get(pname) {
                positional.push(val.clone());
            } else if *is_optional {
                positional.push(Value::Null);
            } else {
                return Err(RpcError::invalid_params(format!(
                    "missing required argument `{pname}` for tool `{name}`"
                )));
            }
        }

        let tapes_val = if dyn_tool.stateless {
            None
        } else {
            match arguments.get("tapes") {
                None | Some(Value::Null) => None,
                Some(v @ Value::Object(_)) => Some(v),
                Some(_) => {
                    return Err(RpcError::invalid_params(
                        "argument `tapes` must be a JSON object",
                    ));
                }
            }
        };

        let tool_sandbox = match self.args.sandbox {
            IdeSandbox::Core => ToolSandbox::Core,
            IdeSandbox::Wasm => ToolSandbox::Wasm,
            IdeSandbox::Native => ToolSandbox::Auto,
        };

        let wasm_limits = (self.args.wasm_fuel.is_some()
            || self.args.wasm_max_memory_bytes.is_some())
        .then_some(WasmToolLimits {
            fuel: self.args.wasm_fuel,
            max_memory_bytes: self.args.wasm_max_memory_bytes,
        });

        match call_tool_rule_with_wasm_limits(
            &dyn_tool.handler,
            &dyn_tool.rule_name,
            &Value::Array(positional),
            tapes_val,
            tool_sandbox,
            NormativeLimits::DEFAULT,
            wasm_limits,
        ) {
            Ok(outcome) => {
                let mut payload = JsonMap::new();
                payload.insert(
                    "tool".to_owned(),
                    Value::String(dyn_tool.handler.info.tool.clone()),
                );
                payload.insert(
                    "handler".to_owned(),
                    Value::String(dyn_tool.handler.info.handler.clone()),
                );
                payload.insert("rule".to_owned(), Value::String(dyn_tool.rule_name.clone()));
                payload.insert("backend".to_owned(), Value::String(outcome.backend));
                payload.insert("result".to_owned(), outcome.result);
                if let Some(next_tapes) = outcome.next_tapes {
                    payload.insert("next_tapes".to_owned(), next_tapes);
                }
                self.format_tool_ok(Value::Object(payload))
            }
            Err(err) => Ok(json!({
                "content": [{ "type": "text", "text": err.to_string() }],
                "isError": true,
            })),
        }
    }

    fn verify_spec_pin(&mut self, arguments: &JsonMap<String, Value>) -> Result<(), RpcError> {
        let expected = opt_str(arguments, "expected_spec_digest")?;
        let allow_reload = opt_bool(arguments, "allow_reload")?.unwrap_or(false);

        let Some(spec_path) = self.args.spec.as_deref() else {
            if let Some(exp) = expected {
                return Err(RpcError::spec_drift(json!({
                    "pinned_digest": Value::Null,
                    "expected_spec_digest": exp,
                })));
            }
            return Ok(());
        };

        // Fast single-pass on-disk hash check against the cached LoadedSpecEngine fingerprint
        // and any discovered custom [tools] files.
        if let (Some(loaded), Some(pinned)) = (self.loaded_spec.as_ref(), self.pinned_digest.as_ref())
            && loaded.fingerprint.is_unchanged_on_disk()
            && custom_tool_files_unchanged(&self.custom_tool_files)
        {
            if let Some(exp) = expected
                && exp != pinned.as_str()
            {
                return Err(RpcError::spec_drift(json!({
                    "pinned_digest": pinned,
                    "expected_spec_digest": exp,
                })));
            }
            return Ok(());
        }

        // On-disk files changed (or engine not yet cached): reject unless allow_reload is true.
        if !allow_reload
            && let Some(pinned) = self.pinned_digest.as_deref()
        {
            return Err(RpcError::spec_drift(json!({
                "pinned_digest": pinned,
                "reason": "on-disk specification files changed since session pin",
            })));
        }

        let bundle = self.load_pinned_spec_bundle(spec_path, true)?;

        if let Some(exp) = expected
            && exp != bundle.spec_digest.as_str()
        {
            return Err(RpcError::spec_drift(json!({
                "pinned_digest": bundle.spec_digest,
                "expected_spec_digest": exp,
            })));
        }

        let tools_changed = self.custom_tools.len() != bundle.custom_tools.len()
            || self
                .custom_tools
                .iter()
                .zip(&bundle.custom_tools)
                .any(|(old, new)| old.mcp_name != new.mcp_name || old.schema != new.schema);

        self.pinned_digest = Some(bundle.spec_digest);
        self.loaded_spec = Some(bundle.loaded);
        self.custom_tools = bundle.custom_tools;
        self.custom_tool_files = bundle.custom_tool_files;
        if tools_changed {
            self.pending_notifications.push(json!({
                "jsonrpc": "2.0",
                "method": "notifications/tools/list_changed",
            }));
        }
        Ok(())
    }

    fn confine_path(&self, raw: PathBuf) -> Result<PathBuf, RpcError> {
        let Some(root) = self.workspace_root.as_deref() else {
            return Ok(raw);
        };
        let joined = if raw.is_absolute() {
            raw
        } else {
            root.join(&raw)
        };

        if let Ok(canon) = fs::canonicalize(&joined) {
            if canon.starts_with(root) {
                return Ok(canon);
            }
            return Err(RpcError::invalid_params(format!(
                "path `{}` escapes configured `--workspace-root`",
                joined.display()
            )));
        }

        // Target does not exist yet: normalize lexically and check nearest existing ancestor.
        let normalized = normalize_lexical(&joined);
        if !normalized.starts_with(root) {
            return Err(RpcError::invalid_params(format!(
                "path `{}` escapes configured `--workspace-root`",
                joined.display()
            )));
        }
        let mut cursor = normalized.as_path();
        while !cursor.exists() {
            let Some(parent) = cursor.parent() else {
                break;
            };
            cursor = parent;
        }
        if let Ok(canon_ancestor) = fs::canonicalize(cursor)
            && !canon_ancestor.starts_with(root)
        {
            return Err(RpcError::invalid_params(format!(
                "path `{}` escapes configured `--workspace-root` via symlink",
                joined.display()
            )));
        }
        Ok(normalized)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "maps all 6 MCP tools to confined InspectArgs with sandbox forwarding"
    )]
    fn build_inspect_args(
        &self,
        tool: &str,
        arguments: &JsonMap<String, Value>,
    ) -> Result<InspectArgs, RpcError> {
        let spec = self.args.spec.clone();
        let grammar = self.args.grammar.clone();
        let handler = self.args.handler.clone();
        let sandbox = self.args.sandbox;
        let wasm_fuel = self.args.wasm_fuel;
        let wasm_max_memory_bytes = self.args.wasm_max_memory_bytes;
        let workspace_root = self.workspace_root.clone();

        match tool {
            "kayo_capabilities" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?
                    .map(|p| self.confine_path(p))
                    .transpose()?,
                capabilities: true,
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
                ..InspectArgs::default()
            }),
            "kayo_inspect" => {
                let prove = opt_bool(arguments, "prove")?.unwrap_or(false);
                let bounded_rlimit = if prove {
                    Some(parse_bounded_rlimit(arguments)?)
                } else {
                    if arguments.contains_key("rlimit") {
                        let _ = parse_bounded_rlimit(arguments)?;
                    }
                    None
                };
                Ok(InspectArgs {
                    file: Some(self.confine_path(req_path(arguments, "file")?)?),
                    diagnostics: opt_bool(arguments, "diagnostics")?.unwrap_or(false),
                    symbols: opt_bool(arguments, "symbols")?.unwrap_or(false),
                    at: opt_str(arguments, "at")?.map(str::to_owned),
                    blast_radius: opt_str(arguments, "blast_radius")?.map(str::to_owned),
                    prove,
                    rlimit: bounded_rlimit,
                    spec,
                    grammar,
                    handler,
                    sandbox,
                    wasm_fuel,
                    wasm_max_memory_bytes,
                    workspace_root,
                    ..InspectArgs::default()
                })
            }
            "kayo_symbol" => Ok(InspectArgs {
                file: Some(self.confine_path(req_path(arguments, "file")?)?),
                symbol: Some(req_str(arguments, "symbol")?.to_owned()),
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
                ..InspectArgs::default()
            }),
            "kayo_query" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?
                    .map(|p| self.confine_path(p))
                    .transpose()?,
                query: Some(req_str(arguments, "query")?.to_owned()),
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
                ..InspectArgs::default()
            }),
            "kayo_try_law" => Ok(InspectArgs {
                file: opt_path(arguments, "file")?
                    .map(|p| self.confine_path(p))
                    .transpose()?,
                try_law: Some(req_str(arguments, "law_expr")?.to_owned()),
                rlimit: Some(parse_bounded_rlimit(arguments)?),
                spec,
                grammar,
                handler,
                sandbox,
                wasm_fuel,
                wasm_max_memory_bytes,
                workspace_root,
                ..InspectArgs::default()
            }),
            "kayo_diff_spec" => {
                let candidate_new = opt_path(arguments, "new_spec")?
                    .map(|p| self.confine_path(p))
                    .transpose()?;
                let effective_spec = match (spec, candidate_new) {
                    (Some(pinned), Some(candidate)) => {
                        if !paths_refer_to_same_spec(&pinned, &candidate) {
                            return Err(RpcError::invalid_params(
                                "`new_spec` conflicts with server-pinned `--spec`",
                            ));
                        }
                        Some(pinned)
                    }
                    (Some(pinned), None) => Some(pinned),
                    (None, Some(candidate)) => Some(candidate),
                    (None, None) => None,
                };
                Ok(InspectArgs {
                    diff_spec: Some(self.confine_path(req_path(arguments, "old_spec")?)?),
                    corpus: Some(self.confine_path(req_path(arguments, "corpus")?)?),
                    spec: effective_spec,
                    grammar,
                    handler,
                    sandbox,
                    wasm_fuel,
                    wasm_max_memory_bytes,
                    workspace_root,
                    ..InspectArgs::default()
                })
            }
            _ => Err(RpcError::invalid_params(format!("unknown tool `{tool}`"))),
        }
    }

    fn load_trace_spec(
        &mut self,
        spec_arg: Option<PathBuf>,
    ) -> Result<Option<Arc<CoreProgram>>, RpcError> {
        if let Some(raw) = spec_arg {
            let confined = self.confine_path(raw)?;
            if let (Some(pinned), Some(loaded)) =
                (self.args.spec.as_deref(), self.loaded_spec.as_ref())
                && paths_refer_to_same_spec(pinned, &confined)
            {
                return Ok(Some(Arc::clone(&loaded.core)));
            }
            return self
                .spec_cache
                .get_or_load(&confined, self.workspace_root.as_deref())
                .map(Some);
        }
        if let Some(loaded) = self.loaded_spec.as_ref() {
            return Ok(Some(Arc::clone(&loaded.core)));
        }
        if let Some(pinned) = self.args.spec.as_deref() {
            return self
                .spec_cache
                .get_or_load(pinned, self.pinned_spec_confined_root.as_deref())
                .map(Some);
        }
        Ok(None)
    }

    fn handle_trace_tool_call(
        &mut self,
        name: &str,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Value, RpcError> {
        let trace_path = self.confine_path(req_path(arguments, "trace_path")?)?;
        let max_bytes = parse_bounded_trace_max_bytes(arguments)?;

        let result: Result<Value, String> = match name {
            "kayo_trace_summary" => self.call_trace_summary(&trace_path, arguments)?,
            "kayo_trace_bisect" => self.call_trace_bisect(&trace_path, arguments)?,
            "kayo_trace_watch" => self.call_trace_watch(&trace_path, arguments)?,
            "kayo_trace_step" => self.call_trace_step(&trace_path, arguments)?,
            "kayo_trace_replay_probe" => self.call_trace_replay_probe(&trace_path, arguments)?,
            _ => return Err(RpcError::invalid_params(format!("unknown tool `{name}`"))),
        };

        match result {
            Ok(payload) => {
                let bounded = bound_trace_payload(payload, max_bytes)?;
                self.format_tool_ok(bounded)
            }
            Err(err) => Ok(json!({
                "content": [{ "type": "text", "text": err }],
                "isError": true,
            })),
        }
    }

    fn call_trace_summary(
        &mut self,
        trace_path: &Path,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Result<Value, String>, RpcError> {
        let mode_str = opt_str(arguments, "mode")?.unwrap_or("overview");
        let start = opt_u64(arguments, "start")?;
        let end = opt_u64(arguments, "end")?;
        Ok(self.trace_cache.with_engine(trace_path, |engine| {
            let mode = match mode_str {
                "overview" => SummaryMode::Overview,
                "incarnations" => SummaryMode::Incarnations,
                "phases" => SummaryMode::Phases,
                "rules" => SummaryMode::Rules,
                "window" => SummaryMode::Window {
                    start: start.unwrap_or(0),
                    end: end.unwrap_or_else(|| engine.total_steps().saturating_sub(1)),
                },
                other => {
                    return Err(format!(
                        "invalid summary mode `{other}`: expected overview|incarnations|phases|rules|window"
                    ));
                }
            };
            let summary = engine.summarize(mode).map_err(|e| e.to_string())?;
            serde_json::to_value(summary).map_err(|e| e.to_string())
        }))
    }

    fn call_trace_bisect(
        &mut self,
        trace_path: &Path,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Result<Value, String>, RpcError> {
        let pred_val = arguments.get("predicate").ok_or_else(|| {
            RpcError::invalid_params("missing required argument `predicate` (object or expression string)")
        })?;
        let predicate: TracePredicate = match pred_val {
            Value::String(expr) => {
                let trimmed = expr.trim();
                if trimmed.is_empty() {
                    return Err(RpcError::invalid_params(
                        "`predicate` expression string cannot be empty",
                    ));
                }
                TracePredicate::KayoQuery {
                    expr: trimmed.to_owned(),
                    max_fuel: None,
                }
            }
            _ => serde_json::from_value(pred_val.clone()).map_err(|e| {
                RpcError::invalid_params(format!(
                    "invalid `predicate` JSON AST: {e} (supported ops: eq, ne, lt, le, gt, ge, contains, changed, rule_is, incarnation_is, and, or, not, kayo_query; or pass a Kayo boolean expression string)"
                ))
            })?,
        };
        let mode_str = opt_str(arguments, "mode")?.unwrap_or("monotone");
        let mode = match mode_str {
            "monotone" | "monotone_bisect" => BisectMode::MonotoneBisect,
            "first" | "first_match" => BisectMode::FirstMatch,
            "last" | "last_match" => BisectMode::LastMatch,
            other => {
                return Err(RpcError::invalid_params(format!(
                    "invalid bisect mode `{other}`: expected monotone|first|last"
                )));
            }
        };
        let start = opt_u64(arguments, "start")?;
        let end = opt_u64(arguments, "end")?;
        let spec_core = self.load_trace_spec(opt_path(arguments, "spec_path")?)?;
        Ok(self.trace_cache.with_engine(trace_path, |engine| {
            let range = match (start, end) {
                (Some(s), Some(e)) => Some((s, e)),
                (Some(s), None) => Some((s, engine.total_steps().saturating_sub(1))),
                (None, Some(e)) => Some((0, e)),
                (None, None) => None,
            };
            let res = engine
                .bisect_with_program(mode, &predicate, range, spec_core.as_deref())
                .map_err(|e| e.to_string())?;
            serde_json::to_value(res).map_err(|e| e.to_string())
        }))
    }

    fn call_trace_watch(
        &mut self,
        trace_path: &Path,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Result<Value, String>, RpcError> {
        let dim_path = req_str(arguments, "dim_path")?.to_owned();
        let from_step = req_u64(arguments, "from_step")?;
        let dir_str = opt_str(arguments, "direction")?.unwrap_or("backward");
        let direction = match dir_str {
            "backward" => WatchDirection::Backward,
            "forward" => WatchDirection::Forward,
            other => {
                return Err(RpcError::invalid_params(format!(
                    "invalid watch direction `{other}`: expected backward|forward"
                )));
            }
        };
        Ok(self.trace_cache.with_engine(trace_path, |engine| {
            let res = engine
                .watch(&dim_path, from_step, direction)
                .map_err(|e| e.to_string())?;
            serde_json::to_value(res).map_err(|e| e.to_string())
        }))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "handles step inspection plus optional why_value, why_not, and thin_slice diagnostics"
    )]
    fn call_trace_step(
        &mut self,
        trace_path: &Path,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Result<Value, String>, RpcError> {
        let step = req_u64(arguments, "step")?;
        let diff_only = opt_bool(arguments, "diff_only")?.unwrap_or(false);
        let include_unchanged_keys =
            opt_bool(arguments, "include_unchanged_keys")?.unwrap_or(false);
        let why_value_dim = opt_str(arguments, "why_value_dim")?.map(str::to_owned);
        let why_not = opt_str(arguments, "why_not_rule")?.map(str::to_owned);
        let slice_dim = opt_str(arguments, "slice_dim")?.map(str::to_owned);
        let include_explanatory = opt_bool(arguments, "include_explanatory")?.unwrap_or(false);
        let max_depth = opt_u64(arguments, "max_depth")?
            .map_or(16, |v| usize::try_from(v).unwrap_or(MAX_MCP_SLICE_DEPTH))
            .min(MAX_MCP_SLICE_DEPTH);
        let max_nodes = opt_u64(arguments, "max_nodes")?
            .map_or(64, |v| usize::try_from(v).unwrap_or(MAX_MCP_SLICE_NODES))
            .min(MAX_MCP_SLICE_NODES);
        let machine_override = opt_str(arguments, "machine")?.map(str::to_owned);
        let needs_spec = why_not.is_some()
            || slice_dim.is_some()
            || why_value_dim.is_some()
            || arguments.contains_key("spec_path");
        let spec_core = if needs_spec {
            self.load_trace_spec(opt_path(arguments, "spec_path")?)?
        } else {
            None
        };

        Ok(self.trace_cache.with_engine(trace_path, |engine| {
            let inspected = engine
                .inspect_step(step, diff_only, include_unchanged_keys)
                .map_err(|e| e.to_string())?;
            let mut payload = serde_json::to_value(inspected).map_err(|e| e.to_string())?;
            let step_usize = usize::try_from(step)
                .map_err(|_| format!("step {step} exceeds platform usize"))?;

            if let Some(obj) = payload.as_object_mut() {
                if let Some(dim) = why_value_dim.as_deref() {
                    if let Some(core) = spec_core.as_deref() {
                        let m = engine
                            .resolve_target_machine_with_fallback(
                                core,
                                machine_override.as_deref(),
                                true,
                            )
                            .map_err(|e| e.to_string())?;
                        let wv = why_value(engine, core, &m.name, step_usize, dim)
                            .map_err(|e| e.to_string())?;
                        obj.insert(
                            "why_value".to_owned(),
                            serde_json::to_value(wv).map_err(|e| e.to_string())?,
                        );
                    } else {
                        let w = engine
                            .watch(dim, step, WatchDirection::Backward)
                            .map_err(|e| e.to_string())?;
                        obj.insert(
                            "why_value".to_owned(),
                            json!({
                                "queried_step": step,
                                "dim_path": dim,
                                "defining_step": w.match_step.unwrap_or(0),
                                "rule": w.rule,
                                "old_value": w.before_value,
                                "new_value": w.after_value,
                            }),
                        );
                    }
                }

                if let Some(rule_name) = why_not.as_deref() {
                    let core = spec_core.as_deref().ok_or_else(|| {
                        "`why_not_rule` requires `spec_path` (or server `--spec`)".to_owned()
                    })?;
                    let m = engine
                        .resolve_target_machine_with_fallback(
                            core,
                            machine_override.as_deref(),
                            true,
                        )
                        .map_err(|e| e.to_string())?;
                    let wn = why_not_rule(engine, core, &m.name, step_usize, rule_name)
                        .map_err(|e| e.to_string())?;
                    obj.insert(
                        "why_not".to_owned(),
                        serde_json::to_value(wn).map_err(|e| e.to_string())?,
                    );
                }

                if let Some(dim) = slice_dim.as_deref() {
                    let core = spec_core.as_deref().ok_or_else(|| {
                        "`slice_dim` requires `spec_path` (or server `--spec`)".to_owned()
                    })?;
                    let m = engine
                        .resolve_target_machine_with_fallback(
                            core,
                            machine_override.as_deref(),
                            true,
                        )
                        .map_err(|e| e.to_string())?;
                    let opts = ThinSliceOptions {
                        max_depth,
                        max_nodes,
                        include_explanatory,
                    };
                    let sl = thin_slice(engine, core, &m.name, step_usize, dim, &opts)
                        .map_err(|e| e.to_string())?;
                    obj.insert(
                        "slice".to_owned(),
                        serde_json::to_value(sl).map_err(|e| e.to_string())?,
                    );
                }
            }

            Ok(payload)
        }))
    }

    fn call_trace_replay_probe(
        &mut self,
        trace_path: &Path,
        arguments: &JsonMap<String, Value>,
    ) -> Result<Result<Value, String>, RpcError> {
        let fork_at = req_u64(arguments, "fork_at")?;
        let machine_override = opt_str(arguments, "machine")?.map(str::to_owned);
        let guided = opt_bool(arguments, "guided")?.unwrap_or(false);
        let max_steps = match opt_u64(arguments, "max_steps")? {
            None => DEFAULT_MCP_PROBE_STEPS,
            Some(0) => {
                return Err(RpcError::invalid_params("`max_steps` must be >= 1"));
            }
            Some(n) => n.min(MAX_MCP_PROBE_STEPS),
        };
        let max_work_steps = match opt_u64(arguments, "max_work_steps")? {
            None => DEFAULT_MCP_PROBE_WORK_STEPS,
            Some(0) => {
                return Err(RpcError::invalid_params("`max_work_steps` must be >= 1"));
            }
            Some(n) => n.min(MAX_MCP_PROBE_WORK_STEPS),
        };
        let tape_overrides = match arguments.get("tape_overrides") {
            None | Some(Value::Null) => BTreeMap::new(),
            Some(Value::Object(map)) => {
                if map.len() > MAX_MCP_TAPE_OVERRIDES {
                    return Err(RpcError::invalid_params(format!(
                        "`tape_overrides` has {} entries, exceeding maximum {MAX_MCP_TAPE_OVERRIDES}",
                        map.len()
                    )));
                }
                map.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
            }
            Some(_) => {
                return Err(RpcError::invalid_params(
                    "`tape_overrides` must be a JSON object",
                ));
            }
        };
        let state_override = match arguments.get("state_override") {
            None | Some(Value::Null) => None,
            Some(v) => Some(v.clone()),
        };
        let actions: Vec<ProbeAction> = match arguments.get("actions") {
            None | Some(Value::Null) => Vec::new(),
            Some(val @ Value::Array(arr)) => {
                if arr.len() > MAX_MCP_PROBE_ACTIONS {
                    return Err(RpcError::invalid_params(format!(
                        "`actions` has {} items, exceeding maximum {MAX_MCP_PROBE_ACTIONS}",
                        arr.len()
                    )));
                }
                serde_json::from_value(val.clone())
                    .map_err(|e| RpcError::invalid_params(format!("invalid `actions`: {e}")))?
            }
            Some(_) => {
                return Err(RpcError::invalid_params("`actions` must be a JSON array"));
            }
        };
        let spec_core = self
            .load_trace_spec(opt_path(arguments, "spec_path")?)?
            .ok_or_else(|| {
                RpcError::invalid_params(
                    "`kayo_trace_replay_probe` requires `spec_path` (or server `--spec`)",
                )
            })?;

        let host_budget = HostBudgetLimits {
            max_bytes: MCP_PROBE_MAX_HEAP_BYTES,
            max_limbs: MCP_PROBE_MAX_LIMBS,
            work_steps: max_work_steps,
            ..HostBudgetLimits::default()
        };
        Ok(self.trace_cache.with_engine(trace_path, |engine| {
            let resolved_machine = engine
                .resolve_target_machine_with_fallback(
                    &spec_core,
                    machine_override.as_deref(),
                    true,
                )
                .map_err(|e| e.to_string())?;
            let opts = ReplayProbeOptions {
                fork_at,
                machine: Some(resolved_machine.name.clone()),
                tape_overrides,
                state_override,
                actions,
                guided_by_remaining_trace: guided,
                max_steps,
                host_budget: Some(host_budget),
                ..ReplayProbeOptions::default()
            };
            let res = engine
                .replay_probe(&spec_core, &opts, None)
                .map_err(|e| e.to_string())?;
            serde_json::to_value(res).map_err(|e| e.to_string())
        }))
    }
}

fn is_trace_mcp_tool(tool: &str) -> bool {
    matches!(
        tool,
        "kayo_trace_summary"
            | "kayo_trace_bisect"
            | "kayo_trace_watch"
            | "kayo_trace_step"
            | "kayo_trace_replay_probe"
    )
}

fn load_trace_spec_confined(
    spec_path: &Path,
    confined_root: Option<&Path>,
) -> Result<(CoreProgram, Vec<PathBuf>), RpcError> {
    let map_err = |msg: String| {
        if msg.contains("escapes configured `--workspace-root`")
            || msg.contains("escapes confined root")
        {
            RpcError::invalid_params(msg)
        } else {
            RpcError::new(JSONRPC_INTERNAL_ERROR, msg)
        }
    };
    let mut dep_files: Vec<PathBuf> = Vec::new();
    let entry_path = if spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"))
    {
        let manifest_path = if spec_path.is_dir() {
            spec_path.join("kayo.toml")
        } else {
            spec_path.to_path_buf()
        };
        check_spec_path_confined(&manifest_path, confined_root)?;
        if let Ok(canon_manifest) = fs::canonicalize(&manifest_path) {
            dep_files.push(canon_manifest);
        }
        let manifest_bytes =
            read_bounded_bytes(&manifest_path).map_err(|e| map_err(e.to_string()))?;
        let manifest_str = String::from_utf8(manifest_bytes)
            .map_err(|e| map_err(format!("kayo.toml is not valid UTF-8: {e}")))?;
        let root_dir = manifest_path
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let manifest = KayoManifest::parse(&manifest_str, root_dir)
            .map_err(|e| map_err(e.to_string()))?;
        let entry = manifest.entry_path();
        check_spec_path_confined(&entry, confined_root)?;
        entry
    } else {
        check_spec_path_confined(spec_path, confined_root)?;
        let mut cursor = spec_path.parent();
        let canon_root =
            confined_root.map(|r| fs::canonicalize(r).unwrap_or_else(|_| r.to_path_buf()));
        while let Some(dir) = cursor {
            if let Some(root) = canon_root.as_deref() {
                let Ok(canon_dir) = fs::canonicalize(dir) else {
                    break;
                };
                if !canon_dir.starts_with(root) {
                    break;
                }
            }
            let cand = dir.join("kayo.toml");
            if cand.is_file() {
                check_spec_path_confined(&cand, confined_root)?;
                if let Ok(canon_cand) = fs::canonicalize(&cand) {
                    dep_files.push(canon_cand);
                }
                break;
            }
            cursor = dir.parent();
        }
        spec_path.to_path_buf()
    };

    let (_, loaded_sources, core) = load_and_elaborate_with_sources_confined_and_mode(
        &entry_path,
        &BTreeMap::new(),
        confined_root,
        LoadMode::World1,
    )
    .map_err(|e| map_err(e.to_string()))?;

    for src in &loaded_sources {
        if src.file.as_os_str().is_empty() {
            continue;
        }
        check_spec_path_confined(&src.file, confined_root)?;
        if let Ok(canon) = fs::canonicalize(&src.file) {
            if let Some(parent) = canon.parent() {
                let maybe_manifest = parent.join("kayo.toml");
                if maybe_manifest.is_file()
                    && check_spec_path_confined(&maybe_manifest, confined_root).is_ok()
                    && let Ok(canon_m) = fs::canonicalize(&maybe_manifest)
                {
                    dep_files.push(canon_m);
                }
            }
            dep_files.push(canon);
        }
    }
    dep_files.sort();
    dep_files.dedup();
    Ok((core, dep_files))
}

fn trim_slice_structurally(obj: &mut JsonMap<String, Value>, max_bytes: usize) -> bool {
    let Some(Value::Object(slice_obj)) = obj.get_mut("slice") else {
        return false;
    };
    let mut trimmed = false;
    if let Some(Value::Array(edges)) = slice_obj.get_mut("edges")
        && !edges.is_empty()
    {
        let total_edges = edges.len();
        edges.truncate(total_edges.min(16));
        slice_obj.insert("edges_truncated".to_owned(), Value::Bool(true));
        slice_obj.insert("total_edges".to_owned(), json!(total_edges));
        trimmed = true;
    }
    if serde_json::to_string(obj).is_ok_and(|s| s.len() <= max_bytes) {
        return trimmed;
    }
    if let Some(Value::Object(slice_obj)) = obj.get_mut("slice") {
        if let Some(Value::Array(edges)) = slice_obj.get_mut("edges") {
            edges.clear();
        }
        if let Some(Value::Array(nodes)) = slice_obj.get_mut("nodes")
            && nodes.len() > 8
        {
            let total_nodes = nodes.len();
            nodes.truncate(8);
            slice_obj.insert("nodes_truncated".to_owned(), Value::Bool(true));
            slice_obj.insert("total_nodes".to_owned(), json!(total_nodes));
            trimmed = true;
        }
    }
    if serde_json::to_string(obj).is_ok_and(|s| s.len() <= max_bytes) {
        return trimmed;
    }
    if let Some(Value::Object(slice_obj)) = obj.get_mut("slice") {
        let node_count = slice_obj
            .get("nodes")
            .and_then(Value::as_array)
            .map_or(0, Vec::len);
        obj.insert(
            "slice".to_owned(),
            json!({
                "truncated": true,
                "omitted_for_budget": true,
                "nodes_before_omission": node_count,
                "hint": "re-run with smaller `max_depth`/`max_nodes` or `include_explanatory: false`",
            }),
        );
        return true;
    }
    trimmed
}

fn bound_trace_payload(mut payload: Value, max_bytes: usize) -> Result<Value, RpcError> {
    let encoded = serde_json::to_string(&payload)
        .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?;
    if encoded.len() <= max_bytes {
        return Ok(payload);
    }
    let total_bytes = encoded.len();
    if let Some(obj) = payload.as_object_mut()
        && trim_slice_structurally(obj, max_bytes)
    {
        obj.insert("truncated".to_owned(), Value::Bool(true));
        obj.insert("total_bytes".to_owned(), json!(total_bytes));
        obj.insert("max_bytes".to_owned(), json!(max_bytes));
        if serde_json::to_string(&payload).is_ok_and(|s| s.len() <= max_bytes) {
            return Ok(payload);
        }
    }
    let (mut shrunk, _) = truncate_json_strings(&payload, 256);
    if let Some(obj) = shrunk.as_object_mut() {
        obj.insert("truncated".to_owned(), Value::Bool(true));
        obj.insert("total_bytes".to_owned(), json!(total_bytes));
        obj.insert("max_bytes".to_owned(), json!(max_bytes));
    }
    if serde_json::to_string(&shrunk).is_ok_and(|s| s.len() <= max_bytes) {
        return Ok(shrunk);
    }
    let make_envelope = |preview: &str| {
        json!({
            "truncated": true,
            "total_bytes": total_bytes,
            "max_bytes": max_bytes,
            "preview": preview,
        })
    };
    let mut lo = 0_usize;
    let mut hi = encoded.len().min(max_bytes);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        let (prefix, _) = truncate_utf8_bytes(&encoded, mid);
        let candidate = make_envelope(prefix);
        let cand_len = serde_json::to_string(&candidate)
            .map_err(|e| RpcError::new(JSONRPC_INTERNAL_ERROR, e.to_string()))?
            .len();
        if cand_len <= max_bytes {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    let (best_prefix, _) = truncate_utf8_bytes(&encoded, lo);
    Ok(make_envelope(best_prefix))
}

fn parse_bounded_trace_max_bytes(map: &JsonMap<String, Value>) -> Result<usize, RpcError> {
    match opt_u64(map, "max_bytes")? {
        None => Ok(DEFAULT_TRACE_MAX_BYTES),
        Some(0) => Err(RpcError::invalid_params("`max_bytes` must be >= 1")),
        Some(n) => {
            let clamped = n.clamp(MIN_TRACE_MAX_BYTES as u64, MAX_TRACE_MAX_BYTES as u64);
            Ok(usize::try_from(clamped).unwrap_or(MAX_TRACE_MAX_BYTES))
        }
    }
}

fn is_builtin_mcp_tool(tool: &str) -> bool {
    matches!(
        tool,
        "kayo_capabilities"
            | "kayo_inspect"
            | "kayo_symbol"
            | "kayo_query"
            | "kayo_try_law"
            | "kayo_diff_spec"
    )
}

fn sanitize_mcp_tool_name(raw: &str) -> String {
    raw.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn custom_tool_files_unchanged(watched: &WatchedToolFiles) -> bool {
    for (path, expected) in &watched.files {
        let Ok(bytes) = fs::read(path) else {
            return false;
        };
        if blake3::hash(&bytes).as_bytes() != expected {
            return false;
        }
    }
    for path in &watched.absent_manifests {
        if path.exists() {
            return false;
        }
    }
    true
}

fn compute_effective_spec_digest(
    base_digest: &str,
    custom_tools: &[DynamicMcpTool],
    custom_tool_files: &WatchedToolFiles,
) -> String {
    if custom_tools.is_empty() && custom_tool_files.files.is_empty() {
        return base_digest.to_owned();
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-mcp:spec-with-custom-tools:v1\0");
    hasher.update(base_digest.as_bytes());
    hasher.update(&(custom_tool_files.files.len() as u64).to_le_bytes());
    for hash in custom_tool_files.files.values() {
        hasher.update(hash);
    }
    for t in custom_tools {
        hasher.update(b"\0");
        hasher.update(t.mcp_name.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

fn cap_mcp_tool_name(
    cand: &str,
    force_suffix: bool,
    tool: &str,
    handler: &str,
    rule: &str,
) -> String {
    if !force_suffix && cand.len() <= MAX_MCP_TOOL_NAME_LEN {
        return cand.to_owned();
    }
    let suffix = disambiguation_suffix(tool, handler, rule);
    let max_prefix = MAX_MCP_TOOL_NAME_LEN - 2 - suffix.len();
    let raw_prefix = if cand.len() > max_prefix {
        cand[..max_prefix].trim_end_matches('_')
    } else {
        cand
    };
    let prefix = if raw_prefix.is_empty() {
        "tool"
    } else {
        raw_prefix
    };
    format!("{prefix}__{suffix}")
}

fn disambiguation_suffix(tool: &str, handler: &str, rule: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-mcp:tool-disambig:v1\0");
    hasher.update(tool.as_bytes());
    hasher.update(b"\0");
    hasher.update(handler.as_bytes());
    hasher.update(b"\0");
    hasher.update(rule.as_bytes());
    let hex = hasher.finalize().to_hex();
    hex[..8].to_owned()
}

fn type_expr_to_json_schema(
    core: &CoreProgram,
    ty: &TypeExpr,
    type_label: Option<&str>,
    visiting: &mut BTreeSet<String>,
) -> Value {
    let mut schema = match ty {
        TypeExpr::Unit => json!({ "type": "null" }),
        TypeExpr::Bool => json!({ "type": "boolean" }),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 => {
            json!({ "type": "integer", "minimum": 0 })
        }
        TypeExpr::I64 | TypeExpr::Int => json!({ "type": "integer" }),
        TypeExpr::U256 => json!({ "type": ["integer", "string"] }),
        TypeExpr::F32 | TypeExpr::F64 => json!({ "type": "number" }),
        TypeExpr::Str => json!({ "type": "string" }),
        TypeExpr::Bytes => json!({
            "type": "array",
            "items": { "type": "integer", "minimum": 0, "maximum": 255 }
        }),
        TypeExpr::Option(inner) => {
            let inner_schema = type_expr_to_json_schema(core, inner, None, visiting);
            json!({ "anyOf": [inner_schema, { "type": "null" }] })
        }
        TypeExpr::List(inner) | TypeExpr::Set(inner) | TypeExpr::Trace(inner) => {
            let item_schema = type_expr_to_json_schema(core, inner, None, visiting);
            json!({ "type": "array", "items": item_schema })
        }
        TypeExpr::Tuple(_, _, _) => json!({ "type": "array" }),
        TypeExpr::Map(k, v) => {
            let val_schema = type_expr_to_json_schema(core, v, None, visiting);
            if matches!(k.as_ref(), TypeExpr::Str) {
                json!({ "type": "object", "additionalProperties": val_schema })
            } else {
                json!({ "type": "array" })
            }
        }
        TypeExpr::Named(name, _) => {
            if let Some(st) = core.structs.iter().find(|s| s.name == *name)
                && visiting.insert(st.name.clone())
            {
                let mut props = JsonMap::new();
                for f in &st.fields {
                    props.insert(
                        f.name.clone(),
                        type_expr_to_json_schema(core, &f.ty, None, visiting),
                    );
                }
                visiting.remove(&st.name);
                json!({ "type": "object", "properties": Value::Object(props) })
            } else {
                json!({})
            }
        }
        TypeExpr::Result(_, _)
        | TypeExpr::Pool(_)
        | TypeExpr::ConstNat(_)
        | TypeExpr::MachineStates(_, _) => json!({}),
    };
    if let Some(label) = type_label
        && let Some(obj) = schema.as_object_mut()
    {
        obj.insert(
            "description".to_owned(),
            Value::String(format!("Kayo parameter of type `{label}`.")),
        );
    }
    schema
}

fn build_dynamic_tool_schema(
    mcp_name: &str,
    source_handler_name: &str,
    core: &CoreProgram,
    rule: &ToolRuleInfo,
    custom_effects: &[&EffectContractId],
    stateless: bool,
    handler_name: &str,
) -> (Value, Vec<(String, bool)>) {
    let rule_decl = core
        .machines
        .iter()
        .find(|m| m.name == handler_name)
        .and_then(|m| {
            m.rules
                .iter()
                .find(|r| r.name == rule.name && r.else_of.is_none() && !r.is_autonomous())
        });
    let typed_params: Vec<(&str, &TypeExpr)> = rule_decl.map_or_else(Vec::new, |rd| {
        rd.input
            .iter()
            .chain(&rd.extra_inputs)
            .map(|(n, t)| (n.as_str(), t))
            .collect()
    });

    let mut prop_entries: Vec<(String, Value)> = Vec::with_capacity(rule.params.len() + 1);
    let mut required_names: Vec<String> = Vec::new();
    let mut param_meta: Vec<(String, bool)> = Vec::with_capacity(rule.params.len());

    for (idx, (pname, pty_str)) in rule.params.iter().enumerate() {
        let mut visiting = BTreeSet::new();
        let (schema, is_optional) = if let Some((_, ty)) = typed_params.get(idx) {
            (
                type_expr_to_json_schema(core, ty, Some(pty_str), &mut visiting),
                matches!(ty, TypeExpr::Option(_)),
            )
        } else {
            (
                json!({ "description": format!("Kayo parameter of type `{pty_str}`.") }),
                pty_str.starts_with("Option<"),
            )
        };
        if !is_optional {
            required_names.push(pname.clone());
        }
        param_meta.push((pname.clone(), is_optional));
        prop_entries.push((pname.clone(), schema));
    }

    if !stateless {
        prop_entries.push((
            "tapes".to_owned(),
            json!({
                "type": "object",
                "description": "Optional initial tape values for stateful handler execution."
            }),
        ));
    }

    let eff_desc = custom_effects
        .iter()
        .map(|e| {
            format!(
                "{}::{} (contract_digest: {})",
                e.package, e.effect, e.contract_digest
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let description = format!(
        "Invoke [tools] handler `{source_handler_name}::{}` -> `{}` implementing {eff_desc}.",
        rule.name, rule.ret_ty
    );

    let prop_refs: Vec<(&str, Value)> = prop_entries
        .iter()
        .map(|(k, v)| (k.as_str(), v.clone()))
        .collect();
    let req_refs: Vec<&str> = required_names.iter().map(String::as_str).collect();
    let schema = tool_def(mcp_name, &description, &prop_refs, &req_refs);
    (schema, param_meta)
}

#[expect(
    clippy::large_stack_frames,
    clippy::too_many_lines,
    reason = "discovers confined custom [tools] handlers, tracks watched module files, and builds dynamic MCP schemas"
)]
fn discover_custom_mcp_tools_confined(
    spec_path: &Path,
    confined_root: Option<&Path>,
) -> Result<(Vec<DynamicMcpTool>, WatchedToolFiles), CliError> {
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));
    if !is_manifest {
        return Ok((Vec::new(), WatchedToolFiles::default()));
    }
    let manifest_path = if spec_path.is_dir() {
        spec_path.join("kayo.toml")
    } else {
        spec_path.to_path_buf()
    };
    check_path_confined(&manifest_path, confined_root)?;
    let manifest_bytes = read_bounded_bytes(&manifest_path).map_err(|e| {
        CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
    })?;
    let manifest_str = String::from_utf8(manifest_bytes).map_err(|e| {
        CliError::InvalidArgument(format!(
            "spec `{}`: kayo.toml is not valid UTF-8: {e}",
            spec_path.display()
        ))
    })?;
    let root_dir = manifest_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let manifest = KayoManifest::parse(&manifest_str, root_dir)
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))?;
    if manifest.tools.is_empty() {
        return Ok((Vec::new(), WatchedToolFiles::default()));
    }

    let dep_manifests = collect_dep_manifest_bytes_confined(&manifest, confined_root, true)?;
    let mut watched_files = WatchedToolFiles::default();
    for (dep_path, bytes) in &dep_manifests {
        watched_files
            .files
            .insert(dep_path.clone(), *blake3::hash(bytes).as_bytes());
    }

    let mut raw_entries: Vec<(String, DiscoveredToolHandler, Vec<EffectContractId>, ToolRuleInfo)> =
        Vec::new();

    for (tool_name, tool_entry_path) in manifest.tool_entries() {
        check_path_confined(&tool_entry_path, confined_root)?;
        let sources = collect_tool_sources_confined(&tool_entry_path, confined_root)?;
        watched_files.files.extend(sources.module_files.clone());
        watched_files
            .absent_manifests
            .extend(sources.absent_manifests.iter().cloned());
        for (dep_path, bytes) in &sources.dep_manifests {
            watched_files
                .files
                .insert(dep_path.clone(), *blake3::hash(bytes).as_bytes());
        }
        let (program, core) = load_and_elaborate_with_mode_confined(
            &tool_entry_path,
            &sources.pinned,
            confined_root,
            LoadMode::Tool,
        )
        .map_err(|e| {
            CliError::InvalidArgument(format!(
                "spec `{}` (tool `{tool_name}`): {e}",
                spec_path.display()
            ))
        })?;
        let core = Arc::new(core);
        let handlers = extract_tool_handlers(&tool_name, &program, &core);

        for info in handlers {
            let custom_effects: Vec<EffectContractId> = info
                .effects
                .iter()
                .filter(|eff| !BUILTIN_IDE_EFFECTS.contains(&eff.effect.as_str()))
                .cloned()
                .collect();
            if custom_effects.is_empty() {
                continue;
            }

            let custom_eff_names: BTreeSet<&str> =
                custom_effects.iter().map(|e| e.effect.as_str()).collect();
            let mut custom_rule_names: BTreeSet<&str> = BTreeSet::new();
            for hook in &core.hooks {
                if hook.kind == IfaceKind::Effect {
                    let eff_src = core.decl_modules.source_name(&hook.name);
                    if custom_eff_names.contains(eff_src.as_ref()) {
                        for sig in &hook.fns {
                            custom_rule_names.insert(sig.name.as_str());
                        }
                    }
                }
            }

            let source_handler_name = core.decl_modules.source_name(&info.handler).into_owned();
            let rules_to_expose: Vec<ToolRuleInfo> = info
                .rules
                .iter()
                .filter(|r| custom_rule_names.is_empty() || custom_rule_names.contains(r.name.as_str()))
                .cloned()
                .collect();
            let discovered = DiscoveredToolHandler {
                info,
                core: Arc::clone(&core),
            };
            for rule in rules_to_expose {
                raw_entries.push((
                    source_handler_name.clone(),
                    discovered.clone(),
                    custom_effects.clone(),
                    rule,
                ));
            }
        }
    }

    if raw_entries.is_empty() {
        return Ok((Vec::new(), watched_files));
    }

    let mut base_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (src_h, _, _, rule) in &raw_entries {
        let base = sanitize_mcp_tool_name(&format!("tool__{src_h}__{}", rule.name));
        *base_name_counts.entry(base).or_insert(0) += 1;
    }

    let candidates: Vec<String> = raw_entries
        .iter()
        .map(|(src_h, discovered, _, rule)| {
            let base = sanitize_mcp_tool_name(&format!("tool__{src_h}__{}", rule.name));
            if base_name_counts.get(&base).copied().unwrap_or(0) > 1 {
                sanitize_mcp_tool_name(&format!(
                    "tool__{}__{src_h}__{}",
                    discovered.info.tool, rule.name
                ))
            } else {
                base
            }
        })
        .collect();
    let mut candidate_counts: BTreeMap<String, usize> = BTreeMap::new();
    for cand in &candidates {
        *candidate_counts.entry(cand.clone()).or_insert(0) += 1;
    }

    let mut tools = Vec::with_capacity(raw_entries.len());
    for ((src_h, discovered, custom_effects, rule), cand) in raw_entries.into_iter().zip(candidates)
    {
        let force_suffix = candidate_counts.get(cand.as_str()).copied().unwrap_or(0) > 1;
        let mcp_name = cap_mcp_tool_name(
            &cand,
            force_suffix,
            &discovered.info.tool,
            &discovered.info.handler,
            &rule.name,
        );
        let stateless = discovered.info.stateless;
        for (pname, _) in &rule.params {
            let is_reserved = pname == "expected_spec_digest"
                || pname == "allow_reload"
                || (!stateless && pname == "tapes");
            if is_reserved {
                return Err(CliError::InvalidArgument(format!(
                    "spec `{}`: dynamic MCP tool `{mcp_name}` (`{}::{}`) has parameter `{pname}` which collides with reserved MCP meta-parameter `{pname}`; rename the rule parameter",
                    spec_path.display(),
                    discovered.info.handler,
                    rule.name,
                )));
            }
        }
        let eff_refs: Vec<&EffectContractId> = custom_effects.iter().collect();
        let (schema, params) = build_dynamic_tool_schema(
            &mcp_name,
            &src_h,
            &discovered.core,
            &rule,
            &eff_refs,
            stateless,
            &discovered.info.handler,
        );
        tools.push(DynamicMcpTool {
            mcp_name,
            schema,
            handler: discovered,
            rule_name: rule.name,
            params,
            stateless,
        });
    }

    Ok((tools, watched_files))
}

fn negotiate_protocol_version(requested: Option<&str>) -> &'static str {
    if let Some(req) = requested
        && let Some(&matched) = SUPPORTED_MCP_PROTOCOL_VERSIONS
            .iter()
            .find(|&&supported| supported == req)
    {
        return matched;
    }
    DEFAULT_MCP_PROTOCOL_VERSION
}

fn validate_tool_arguments(
    tool: &str,
    arguments: &JsonMap<String, Value>,
) -> Result<(), RpcError> {
    let allowed: &[&str] = match tool {
        "kayo_capabilities" => &["file"],
        "kayo_inspect" => &[
            "file",
            "diagnostics",
            "symbols",
            "at",
            "blast_radius",
            "prove",
            "rlimit",
        ],
        "kayo_symbol" => &["file", "symbol"],
        "kayo_query" => &["file", "query"],
        "kayo_try_law" => &["file", "law_expr", "rlimit"],
        "kayo_diff_spec" => &["old_spec", "corpus", "new_spec"],
        "kayo_trace_summary" => &["trace_path", "mode", "start", "end", "max_bytes"],
        "kayo_trace_bisect" => &[
            "trace_path",
            "predicate",
            "mode",
            "spec_path",
            "start",
            "end",
            "max_bytes",
        ],
        "kayo_trace_watch" => &[
            "trace_path",
            "dim_path",
            "from_step",
            "direction",
            "max_bytes",
        ],
        "kayo_trace_step" => &[
            "trace_path",
            "step",
            "diff_only",
            "include_unchanged_keys",
            "why_value_dim",
            "why_not_rule",
            "slice_dim",
            "include_explanatory",
            "max_depth",
            "max_nodes",
            "spec_path",
            "machine",
            "max_bytes",
        ],
        "kayo_trace_replay_probe" => &[
            "trace_path",
            "fork_at",
            "spec_path",
            "machine",
            "tape_overrides",
            "state_override",
            "actions",
            "guided",
            "max_steps",
            "max_work_steps",
            "max_bytes",
        ],
        _ => return Err(RpcError::invalid_params(format!("unknown tool `{tool}`"))),
    };

    for key in arguments.keys() {
        let k = key.as_str();
        if k != "expected_spec_digest" && k != "allow_reload" && !allowed.contains(&k) {
            return Err(RpcError::invalid_params(format!(
                "unknown argument `{key}` for tool `{tool}`"
            )));
        }
    }
    Ok(())
}

fn paths_refer_to_same_spec(a: &Path, b: &Path) -> bool {
    let ca = fs::canonicalize(a).unwrap_or_else(|_| normalize_lexical(a));
    let cb = fs::canonicalize(b).unwrap_or_else(|_| normalize_lexical(b));
    ca == cb
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

enum ReadOutcome {
    Eof,
    Message(Value),
    ParseError(String),
    OversizedFrame(String),
}

fn read_mcp_message<R: BufRead>(reader: &mut R) -> Result<ReadOutcome, CliError> {
    Ok(
        match crate::jsonrpc_frame::read_mcp_frame(reader, MAX_MCP_FRAME_BYTES)? {
            crate::jsonrpc_frame::FrameReadOutcome::Eof
            | crate::jsonrpc_frame::FrameReadOutcome::TruncatedBody => ReadOutcome::Eof,
            crate::jsonrpc_frame::FrameReadOutcome::Message(val) => ReadOutcome::Message(val),
            crate::jsonrpc_frame::FrameReadOutcome::ParseError(err) => ReadOutcome::ParseError(err),
            crate::jsonrpc_frame::FrameReadOutcome::Oversized(msg)
            | crate::jsonrpc_frame::FrameReadOutcome::InvalidFrame(msg) => {
                ReadOutcome::OversizedFrame(msg)
            }
        },
    )
}

fn write_mcp_message<W: Write>(writer: &mut W, msg: &Value) -> Result<(), CliError> {
    let encoded = serde_json::to_string(msg)?;
    writer.write_all(encoded.as_bytes())?;
    writer.write_all(b"\n")?;
    writer.flush()?;
    Ok(())
}

fn req_str<'a>(map: &'a JsonMap<String, Value>, key: &str) -> Result<&'a str, RpcError> {
    map.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| RpcError::invalid_params(format!("missing required string argument `{key}`")))
}

fn opt_str<'a>(map: &'a JsonMap<String, Value>, key: &str) -> Result<Option<&'a str>, RpcError> {
    match map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => Ok(Some(s.as_str())),
        Some(_) => Err(RpcError::invalid_params(format!(
            "argument `{key}` must be a string"
        ))),
    }
}

fn opt_bool(map: &JsonMap<String, Value>, key: &str) -> Result<Option<bool>, RpcError> {
    match map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err(RpcError::invalid_params(format!(
            "argument `{key}` must be a boolean"
        ))),
    }
}

fn req_u64(map: &JsonMap<String, Value>, key: &str) -> Result<u64, RpcError> {
    map.get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            RpcError::invalid_params(format!(
                "missing required non-negative integer argument `{key}`"
            ))
        })
}

fn opt_u64(map: &JsonMap<String, Value>, key: &str) -> Result<Option<u64>, RpcError> {
    match map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Number(n)) => n.as_u64().map(Some).ok_or_else(|| {
            RpcError::invalid_params(format!("argument `{key}` must be a non-negative integer"))
        }),
        Some(_) => Err(RpcError::invalid_params(format!(
            "argument `{key}` must be a non-negative integer"
        ))),
    }
}

fn req_path(map: &JsonMap<String, Value>, key: &str) -> Result<PathBuf, RpcError> {
    Ok(PathBuf::from(req_str(map, key)?))
}

fn opt_path(map: &JsonMap<String, Value>, key: &str) -> Result<Option<PathBuf>, RpcError> {
    Ok(opt_str(map, key)?.map(PathBuf::from))
}

fn parse_bounded_rlimit(map: &JsonMap<String, Value>) -> Result<u32, RpcError> {
    match map.get("rlimit") {
        None | Some(Value::Null) => Ok(TRY_LAW_DEFAULT_RLIMIT),
        Some(Value::Number(n)) => {
            let raw = n
                .as_u64()
                .ok_or_else(|| RpcError::invalid_params("`rlimit` must be a positive integer"))?;
            if raw == 0 {
                return Err(RpcError::invalid_params("`rlimit` must be >= 1"));
            }
            let capped = raw.min(u64::from(TRY_LAW_MAX_RLIMIT));
            Ok(u32::try_from(capped).unwrap_or(TRY_LAW_MAX_RLIMIT))
        }
        Some(_) => Err(RpcError::invalid_params(
            "`rlimit` must be a positive integer",
        )),
    }
}

fn tool_def(name: &str, description: &str, props: &[(&str, Value)], required: &[&str]) -> Value {
    let mut properties = JsonMap::new();
    for (k, v) in props {
        properties.insert((*k).to_owned(), v.clone());
    }
    properties.insert(
        "expected_spec_digest".to_owned(),
        json!({
            "type": "string",
            "description": "Optional expected composite BLAKE3 spec_digest for --spec; rejects with -32001 on mismatch."
        }),
    );
    properties.insert(
        "allow_reload".to_owned(),
        json!({
            "type": "boolean",
            "description": "Set true to acknowledge on-disk --spec drift and re-pin the new composite spec_digest."
        }),
    );

    let mut schema = JsonMap::new();
    schema.insert("type".to_owned(), json!("object"));
    schema.insert("properties".to_owned(), Value::Object(properties));
    if !required.is_empty() {
        schema.insert("required".to_owned(), json!(required));
    }
    schema.insert("additionalProperties".to_owned(), json!(false));

    json!({
        "name": name,
        "description": description,
        "inputSchema": Value::Object(schema),
    })
}

fn rlimit_schema() -> Value {
    json!({
        "type": "integer",
        "minimum": 1,
        "maximum": TRY_LAW_MAX_RLIMIT,
        "description": "Bounded Z3 solver resource limit (default 500000, max 5000000)."
    })
}

fn str_prop(description: &str) -> Value {
    json!({ "type": "string", "description": description })
}

fn bool_prop(description: &str) -> Value {
    json!({ "type": "boolean", "description": description })
}

fn uint_prop(description: &str) -> Value {
    json!({ "type": "integer", "minimum": 0, "description": description })
}

fn max_bytes_prop() -> Value {
    json!({
        "type": "integer",
        "minimum": MIN_TRACE_MAX_BYTES,
        "maximum": MAX_TRACE_MAX_BYTES,
        "description": "Optional UTF-8-safe response byte cap (default 32768, max 262144)."
    })
}

fn tool_schemas() -> Value {
    let mut tools = core_inspect_tool_schemas();
    tools.extend(core_trace_tool_schemas());
    Value::Array(tools)
}

fn core_inspect_tool_schemas() -> Vec<Value> {
    vec![
        tool_def(
            "kayo_capabilities",
            "Return static IdeCapabilities JSON for the configured --spec or built-in .kayo engine.",
            &[("file", str_prop("Optional .kayo file when --spec is not configured."))],
            &[],
        ),
        tool_def(
            "kayo_inspect",
            "Inspect a source file for diagnostics, symbols, cursor hover/definition, blast radius, or bounded Z3 law proofs.",
            &[
                ("file", str_prop("Target .kayo or user-DSL source file path.")),
                ("diagnostics", bool_prop("Include live diagnostics.")),
                ("symbols", bool_prop("Include outline symbols.")),
                ("at", str_prop("Optional 1-based cursor position LINE:COL for hover and go-to-definition.")),
                ("blast_radius", str_prop("Declaration name for DefDigest {I, S, T} and reverse_cone blast radius.")),
                ("prove", bool_prop("Run Z3 law proofs under a bounded rlimit.")),
                ("rlimit", rlimit_schema()),
            ],
            &["file"],
        ),
        tool_def(
            "kayo_symbol",
            "Resolve a symbol by name to matching declarations, definition, references, and hover without LINE:COL.",
            &[
                ("file", str_prop("Target .kayo or user-DSL source file path.")),
                ("symbol", str_prop("Symbol name to inspect.")),
            ],
            &["file", "symbol"],
        ),
        tool_def(
            "kayo_query",
            "Evaluate a 1-shot World-2 query or pure function expression and return structured JSON.",
            &[
                ("file", str_prop("Optional target .kayo or user-DSL source file providing implicit query input.")),
                ("query", str_prop("World-2 query expression or callable name to evaluate.")),
            ],
            &["query"],
        ),
        tool_def(
            "kayo_try_law",
            "Probe an ad-hoc law expression or declaration via bounded-rlimit Z3 SMT against a file or pinned --spec.",
            &[
                ("file", str_prop("Optional .kayo or user-DSL source file (required when --spec is not configured).")),
                ("law_expr", str_prop("Ad-hoc law expression or declaration to discharge via Z3.")),
                ("rlimit", rlimit_schema()),
            ],
            &["law_expr"],
        ),
        tool_def(
            "kayo_diff_spec",
            "Diff an older baseline specification against the pinned --spec across every file in a corpus.",
            &[
                ("old_spec", str_prop("Baseline .kayo specification or kayo.toml path.")),
                ("corpus", str_prop("Corpus file or directory path to inspect.")),
                ("new_spec", str_prop("Candidate specification path (must match or be omitted when server --spec is pinned).")),
            ],
            &["old_spec", "corpus"],
        ),
    ]
}

#[expect(
    clippy::too_many_lines,
    reason = "declares the 5 built-in stateless MCP trace tool JSON schemas"
)]
fn core_trace_tool_schemas() -> Vec<Value> {
    vec![
        tool_def(
            "kayo_trace_summary",
            "Summarize an ADR-015 .itf.json or Tier-2 .ktrc trace (overview, incarnations, phases, rules, or window).",
            &[
                ("trace_path", str_prop("Path to the .itf.json or .ktrc trace file.")),
                (
                    "mode",
                    json!({
                        "type": "string",
                        "enum": ["overview", "incarnations", "phases", "rules", "window"],
                        "description": "Summary mode (default `overview`)."
                    }),
                ),
                ("start", uint_prop("Inclusive start step for `window` mode.")),
                ("end", uint_prop("Inclusive end step for `window` mode.")),
                ("max_bytes", max_bytes_prop()),
            ],
            &["trace_path"],
        ),
        tool_def(
            "kayo_trace_bisect",
            "Bisect or scan a trace for a predicate (monotone O(log N), first, or last match).",
            &[
                ("trace_path", str_prop("Path to the .itf.json or .ktrc trace file.")),
                (
                    "predicate",
                    json!({
                        "oneOf": [{"type": "object"}, {"type": "string"}],
                        "description": "Either a bare Kayo boolean expression string over tape names (requires `spec_path`, e.g. \"locked + fees != total_in\") or a typed JSON TracePredicate AST with `op` in `eq|ne|lt|le|gt|ge|contains|changed|rule_is|incarnation_is|and|or|not|kayo_query` (e.g. {\"op\":\"eq\",\"path\":\"x\",\"value\":3}, {\"op\":\"rule_is\",\"name\":\"auto_sweep\"}, {\"op\":\"kayo_query\",\"expr\":\"a + b != c\"})."
                    }),
                ),
                (
                    "mode",
                    json!({
                        "type": "string",
                        "enum": ["monotone", "first", "last"],
                        "description": "Search mode (default `monotone`)."
                    }),
                ),
                ("spec_path", str_prop("Optional .kayo or kayo.toml spec path (required for `kayo_query` / string predicates).")),
                ("start", uint_prop("Optional inclusive start step.")),
                ("end", uint_prop("Optional inclusive end step.")),
                ("max_bytes", max_bytes_prop()),
            ],
            &["trace_path", "predicate"],
        ),
        tool_def(
            "kayo_trace_watch",
            "Find the nearest backward or forward mutation of a dotted state dimension path in a trace.",
            &[
                ("trace_path", str_prop("Path to the .itf.json or .ktrc trace file.")),
                ("dim_path", str_prop("Dotted state variable/field path to watch (e.g. `disk` or `disk.pending`).")),
                ("from_step", uint_prop("0-based step index to start searching from.")),
                (
                    "direction",
                    json!({
                        "type": "string",
                        "enum": ["backward", "forward"],
                        "description": "Search direction (default `backward`)."
                    }),
                ),
                ("max_bytes", max_bytes_prop()),
            ],
            &["trace_path", "dim_path", "from_step"],
        ),
        tool_def(
            "kayo_trace_step",
            "Inspect one trace step (full or diff-only) with optional Whyline (`why_value_dim`, `why_not_rule`) and backward `thin_slice` (`slice_dim`).",
            &[
                ("trace_path", str_prop("Path to the .itf.json or .ktrc trace file.")),
                ("step", uint_prop("0-based step index to inspect.")),
                ("diff_only", bool_prop("Return compact diff vs `step - 1` instead of full state.")),
                ("include_unchanged_keys", bool_prop("When `diff_only` is true, include names of unchanged state keys.")),
                ("why_value_dim", str_prop("Optional dimension path to explain via O(1) `why_value`.")),
                ("why_not_rule", str_prop("Optional rule name to explain via `why_not_rule` (requires spec).")),
                ("slice_dim", str_prop("Optional dimension path for backward `thin_slice` (requires spec).")),
                ("include_explanatory", bool_prop("Include `ExplDeps` control/guard dependencies in `thin_slice`.")),
                ("max_depth", uint_prop("Maximum backward slice depth (default 16, max 32).")),
                ("max_nodes", uint_prop("Maximum backward slice nodes (default 64, max 128).")),
                ("spec_path", str_prop("Optional .kayo or kayo.toml spec path for Whyline/slicing.")),
                ("machine", str_prop("Optional machine name override.")),
                ("max_bytes", max_bytes_prop()),
            ],
            &["trace_path", "step"],
        ),
        tool_def(
            "kayo_trace_replay_probe",
            "Fork a trace at `fork_at` with optional overrides, patched `spec_path`, guided/explicit actions, and strict HostBudgetLimits.",
            &[
                ("trace_path", str_prop("Path to the .itf.json or .ktrc trace file.")),
                ("fork_at", uint_prop("0-based step index to fork counterfactual replay from.")),
                ("spec_path", str_prop("Path to the .kayo or kayo.toml spec (or uses server --spec).")),
                ("machine", str_prop("Optional machine name override.")),
                (
                    "tape_overrides",
                    json!({
                        "type": "object",
                        "maxProperties": MAX_MCP_TAPE_OVERRIDES,
                        "description": "Optional map of tape names to ITF-encoded override values (max 256 entries)."
                    }),
                ),
                (
                    "state_override",
                    json!({
                        "description": "Optional ITF-encoded typestate variant override."
                    }),
                ),
                (
                    "actions",
                    json!({
                        "type": "array",
                        "maxItems": MAX_MCP_PROBE_STEPS,
                        "description": "Optional explicit ProbeAction list (`invoke`, `resume`, `resume_steps`, max 2048 items)."
                    }),
                ),
                ("guided", bool_prop("Replay remaining actions from the trace after `fork_at` when `actions` is empty.")),
                (
                    "max_steps",
                    json!({
                        "type": "integer",
                        "minimum": 1,
                        "maximum": MAX_MCP_PROBE_STEPS,
                        "description": "Maximum counterfactual steps (default 256, max 2048)."
                    }),
                ),
                (
                    "max_work_steps",
                    json!({
                        "type": "integer",
                        "minimum": 1,
                        "maximum": MAX_MCP_PROBE_WORK_STEPS,
                        "description": "Host Budget work-step cap (default 100000, max 1000000)."
                    }),
                ),
                ("max_bytes", max_bytes_prop()),
            ],
            &["trace_path", "fork_at"],
        ),
    ]
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::*;

    fn run_session(input: &str, args: &McpArgs) -> Vec<Value> {
        let mut reader = Cursor::new(input.as_bytes());
        let mut out = Vec::new();
        serve_mcp_loop(&mut reader, &mut out, args).expect("serve_mcp_loop");
        String::from_utf8(out)
            .expect("utf8 output")
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid json response"))
            .collect()
    }

    #[test]
    fn accepts_newline_and_content_length_framing_and_ignores_notifications() {
        let init = json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25"}});
        let notif = json!({"jsonrpc": "2.0", "method": "notifications/initialized"});
        let ping_body =
            serde_json::to_string(&json!({"jsonrpc": "2.0", "id": 2, "method": "ping"}))
                .expect("encode ping");
        let list = json!({"jsonrpc": "2.0", "id": 3, "method": "tools/list"});

        let wire = format!(
            "{init}\n{notif}\nContent-Length: {}\r\n\r\n{ping_body}{list}\n",
            ping_body.len()
        );
        let responses = run_session(&wire, &McpArgs::default());
        assert_eq!(responses.len(), 3, "{responses:?}");
        assert_eq!(responses[0]["id"], 1);
        assert_eq!(responses[0]["result"]["protocolVersion"], "2025-11-25");
        assert_eq!(responses[0]["result"]["serverInfo"]["name"], "kayo-mcp");
        assert_eq!(responses[1]["id"], 2);
        assert_eq!(responses[1]["result"], json!({}));
        assert_eq!(responses[2]["id"], 3);
        let names: Vec<&str> = responses[2]["result"]["tools"]
            .as_array()
            .expect("tools array")
            .iter()
            .map(|t| t["name"].as_str().expect("tool name"))
            .collect();
        assert_eq!(
            names,
            vec![
                "kayo_capabilities",
                "kayo_inspect",
                "kayo_symbol",
                "kayo_query",
                "kayo_try_law",
                "kayo_diff_spec",
                "kayo_trace_summary",
                "kayo_trace_bisect",
                "kayo_trace_watch",
                "kayo_trace_step",
                "kayo_trace_replay_probe",
            ]
        );
    }

    #[test]
    fn enforces_pre_init_guard_bounded_rlimit_unknown_keys_and_oversized_frame() {
        let mut args = JsonMap::new();
        assert_eq!(parse_bounded_rlimit(&args).ok(), Some(TRY_LAW_DEFAULT_RLIMIT));

        args.insert("rlimit".to_owned(), json!(999_999_999));
        assert_eq!(parse_bounded_rlimit(&args).ok(), Some(TRY_LAW_MAX_RLIMIT));

        args.insert("rlimit".to_owned(), json!(0));
        assert!(parse_bounded_rlimit(&args).is_err());

        args.insert("rlimit".to_owned(), json!(-5));
        assert!(parse_bounded_rlimit(&args).is_err());

        let wire = format!(
            "{}\n{}\n{}\n{}\n{}\n{}\n",
            // Pre-initialize tools/call -> -32002
            json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "kayo_capabilities", "arguments": {}}}),
            // Initialize with unsupported protocol version -> defaults to 2025-11-25
            json!({"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {"protocolVersion": "1999-01-01"}}),
            // Unknown method -> -32601
            json!({"jsonrpc": "2.0", "id": 3, "method": "resources/list"}),
            // Invalid rlimit -> -32602
            json!({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {"name": "kayo_try_law", "arguments": {"law_expr": "true", "rlimit": 0}}
            }),
            // Unknown argument key (additionalProperties: false) -> -32602
            json!({
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {"name": "kayo_capabilities", "arguments": {"bogus_key": 123}}
            }),
            // Oversized Content-Length -> rejected cleanly without OOM
            "Content-Length: 999999999999\r\n\r\n",
        );
        let responses = run_session(&wire, &McpArgs::default());
        assert_eq!(responses.len(), 6, "{responses:?}");
        assert_eq!(responses[0]["error"]["code"], MCP_SERVER_NOT_INITIALIZED);
        assert_eq!(responses[1]["result"]["protocolVersion"], "2025-11-25");
        assert_eq!(responses[2]["error"]["code"], JSONRPC_METHOD_NOT_FOUND);
        assert_eq!(responses[3]["error"]["code"], JSONRPC_INVALID_PARAMS);
        assert_eq!(responses[4]["error"]["code"], JSONRPC_INVALID_PARAMS);
        assert_eq!(responses[5]["error"]["code"], JSONRPC_INVALID_REQUEST);
    }

    #[test]
    fn negotiates_protocol_version_and_gates_structured_content() {
        let old_wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "kayo_capabilities", "arguments": {}}}),
        );
        let old_resps = run_session(&old_wire, &McpArgs::default());
        assert_eq!(old_resps[0]["result"]["protocolVersion"], "2024-11-05");
        assert!(
            old_resps[1]["result"].get("structuredContent").is_none(),
            "2024-11-05 must omit structuredContent: {}",
            old_resps[1]
        );

        let new_wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "kayo_capabilities", "arguments": {}}}),
        );
        let new_resps = run_session(&new_wire, &McpArgs::default());
        assert_eq!(new_resps[0]["result"]["protocolVersion"], "2025-06-18");
        assert!(
            new_resps[1]["result"].get("structuredContent").is_some(),
            "2025-06-18 must include structuredContent: {}",
            new_resps[1]
        );
    }

    #[test]
    fn supports_jsonrpc_batches_on_2025_03_26_and_rejects_on_2025_06_18() {
        let batch_wire = format!(
            "{}\n{}\n{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-03-26"}}),
            json!([
                {"jsonrpc": "2.0", "id": 2, "method": "ping"},
                {"jsonrpc": "2.0", "method": "notifications/initialized"},
                {"jsonrpc": "2.0", "id": 3, "method": "tools/list"}
            ]),
            json!([{"jsonrpc": "2.0", "method": "notifications/initialized"}]),
            json!([]),
        );
        let resps = run_session(&batch_wire, &McpArgs::default());
        assert_eq!(resps.len(), 3, "{resps:?}");
        assert_eq!(resps[0]["result"]["protocolVersion"], "2025-03-26");
        let batch = resps[1].as_array().expect("batch response array");
        assert_eq!(batch.len(), 2, "{batch:?}");
        assert_eq!(batch[0]["id"], 2);
        assert_eq!(batch[0]["result"], json!({}));
        assert_eq!(batch[1]["id"], 3);
        assert!(batch[1]["result"]["tools"].is_array());
        assert_eq!(resps[2]["error"]["code"], JSONRPC_INVALID_REQUEST);

        let rejected_wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}}),
            json!([{"jsonrpc": "2.0", "id": 2, "method": "ping"}]),
        );
        let rejected = run_session(&rejected_wire, &McpArgs::default());
        assert_eq!(rejected.len(), 2, "{rejected:?}");
        assert_eq!(rejected[1]["error"]["code"], JSONRPC_INVALID_REQUEST);
    }

    #[test]
    fn malformed_header_line_is_a_parse_error_and_preserves_the_next_request() {
        let ping = json!({"jsonrpc": "2.0", "id": 7, "method": "ping"});
        for stray in ["stray", "Content-Length: nope"] {
            let wire = format!("Content-Length: 10\r\n{stray}\r\n{ping}\n");
            let responses = run_session(&wire, &McpArgs::default());
            assert_eq!(responses.len(), 2, "{stray}: {responses:?}");
            assert_eq!(responses[0]["error"]["code"], JSONRPC_PARSE_ERROR);
            assert_eq!(responses[1]["id"], 7);
            assert_eq!(responses[1]["result"], json!({}));
        }
    }

    #[test]
    fn failed_initialize_leaves_session_state_unchanged() {
        let dir = tempfile::tempdir().expect("tempdir");
        let args = McpArgs {
            spec: Some(dir.path().join("missing.kayo")),
            ..McpArgs::default()
        };
        let mut session = McpSession {
            args: &args,
            workspace_root: None,
            pinned_spec_confined_root: None,
            initialized: true,
            protocol_version: "2025-06-18",
            pinned_digest: Some("pinned".to_owned()),
            loaded_spec: None,
            custom_tools: Vec::new(),
            custom_tool_files: WatchedToolFiles::default(),
            pending_notifications: Vec::new(),
            trace_cache: TraceEngineCache::default(),
            spec_cache: SpecCache::default(),
        };
        let params = json!({"protocolVersion": "2024-11-05"});
        assert!(session.handle_initialize(Some(&params)).is_err());
        assert_eq!(session.protocol_version, "2025-06-18");
        assert_eq!(session.pinned_digest.as_deref(), Some("pinned"));
        assert!(session.initialized);
    }

    fn run_live_session<F>(args: &McpArgs, steps: F)
    where
        F: FnOnce(&mut McpSession<'_>),
    {
        let mut session = McpSession {
            args,
            workspace_root: None,
            pinned_spec_confined_root: None,
            initialized: false,
            protocol_version: DEFAULT_MCP_PROTOCOL_VERSION,
            pinned_digest: None,
            loaded_spec: None,
            custom_tools: Vec::new(),
            custom_tool_files: WatchedToolFiles::default(),
            pending_notifications: Vec::new(),
            trace_cache: TraceEngineCache::default(),
            spec_cache: SpecCache::default(),
        };
        steps(&mut session);
    }

    #[test]
    fn mcp_drift_detects_shadowed_crate_import_vendored_kayo_ide_and_nested_tools_manifest() {
        let tmp = tempfile::tempdir().expect("tempdir");

        // Case 1: Shadowed `import crate::helper` when unrelated `tools/helper.kayo` exists.
        let p1 = tmp.path().join("shadow_crate");
        fs::create_dir_all(p1.join("src")).expect("mkdir src");
        fs::create_dir_all(p1.join("tools")).expect("mkdir tools");
        fs::write(
            p1.join("kayo.toml"),
            "[package]\nname = \"shadow-crate\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p1.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main.kayo");
        fs::write(
            p1.join("src/helper.kayo"),
            "pub fn tag() -> Str { \"FROM_SRC_V1\" }\n",
        )
        .expect("write src/helper.kayo");
        fs::write(
            p1.join("tools/helper.kayo"),
            "pub fn tag() -> Str { \"UNRELATED_TOOLS_FILE\" }\n",
        )
        .expect("write tools/helper.kayo");
        fs::write(
            p1.join("tools/audit.kayo"),
            "import crate::helper::{tag};\n\
             pub effect Ping { fn go(x: Str) -> Str; }\n\
             fn run_go(x: Str) -> Str { tag() ++ \":\" ++ x }\n\
             pub machine A : Ping { rule go = run_go; }\n",
        )
        .expect("write tools/audit.kayo");

        let args1 = McpArgs {
            spec: Some(p1.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args1, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let r1 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"tool__A__go","arguments":{"x":"hi"}}}))
                .expect("call 1");
            assert_eq!(r1["result"]["structuredContent"]["result"], json!("FROM_SRC_V1:hi"));

            // Edit `src/helper.kayo` (the actually-loaded shadowed crate module).
            fs::write(
                p1.join("src/helper.kayo"),
                "pub fn tag() -> Str { \"FROM_SRC_V2\" }\n",
            )
            .expect("edit src/helper.kayo");

            let drifted_tool = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tool__A__go","arguments":{"x":"hi"}}}))
                .expect("drifted tool");
            assert_eq!(
                drifted_tool["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing shadowed src/helper.kayo must trigger -32001 on tool__A__go: {drifted_tool}"
            );
            let drifted_caps = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{}}}))
                .expect("drifted caps");
            assert_eq!(
                drifted_caps["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing shadowed src/helper.kayo must trigger -32001 on kayo_capabilities: {drifted_caps}"
            );

            let reloaded = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"tool__A__go","arguments":{"x":"hi","allow_reload":true}}}))
                .expect("reloaded");
            assert_eq!(
                reloaded["result"]["structuredContent"]["result"],
                json!("FROM_SRC_V2:hi"),
                "{reloaded}"
            );
        });

        // Case 2: Vendored `[dev-dependencies] kayo-ide` overrides embedded virtual package.
        let p2 = tmp.path().join("vendor_kayo_ide");
        let v_ide = p2.join("vendor_ide");
        let app2 = p2.join("app");
        fs::create_dir_all(&v_ide).expect("mkdir vendor_ide");
        fs::create_dir_all(app2.join("src")).expect("mkdir src");
        fs::create_dir_all(app2.join("tools")).expect("mkdir tools");
        fs::write(
            v_ide.join("kayo.toml"),
            "[package]\nname = \"kayo-ide\"\nversion = \"0.1.0\"\nentry = \"ide.kayo\"\n",
        )
        .expect("write vendor kayo.toml");
        let base_ide_src = "pub struct IdeDiag { span: Span, message: Str, severity: Str, code: Option<Str>, hint: Option<Str>, uri: Option<Str>, related: List<Str> }\n\
             pub struct IdeSymbol { name: Str, kind: Str, span: Span, selection_span: Span }\n\
             pub struct IdeRef { use_span: Span, def_span: Span, use_uri: Option<Str>, def_uri: Option<Str>, name: Option<Str>, kind: Option<Str> }\n\
             pub effect IdeCore {\n\
                 fn diag(files: List<(Str, Str)>) -> List<IdeDiag>;\n\
                 fn symbols(files: List<(Str, Str)>) -> List<IdeSymbol>;\n\
                 fn refs(files: List<(Str, Str)>) -> List<IdeRef>;\n\
             }\n\
             pub fn vendor_tag() -> Str { \"VENDOR_V1\" }\n";
        fs::write(v_ide.join("ide.kayo"), base_ide_src).expect("write vendor ide.kayo");
        fs::write(
            app2.join("kayo.toml"),
            "[package]\nname = \"app-vendor-ide\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\nkayo-ide = { path = \"../vendor_ide\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write app2 kayo.toml");
        fs::write(app2.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            app2.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol, vendor_tag};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                 [new IdeDiag { span: span_of(files), message: vendor_tag(), severity: \"warning\", code: Option::None, hint: Option::None, uri: Option::None, related: [] }]\n\
             }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine V : IdeCore { rule diag = d; rule symbols = s; rule refs = r; }\n",
        )
        .expect("write tools/ide.kayo");

        let args2 = McpArgs {
            spec: Some(app2.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args2, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init2");
            assert!(init.get("error").is_none(), "{init}");
            fs::write(
                v_ide.join("ide.kayo"),
                base_ide_src.replace("VENDOR_V1", "VENDOR_V2"),
            )
            .expect("edit vendored kayo-ide");
            let drifted = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{}}}))
                .expect("drifted vendor ide");
            assert_eq!(
                drifted["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing vendored kayo-ide must trigger -32001 drift: {drifted}"
            );
        });

        // Case 3: Nested `tools/kayo.toml` with its own `[dependencies]`.
        let p3 = tmp.path().join("nested_tools");
        let sub_dep = p3.join("sub_dep");
        let app3 = p3.join("app");
        fs::create_dir_all(&sub_dep).expect("mkdir sub_dep");
        fs::create_dir_all(app3.join("src")).expect("mkdir src");
        fs::create_dir_all(app3.join("tools")).expect("mkdir tools");
        fs::write(
            sub_dep.join("kayo.toml"),
            "[package]\nname = \"sub_dep\"\nversion = \"0.1.0\"\nentry = \"lib.kayo\"\n",
        )
        .expect("write sub_dep kayo.toml");
        fs::write(sub_dep.join("lib.kayo"), "pub fn sub_tag() -> Str { \"NESTED_V1\" }\n")
            .expect("write sub_dep/lib.kayo");
        fs::write(
            app3.join("kayo.toml"),
            "[package]\nname = \"app-nested\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\n",
        )
        .expect("write app3 kayo.toml");
        fs::write(app3.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            app3.join("tools/kayo.toml"),
            "[package]\nname = \"tools-pkg\"\nversion = \"0.1.0\"\nentry = \"audit.kayo\"\n\n\
             [dependencies]\nsub_dep = { path = \"../../sub_dep\" }\n",
        )
        .expect("write nested tools/kayo.toml");
        fs::write(
            app3.join("tools/audit.kayo"),
            "import sub_dep::lib::{sub_tag};\n\
             pub effect NestedEff { fn go(x: Str) -> Str; }\n\
             fn run_go(x: Str) -> Str { sub_tag() ++ \":\" ++ x }\n\
             pub machine N : NestedEff { rule go = run_go; }\n",
        )
        .expect("write tools/audit.kayo");

        let args3 = McpArgs {
            spec: Some(app3.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args3, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init3");
            assert!(init.get("error").is_none(), "{init}");
            let r1 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"tool__N__go","arguments":{"x":"ok"}}}))
                .expect("call nested 1");
            assert_eq!(r1["result"]["structuredContent"]["result"], json!("NESTED_V1:ok"));

            fs::write(sub_dep.join("lib.kayo"), "pub fn sub_tag() -> Str { \"NESTED_V2\" }\n")
                .expect("edit nested dep");
            let drifted = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tool__N__go","arguments":{"x":"ok"}}}))
                .expect("drifted nested");
            assert_eq!(
                drifted["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "editing nested tools/kayo.toml dependency must trigger -32001: {drifted}"
            );
            let reloaded = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"tool__N__go","arguments":{"x":"ok","allow_reload":true}}}))
                .expect("reloaded nested");
            assert_eq!(
                reloaded["result"]["structuredContent"]["result"],
                json!("NESTED_V2:ok"),
                "{reloaded}"
            );
        });
    }

    #[test]
    fn mcp_watches_format_only_tools_for_drift_and_emits_list_changed_on_reload() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("fmt_to_audit");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"fmt-to-audit\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nt1 = \"tools/t1.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/t1.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn f(src: Str) -> Str { src }\n\
             pub machine FmtOnly : IdeFormatProvider { rule fmt = f; }\n",
        )
        .expect("write format-only tool");

        let args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init");
            assert_eq!(
                init["result"]["capabilities"]["tools"]["listChanged"],
                json!(true),
                "initialize must advertise tools.listChanged = true: {init}"
            );
            let list1 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list1");
            assert_eq!(list1["result"]["tools"].as_array().map(Vec::len), Some(11));

            // Replace format-only tool with a custom Audit tool!
            fs::write(
                proj.join("tools/t1.kayo"),
                "pub effect Audit { fn check(x: Str) -> Str; }\n\
                 fn do_check(x: Str) -> Str { \"AUDITED:\" ++ x }\n\
                 pub machine Aud : Audit { rule check = do_check; }\n",
            )
            .expect("replace tool with Audit");

            let drifted = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{}}}))
                .expect("drifted");
            assert_eq!(
                drifted["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "replacing a format-only tool with an Audit tool must trigger -32001: {drifted}"
            );

            let reloaded = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_capabilities","arguments":{"allow_reload":true}}}))
                .expect("reloaded");
            assert!(reloaded.get("error").is_none(), "{reloaded}");
            let notifs = sess.drain_notifications();
            assert!(
                notifs
                    .iter()
                    .any(|n| n.get("method") == Some(&json!("notifications/tools/list_changed"))),
                "reload that changes tool list must emit notifications/tools/list_changed: {notifs:?}"
            );
            let list2 = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":5,"method":"tools/list"}))
                .expect("list2");
            let names: Vec<&str> = list2["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .map(|t| t["name"].as_str().expect("name"))
                .collect();
            assert!(
                names.contains(&"tool__Aud__check"),
                "new Audit tool must appear after reload: {names:?}"
            );
        });
    }

    #[test]
    fn mcp_handler_flag_selects_between_two_ide_core_handlers() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("two_ide");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"two-ide-mcp\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             fn d1(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                 [new IdeDiag { span: span_of(files), message: \"from-I1\", severity: \"warning\", code: Option::None, hint: Option::None, uri: Option::None, related: [] }]\n\
             }\n\
             fn d2(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                 [new IdeDiag { span: span_of(files), message: \"from-I2\", severity: \"warning\", code: Option::None, hint: Option::None, uri: Option::None, related: [] }]\n\
             }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine I1 : IdeCore { rule diag = d1; rule symbols = s; rule refs = r; }\n\
             pub machine I2 : IdeCore { rule diag = d2; rule symbols = s; rule refs = r; }\n",
        )
        .expect("write tools/ide.kayo");
        let sample = proj.join("a.x");
        fs::write(&sample, "hello").expect("write sample");

        let no_handler_args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let init_err = run_session(
            &format!("{}\n", json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})),
            &no_handler_args,
        );
        assert!(
            init_err[0]["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("--handler")),
            "expected --handler hint on ambiguous MCP initialize: {init_err:?}"
        );

        let with_handler_args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            handler: Some("I2".to_owned()),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let wire = format!(
            "{}\n{}\n",
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":sample.to_str().unwrap(),"diagnostics":true}}}),
        );
        let resps = run_session(&wire, &with_handler_args);
        assert!(resps[0].get("error").is_none(), "{resps:?}");
        assert_eq!(
            resps[1]["result"]["structuredContent"]["diagnostics"][0]["message"],
            json!("from-I2"),
            "{resps:?}"
        );
    }

    #[test]
    fn mcp_resets_stateful_ide_core_state_between_requests() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("stateful_mcp");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"stateful-mcp\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             pub machine SeenIde : IdeCore {\n\
                 tapes { seen: U64 }\n\
                 rule diag(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                     seen: n => n + 1,\n\
                 } where {\n\
                     if seen > 0 {\n\
                         [new IdeDiag {\n\
                             span: span_of(files),\n\
                             message: \"seen-before\",\n\
                             severity: \"error\",\n\
                             code: Option::Some(\"LEAK\"),\n\
                             hint: Option::None,\n\
                             uri: Option::None,\n\
                             related: [],\n\
                         }]\n\
                     } else {\n\
                         []\n\
                     }\n\
                 }\n\
                 rule symbols(files: List<(Str, Str)>) -> List<IdeSymbol> { seen: n => n } where { [] }\n\
                 rule refs(files: List<(Str, Str)>) -> List<IdeRef> { seen: n => n } where { [] }\n\
             }\n",
        )
        .expect("write stateful tools/ide.kayo");
        let file_a = proj.join("a.x");
        let file_b = proj.join("b.x");
        fs::write(&file_a, "alpha").expect("write a.x");
        fs::write(&file_b, "beta").expect("write b.x");

        let args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let wire = format!(
            "{}\n{}\n{}\n{}\n",
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":file_a.to_str().unwrap(),"diagnostics":true}}}),
            json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":file_a.to_str().unwrap(),"diagnostics":true}}}),
            json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_inspect","arguments":{"file":file_b.to_str().unwrap(),"diagnostics":true}}}),
        );
        let resps = run_session(&wire, &args);
        assert_eq!(resps.len(), 4, "{resps:?}");
        for id_idx in 1..=3 {
            assert_eq!(
                resps[id_idx]["result"]["structuredContent"]["diagnostics"],
                json!([]),
                "request {} must start with fresh stateful IdeCore state (zero leakage): {}",
                id_idx + 1,
                resps[id_idx]
            );
        }
    }

    #[test]
    fn mcp_disambiguates_sanitized_tool_name_collisions_and_rejects_reserved_meta_params() {
        let tmp = tempfile::tempdir().expect("tempdir");

        // 1. Two tools `"a.b"` and `"a_b"` exporting identical `A::go` get distinct suffixed names.
        let p_col = tmp.path().join("collide");
        fs::create_dir_all(p_col.join("src")).expect("mkdir src");
        fs::create_dir_all(p_col.join("tools")).expect("mkdir tools");
        fs::write(
            p_col.join("kayo.toml"),
            "[package]\nname = \"collide\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\n\"a.b\" = \"tools/dot.kayo\"\na_b = \"tools/under.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_col.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            p_col.join("tools/dot.kayo"),
            "pub effect Ping { fn go(x: Str) -> Str; }\n\
             fn run_dot(x: Str) -> Str { \"DOT:\" ++ x }\n\
             pub machine A : Ping { rule go = run_dot; }\n",
        )
        .expect("write dot.kayo");
        fs::write(
            p_col.join("tools/under.kayo"),
            "pub effect Ping { fn go(x: Str) -> Str; }\n\
             fn run_under(x: Str) -> Str { \"UNDER:\" ++ x }\n\
             pub machine A : Ping { rule go = run_under; }\n",
        )
        .expect("write under.kayo");

        let args_col = McpArgs {
            spec: Some(p_col.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args_col, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let list = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list");
            let dyn_names: Vec<String> = list["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_owned))
                .filter(|n| n.starts_with("tool__"))
                .collect();
            assert_eq!(dyn_names.len(), 2, "{dyn_names:?}");
            assert_ne!(
                dyn_names[0], dyn_names[1],
                "post-sanitization colliding tools must be disambiguated uniquely: {dyn_names:?}"
            );
            let mut results = BTreeSet::new();
            for (idx, tname) in dyn_names.iter().enumerate() {
                let r = sess
                    .handle_message(&json!({"jsonrpc":"2.0","id":idx+10,"method":"tools/call","params":{"name":tname,"arguments":{"x":"v"}}}))
                    .expect("call colliding tool");
                let val = r["result"]["structuredContent"]["result"]
                    .as_str()
                    .expect("string result")
                    .to_owned();
                results.insert(val);
            }
            assert_eq!(
                results,
                BTreeSet::from(["DOT:v".to_owned(), "UNDER:v".to_owned()]),
                "both disambiguated tools must route to their own handlers"
            );
        });

        // 2. Reserved MCP meta-parameter name (`allow_reload`) is cleanly refused at discovery.
        let p_res = tmp.path().join("reserved_param");
        fs::create_dir_all(p_res.join("src")).expect("mkdir src");
        fs::create_dir_all(p_res.join("tools")).expect("mkdir tools");
        fs::write(
            p_res.join("kayo.toml"),
            "[package]\nname = \"reserved-param\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nbad = \"tools/bad.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_res.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            p_res.join("tools/bad.kayo"),
            "pub effect BadParam { fn go(allow_reload: Str) -> Str; }\n\
             fn run_bad(allow_reload: Str) -> Str { allow_reload }\n\
             pub machine B : BadParam { rule go = run_bad; }\n",
        )
        .expect("write bad.kayo");

        let args_res = McpArgs {
            spec: Some(p_res.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        let resps = run_session(
            &format!("{}\n", json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})),
            &args_res,
        );
        assert!(
            resps[0]["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("allow_reload") && m.contains("reserved")),
            "expected clean refusal for reserved MCP meta-parameter: {resps:?}"
        );
    }

    #[test]
    fn r2b_m3_and_m5_minor_new_enclosing_manifest_drift_and_64_char_tool_name_cap() {
        let tmp = tempfile::tempdir().expect("tempdir");

        // R2B-m3: creating a new tools/kayo.toml after MCP pin must trigger -32001 drift.
        let p_drift = tmp.path().join("mcp_new_manifest");
        fs::create_dir_all(p_drift.join("src")).expect("mkdir src");
        fs::create_dir_all(p_drift.join("tools")).expect("mkdir tools");
        fs::write(
            p_drift.join("kayo.toml"),
            "[package]\nname = \"mcp-new-manifest\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nval_tool = \"tools/t.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_drift.join("src/main.kayo"), "pub fn num() -> U64 { 1 }\n")
            .expect("write src/main.kayo");
        fs::write(
            p_drift.join("tools/t.kayo"),
            "import crate::main::{num};\n\
             pub effect NumTool { fn get(x: U64) -> U64; }\n\
             fn run_get(x: U64) -> U64 { x + num() }\n\
             pub machine N : NumTool { rule get = run_get; }\n",
        )
        .expect("write tools/t.kayo");

        let args_drift = McpArgs {
            spec: Some(p_drift.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args_drift, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let ok_call = sess
                .handle_message(&json!({
                    "jsonrpc":"2.0","id":2,"method":"tools/call",
                    "params":{"name":"tool__N__get","arguments":{"x":0}}
                }))
                .expect("initial call");
            assert_eq!(ok_call["result"]["structuredContent"]["result"], json!(1), "{ok_call}");

            // Create enclosing tools/kayo.toml + tools/main.kayo redirecting crate::main!
            fs::write(
                p_drift.join("tools/kayo.toml"),
                "[package]\nname = \"tools-override\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
            )
            .expect("create tools/kayo.toml");
            fs::write(p_drift.join("tools/main.kayo"), "pub fn num() -> U64 { 101 }\n")
                .expect("write tools/main.kayo");

            let drift_resp = sess
                .handle_message(&json!({
                    "jsonrpc":"2.0","id":3,"method":"tools/call",
                    "params":{"name":"tool__N__get","arguments":{"x":0}}
                }))
                .expect("call after creating tools/kayo.toml");
            assert_eq!(
                drift_resp["error"]["code"],
                json!(MCP_SPEC_DRIFT_ERROR),
                "creating enclosing tools/kayo.toml must trigger -32001 drift: {drift_resp}"
            );

            let reloaded = sess
                .handle_message(&json!({
                    "jsonrpc":"2.0","id":4,"method":"tools/call",
                    "params":{"name":"tool__N__get","arguments":{"x":0,"allow_reload":true}}
                }))
                .expect("reload after creating tools/kayo.toml");
            assert_eq!(
                reloaded["result"]["structuredContent"]["result"],
                json!(101),
                "reloaded call must observe redirected crate::main: {reloaded}"
            );
        });

        // R2B-m5: dynamic MCP tool names exceeding 64 chars are truncated with stable 8-hex suffix.
        let p_long = tmp.path().join("mcp_long_name");
        fs::create_dir_all(p_long.join("src")).expect("mkdir src");
        fs::create_dir_all(p_long.join("tools")).expect("mkdir tools");
        fs::write(
            p_long.join("kayo.toml"),
            "[package]\nname = \"mcp-long-name\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nlongtool = \"tools/long.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(p_long.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            p_long.join("tools/long.kayo"),
            "pub effect VeryLongCustomEffectInterfaceName {\n\
                 fn extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_alpha(x: Str) -> Str;\n\
                 fn extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_beta(x: Str) -> Str;\n\
             }\n\
             fn ra(x: Str) -> Str { \"A:\" ++ x }\n\
             fn rb(x: Str) -> Str { \"B:\" ++ x }\n\
             pub machine ExtremelyLongCustomToolHandlerMachineName : VeryLongCustomEffectInterfaceName {\n\
                 rule extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_alpha = ra;\n\
                 rule extremely_verbose_custom_rule_name_exceeding_sixty_four_chars_beta = rb;\n\
             }\n",
        )
        .expect("write tools/long.kayo");

        let args_long = McpArgs {
            spec: Some(p_long.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args_long, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let list = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list");
            let dyn_names: Vec<String> = list["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_owned))
                .filter(|n| n.starts_with("tool__"))
                .collect();
            assert_eq!(dyn_names.len(), 2, "{dyn_names:?}");
            assert_ne!(dyn_names[0], dyn_names[1], "truncated long names must stay distinct: {dyn_names:?}");
            for name in &dyn_names {
                assert!(
                    name.len() <= MAX_MCP_TOOL_NAME_LEN,
                    "dynamic MCP tool name `{name}` exceeds {MAX_MCP_TOOL_NAME_LEN} chars ({})",
                    name.len()
                );
                let suffix = name.rsplit_once("__").map(|(_, s)| s).unwrap_or("");
                assert_eq!(
                    suffix.len(),
                    8,
                    "expected 8-hex BLAKE3 suffix on capped tool name `{name}`"
                );
                assert!(
                    suffix.chars().all(|c| c.is_ascii_hexdigit()),
                    "suffix must be hex on `{name}`"
                );
            }
        });
    }

    #[test]
    fn dap_builtin_effects_are_not_exposed_in_mcp_tools_list() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let proj = tmp.path().join("dap_filtered");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"dap-filtered\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\ndap = \"tools/dap.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n").expect("write main");
        fs::write(
            proj.join("tools/dap.kayo"),
            "import kayo_dap::dap::{DebugView, DapFrame, DapLocal, DapStepInfo};\n\
             pub effect DebugResugar { fn resugar(s: Str) -> Str; }\n\
             pub effect DebugMoldableView { fn render(s: Str) -> Str; }\n\
             pub effect DebugMultiverse { fn label(s: Str) -> Str; }\n\
             pub effect CustomEcho { fn echo(s: Str) -> Str; }\n\
             fn mk_frames(step: DapStepInfo) -> List<DapFrame> {\n\
                 [new DapFrame {\n\
                     name: step.rule,\n\
                     uri: Option::None,\n\
                     source_digest: Option::None,\n\
                     span: Option::None,\n\
                     locals: [new DapLocal { name: \"rule\", value: step.rule, ty: Option::Some(\"Str\"), presentation: Option::None }],\n\
                     presentation: Option::None,\n\
                 }]\n\
             }\n\
             fn id_str(s: Str) -> Str { s }\n\
             pub machine DapHandler : DebugView { rule frames = mk_frames; }\n\
             pub machine ResugarHandler : DebugResugar { rule resugar = id_str; }\n\
             pub machine MoldableHandler : DebugMoldableView { rule render = id_str; }\n\
             pub machine MultiverseHandler : DebugMultiverse { rule label = id_str; }\n\
             pub machine EchoHandler : CustomEcho { rule echo = id_str; }\n",
        )
        .expect("write tools/dap.kayo");

        let args = McpArgs {
            spec: Some(proj.join("kayo.toml")),
            sandbox: IdeSandbox::Core,
            ..McpArgs::default()
        };
        run_live_session(&args, |sess| {
            let init = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}))
                .expect("init");
            assert!(init.get("error").is_none(), "{init}");
            let list = sess
                .handle_message(&json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}))
                .expect("list");
            let dyn_names: Vec<String> = list["result"]["tools"]
                .as_array()
                .expect("tools")
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_owned))
                .filter(|n| n.starts_with("tool__"))
                .collect();
            assert_eq!(
                dyn_names,
                vec!["tool__EchoHandler__echo".to_owned()],
                "DAP effects must never leak into MCP tools/list: {dyn_names:?}"
            );
        });
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end unit test covering all 5 MCP trace tools, confinement, cache invalidation, budget, and truncation"
    )]
    fn mcp_five_trace_tools_confinement_cache_invalidation_and_budget() {
        use kayo_dsl::lang::core_eval::{MachineTraceRecorder, TraceAction};
        use kayo_dsl::lang::core_ir::IntWidth;
        use kayo_dsl::lang::elaborate_spec;
        use kayo_dsl::lang::val::Val;
        use kayo_lang_verify::lang::itf_replay::{
            ReplayAction, ReplayItfMeta, export_replay_itf_string,
        };

        let tmp = tempfile::tempdir().expect("tempdir");
        let ws = tmp.path().join("ws");
        fs::create_dir_all(&ws).expect("mkdir ws");

        let spec_src = "
            machine Vault {
                tapes { bal: U8, note: Str, }
                states { Open, Locked, }
                rule add(k: U8): Open -> Open { bal: b => b + k, }
                rule tag(s: Str): Open -> Open { note: _ => s, }
                rule seal(): Open -> Locked { bal: b, } where { requires b == 0; }
            }
        ";
        let spec_path = ws.join("vault.kayo");
        fs::write(&spec_path, spec_src).expect("write spec");
        let core = elaborate_spec(spec_src).expect("elaborate vault");

        let write_trace = |path: &Path, start_bal: i128, delta: i128| {
            let init = BTreeMap::from([
                ("bal".to_owned(), Val::Int(IntWidth::U8, start_bal)),
                ("note".to_owned(), Val::Str(Arc::new("init-🚀".to_owned()))),
            ]);
            let actions = vec![
                ReplayAction::invoke("add", vec![Val::Int(IntWidth::U8, delta)]),
                ReplayAction::invoke("tag", vec![Val::Str(Arc::new("updated-λ-🎯".to_owned()))]),
            ];
            let trace_actions: Vec<TraceAction<'_>> =
                actions.iter().map(ReplayAction::to_trace_action).collect();
            let rec = MachineTraceRecorder::record(
                &core,
                "Vault",
                init.clone(),
                &trace_actions,
                &BTreeMap::new(),
                NormativeLimits::DEFAULT,
            );
            let meta = ReplayItfMeta::from_run(
                &core,
                "Vault",
                init,
                None,
                NormativeLimits::DEFAULT,
                actions,
                BTreeMap::new(),
            )
            .expect("meta");
            fs::write(path, export_replay_itf_string(&rec, &meta).expect("itf")).expect("write");
        };

        let trace_path = ws.join("vault.itf.json");
        write_trace(&trace_path, 10, 5);

        let args = McpArgs {
            workspace_root: Some(ws.clone()),
            ..McpArgs::default()
        };
        let trace_s = trace_path.to_str().expect("trace path");
        let spec_s = spec_path.to_str().expect("spec path");

        let wire = format!(
            "{}\n{}\n{}\n{}\n{}\n{}\n{}\n{}\n",
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}),
            // 1. summary
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_trace_summary","arguments":{"trace_path":trace_s,"mode":"overview"}}}),
            // 2. bisect
            json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kayo_trace_bisect","arguments":{"trace_path":trace_s,"predicate":{"op":"ge","path":"bal","value":15},"mode":"monotone"}}}),
            // 3. watch
            json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_trace_watch","arguments":{"trace_path":trace_s,"dim_path":"bal","from_step":2,"direction":"backward"}}}),
            // 4. step + why_value + why_not + slice
            json!({"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"kayo_trace_step","arguments":{"trace_path":trace_s,"step":2,"diff_only":true,"include_unchanged_keys":true,"why_value_dim":"bal","why_not_rule":"seal","slice_dim":"bal","spec_path":spec_s}}}),
            // 5. replay_probe with tape_overrides + guided
            json!({"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"kayo_trace_replay_probe","arguments":{"trace_path":trace_s,"fork_at":0,"spec_path":spec_s,"tape_overrides":{"bal":{"#bigint":"20"}},"guided":true,"max_steps":32}}}),
            // 6. path confinement rejection on trace_path
            json!({"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"kayo_trace_summary","arguments":{"trace_path":"../etc/passwd"}}}),
            // 7. path confinement rejection on spec_path
            json!({"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"kayo_trace_replay_probe","arguments":{"trace_path":trace_s,"fork_at":0,"spec_path":"../etc/passwd"}}}),
        );
        let resps = run_session(&wire, &args);
        assert_eq!(resps.len(), 8, "{resps:?}");

        // Verify structuredContent == JSON(content[0].text) for all 5 trace tools
        for r in &resps[1..=5] {
            assert_eq!(r["result"]["isError"], json!(false), "{r}");
            let text = r["result"]["content"][0]["text"].as_str().expect("text");
            let parsed: Value = serde_json::from_str(text).expect("valid json");
            assert_eq!(r["result"]["structuredContent"], parsed, "{r}");
        }
        assert_eq!(resps[1]["result"]["structuredContent"]["total_steps"], 3);
        assert_eq!(resps[2]["result"]["structuredContent"]["found"], true);
        assert_eq!(resps[2]["result"]["structuredContent"]["match_step"], 1);
        assert_eq!(resps[3]["result"]["structuredContent"]["match_step"], 1);
        assert_eq!(resps[3]["result"]["structuredContent"]["rule"], "add");
        assert_eq!(
            resps[4]["result"]["structuredContent"]["why_value"]["defining_step"],
            1
        );
        assert_eq!(
            resps[4]["result"]["structuredContent"]["why_not"]["verdict"]["kind"],
            "guard_false"
        );
        assert!(
            resps[4]["result"]["structuredContent"]["slice"]["nodes"]
                .as_array()
                .is_some_and(|n| !n.is_empty())
        );
        assert_eq!(
            resps[5]["result"]["structuredContent"]["steps"][1]["state"]["bal"],
            json!({ "#bigint": "25" })
        );
        // Confinement failures -> -32602
        assert_eq!(resps[6]["error"]["code"], JSONRPC_INVALID_PARAMS);
        assert_eq!(resps[7]["error"]["code"], JSONRPC_INVALID_PARAMS);

        // Live session: cache invalidation on trace edit + Budget enforcement + UTF-8 truncation!
        let mut session = McpSession {
            args: &args,
            workspace_root: Some(fs::canonicalize(&ws).expect("canon ws")),
            pinned_spec_confined_root: None,
            initialized: false,
            protocol_version: DEFAULT_MCP_PROTOCOL_VERSION,
            pinned_digest: None,
            loaded_spec: None,
            custom_tools: Vec::new(),
            custom_tool_files: WatchedToolFiles::default(),
            pending_notifications: Vec::new(),
            trace_cache: TraceEngineCache::default(),
            spec_cache: SpecCache::default(),
        };
        let _ = session.handle_message(&json!({
            "jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}
        }));

        // First call caches trace (bal=15 at step 1)
        let s1 = session
            .handle_message(&json!({
                "jsonrpc":"2.0","id":2,"method":"tools/call",
                "params":{"name":"kayo_trace_step","arguments":{"trace_path":trace_s,"step":1}}
            }))
            .expect("step 1");
        assert_eq!(
            s1["result"]["structuredContent"]["state"]["bal"],
            json!({ "#bigint": "15" })
        );
        assert_eq!(session.trace_cache.entries.len(), 1);

        // Edit trace on disk (start_bal=100, delta=7 -> bal=107 at step 1)
        write_trace(&trace_path, 100, 7);
        let s2 = session
            .handle_message(&json!({
                "jsonrpc":"2.0","id":3,"method":"tools/call",
                "params":{"name":"kayo_trace_step","arguments":{"trace_path":trace_s,"step":1}}
            }))
            .expect("step 1 after edit");
        assert_eq!(
            s2["result"]["structuredContent"]["state"]["bal"],
            json!({ "#bigint": "107" }),
            "cache must auto-invalidate when trace file is edited on disk: {s2}"
        );
        assert_eq!(session.trace_cache.entries.len(), 1);

        // Budget enforcement on replay_probe (recursive/looping machine or tiny work_steps)
        let loop_spec = ws.join("loop.kayo");
        fs::write(
            &loop_spec,
            "partial fn spin(n: U64) -> U64 { if n == 0 { 0 } else { spin(n - 1) + 1 } }\n\
             machine Looper {\n\
                 tapes { acc: U64, }\n\
                 rule run(n: U64) { acc: a => a + spin(n), }\n\
             }\n",
        )
        .expect("write loop.kayo");
        let loop_core = elaborate_spec(&fs::read_to_string(&loop_spec).expect("read")).expect("el");
        let loop_init = BTreeMap::from([("acc".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let loop_rec = MachineTraceRecorder::record(
            &loop_core,
            "Looper",
            loop_init.clone(),
            &[TraceAction::Invoke {
                rule: "run",
                args: vec![Val::Int(IntWidth::U64, 1)],
            }],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let loop_meta = ReplayItfMeta::from_run(
            &loop_core,
            "Looper",
            loop_init,
            None,
            NormativeLimits::DEFAULT,
            vec![ReplayAction::invoke("run", vec![Val::Int(IntWidth::U64, 1)])],
            BTreeMap::new(),
        )
        .expect("loop meta");
        let loop_trace = ws.join("loop.itf.json");
        fs::write(
            &loop_trace,
            export_replay_itf_string(&loop_rec, &loop_meta).expect("itf"),
        )
        .expect("write loop trace");

        let budget_resp = session
            .handle_message(&json!({
                "jsonrpc":"2.0","id":4,"method":"tools/call",
                "params":{
                    "name":"kayo_trace_replay_probe",
                    "arguments":{
                        "trace_path": loop_trace.to_str().expect("path"),
                        "fork_at": 0,
                        "spec_path": loop_spec.to_str().expect("path"),
                        "actions": [{"kind":"invoke","rule":"run","args":[{"#bigint":"500"}]}],
                        "max_work_steps": 5
                    }
                }
            }))
            .expect("budget probe");
        assert_eq!(budget_resp["result"]["isError"], json!(false), "{budget_resp}");
        assert_eq!(
            budget_resp["result"]["structuredContent"]["budget_exhausted"],
            json!(true),
            "tiny max_work_steps must exhaust HostBudgetLimits: {budget_resp}"
        );
        assert_eq!(
            budget_resp["result"]["structuredContent"]["end_kind"],
            json!("incomplete"),
            "{budget_resp}"
        );

        // UTF-8-safe max_bytes truncation envelope
        let tiny_resp = session
            .handle_message(&json!({
                "jsonrpc":"2.0","id":5,"method":"tools/call",
                "params":{
                    "name":"kayo_trace_summary",
                    "arguments":{
                        "trace_path": trace_s,
                        "mode": "overview",
                        "max_bytes": 512
                    }
                }
            }))
            .expect("bounded summary");
        assert_eq!(tiny_resp["result"]["isError"], json!(false), "{tiny_resp}");
        let tiny_text = tiny_resp["result"]["content"][0]["text"].as_str().expect("text");
        assert!(tiny_text.len() <= 512, "bounded len {} > 512", tiny_text.len());
        let parsed_tiny: Value = serde_json::from_str(tiny_text).expect("valid UTF-8 JSON");
        assert_eq!(tiny_resp["result"]["structuredContent"], parsed_tiny);
    }

    #[test]
    fn mcp_trace_hardening_rejects_non_regular_files_oversized_inputs_and_quote_dense_overflow() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir_path = tmp.path().join("subdir");
        fs::create_dir_all(&dir_path).expect("mkdir subdir");

        // [H1] Directory must be rejected cleanly by TraceEngineCache::fingerprint & MCP tool.
        let dir_err = TraceEngineCache::fingerprint(&dir_path)
            .expect_err("directory must be rejected as non-regular file");
        assert_eq!(dir_err.kind(), io::ErrorKind::InvalidInput, "{dir_err}");

        #[cfg(unix)]
        {
            let dev_zero = Path::new("/dev/zero");
            if dev_zero.exists() {
                let dev_err = TraceEngineCache::fingerprint(dev_zero)
                    .expect_err("/dev/zero must be rejected before open/read");
                assert_eq!(dev_err.kind(), io::ErrorKind::InvalidInput, "{dev_err}");
            }
        }

        // [H2] >2048 actions or >256 tape_overrides rejected with -32602 before deserializing.
        let dummy_trace = tmp.path().join("t.itf.json");
        fs::write(&dummy_trace, r##"{"#meta":{"format":"ITF"},"vars":[],"states":[{}]}"##)
            .expect("write dummy trace");
        let trace_s = dummy_trace.to_str().expect("path");
        let too_many_actions = vec![json!({"kind": "resume"}); MAX_MCP_PROBE_ACTIONS + 1];
        let mut too_many_overrides = JsonMap::new();
        for i in 0..=MAX_MCP_TAPE_OVERRIDES {
            too_many_overrides.insert(format!("t{i}"), json!(1));
        }

        let wire = format!(
            "{}\n{}\n{}\n{}\n",
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kayo_trace_summary","arguments":{"trace_path":dir_path.to_str().expect("dir")}}}),
            json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kayo_trace_replay_probe","arguments":{"trace_path":trace_s,"fork_at":0,"actions":too_many_actions}}}),
            json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"kayo_trace_replay_probe","arguments":{"trace_path":trace_s,"fork_at":0,"tape_overrides":Value::Object(too_many_overrides)}}}),
        );
        let resps = run_session(&wire, &McpArgs::default());
        assert_eq!(resps.len(), 4, "{resps:?}");
        assert_eq!(resps[1]["result"]["isError"], json!(true), "{:?}", resps[1]);
        assert!(
            resps[1]["result"]["content"][0]["text"]
                .as_str()
                .is_some_and(|t| t.contains("not a regular file")),
            "{}",
            resps[1]
        );
        assert_eq!(resps[2]["error"]["code"], JSONRPC_INVALID_PARAMS, "{}", resps[2]);
        assert_eq!(resps[3]["error"]["code"], JSONRPC_INVALID_PARAMS, "{}", resps[3]);

        // [H3] Quote/backslash-dense payload forcing fallback envelope strictly obeys max_bytes=512.
        let dense_str = "\"\\".repeat(200);
        let mut dense_map = JsonMap::new();
        for i in 0..30 {
            dense_map.insert(format!("k{i}"), Value::String(dense_str.clone()));
        }
        let bounded = bound_trace_payload(Value::Object(dense_map), 512).expect("bound dense");
        assert_eq!(bounded["truncated"], json!(true), "{bounded}");
        assert!(bounded["preview"].is_string(), "expected fallback preview: {bounded}");
        let encoded = serde_json::to_string(&bounded).expect("serialize bounded");
        assert!(
            encoded.len() <= 512,
            "fallback envelope len {} exceeded max_bytes 512: {encoded}",
            encoded.len()
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end spec cache reuse, edit invalidation, and pinned fast-path test"
    )]
    fn mcp_spec_cache_reuses_arc_across_trace_step_calls_and_invalidates_on_edit() {
        use kayo_dsl::lang::core_eval::{MachineTraceRecorder, TraceAction};
        use kayo_dsl::lang::core_ir::IntWidth;
        use kayo_dsl::lang::elaborate_spec;
        use kayo_dsl::lang::val::Val;
        use kayo_lang_verify::lang::itf_replay::{
            ReplayAction, ReplayItfMeta, export_replay_itf_string,
        };

        let tmp = tempfile::tempdir().expect("tempdir");
        let ws = tmp.path().join("ws");
        fs::create_dir_all(&ws).expect("mkdir ws");

        let spec_v1 = "
            machine Vault {
                tapes { bal: U8, }
                states { Open, Sealed, }
                rule dep(k: U8): Open -> Open { bal: b => b + k, }
                rule seal(): Open -> Sealed { bal: b, } where { requires b == 0; }
            }
        ";
        let spec_path = ws.join("vault.kayo");
        fs::write(&spec_path, spec_v1).expect("write v1");

        let core_v1 = elaborate_spec(spec_v1).expect("elaborate v1");
        let init_tapes = BTreeMap::from([("bal".to_owned(), Val::Int(IntWidth::U8, 5))]);
        let actions = vec![ReplayAction::invoke("dep", vec![Val::Int(IntWidth::U8, 3)])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let rec = MachineTraceRecorder::record(
            &core_v1,
            "Vault",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core_v1,
            "Vault",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let trace_path = ws.join("vault.itf.json");
        fs::write(
            &trace_path,
            export_replay_itf_string(&rec, &meta).expect("itf"),
        )
        .expect("write trace");

        let trace_s = trace_path.to_str().expect("trace");
        let spec_s = spec_path.to_str().expect("spec");

        let args = McpArgs {
            workspace_root: Some(ws.clone()),
            ..McpArgs::default()
        };
        let mut session = McpSession {
            args: &args,
            workspace_root: Some(fs::canonicalize(&ws).expect("canon ws")),
            pinned_spec_confined_root: None,
            initialized: false,
            protocol_version: DEFAULT_MCP_PROTOCOL_VERSION,
            pinned_digest: None,
            loaded_spec: None,
            custom_tools: Vec::new(),
            custom_tool_files: WatchedToolFiles::default(),
            pending_notifications: Vec::new(),
            trace_cache: TraceEngineCache::default(),
            spec_cache: SpecCache::default(),
        };
        let _ = session.handle_message(&json!({
            "jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}
        }));

        // First call populates SpecCache.
        let r1 = session
            .handle_message(&json!({
                "jsonrpc":"2.0","id":2,"method":"tools/call",
                "params":{"name":"kayo_trace_step","arguments":{"trace_path":trace_s,"step":1,"why_not_rule":"seal","spec_path":spec_s}}
            }))
            .expect("call 1");
        assert_eq!(r1["result"]["isError"], json!(false), "{r1}");
        assert_eq!(
            r1["result"]["structuredContent"]["why_not"]["verdict"]["kind"],
            json!("guard_false")
        );
        assert_eq!(session.spec_cache.entries.len(), 1);
        let arc_before = Arc::clone(
            &session
                .spec_cache
                .entries
                .values()
                .next()
                .expect("cached spec")
                .core,
        );

        // Second call with identical spec_path reuses the exact cached Arc<CoreProgram>.
        let r2 = session
            .handle_message(&json!({
                "jsonrpc":"2.0","id":3,"method":"tools/call",
                "params":{"name":"kayo_trace_step","arguments":{"trace_path":trace_s,"step":1,"why_not_rule":"seal","spec_path":spec_s}}
            }))
            .expect("call 2");
        assert_eq!(r2["result"]["isError"], json!(false), "{r2}");
        assert_eq!(session.spec_cache.entries.len(), 1);
        let arc_reused = Arc::clone(
            &session
                .spec_cache
                .entries
                .values()
                .next()
                .expect("cached spec")
                .core,
        );
        assert!(
            Arc::ptr_eq(&arc_before, &arc_reused),
            "repeated kayo_trace_step must reuse cached Arc<CoreProgram>"
        );

        // Edit .kayo file on disk (change guard `b == 0` -> `b == 8`, same byte length!) -> auto-invalidates!
        let spec_v2 = spec_v1.replace("requires b == 0;", "requires b == 8;");
        fs::write(&spec_path, spec_v2).expect("write v2");
        let r3 = session
            .handle_message(&json!({
                "jsonrpc":"2.0","id":4,"method":"tools/call",
                "params":{"name":"kayo_trace_step","arguments":{"trace_path":trace_s,"step":1,"why_not_rule":"seal","spec_path":spec_s}}
            }))
            .expect("call 3");
        assert_eq!(r3["result"]["isError"], json!(false), "{r3}");
        assert_eq!(
            r3["result"]["structuredContent"]["why_not"]["verdict"]["kind"],
            json!("rule_enabled"),
            "edited spec must invalidate SpecCache and re-elaborate: {r3}"
        );
        assert_eq!(session.spec_cache.entries.len(), 1);
        let arc_after = Arc::clone(
            &session
                .spec_cache
                .entries
                .values()
                .next()
                .expect("cached spec")
                .core,
        );
        assert!(
            !Arc::ptr_eq(&arc_before, &arc_after),
            "edited spec must produce a freshly elaborated Arc<CoreProgram>"
        );
        assert_ne!(
            arc_before.semantic_digest, arc_after.semantic_digest,
            "edited spec must have a distinct semantic digest"
        );

        // Also verify fast-path reuse of Arc::clone(&loaded_spec.core) when spec_path matches server --spec!
        let pinned_args = McpArgs {
            spec: Some(spec_path.clone()),
            workspace_root: Some(ws.clone()),
            ..McpArgs::default()
        };
        let mut pinned_session = McpSession {
            args: &pinned_args,
            workspace_root: Some(fs::canonicalize(&ws).expect("canon ws")),
            pinned_spec_confined_root: Some(fs::canonicalize(&ws).expect("canon ws")),
            initialized: false,
            protocol_version: DEFAULT_MCP_PROTOCOL_VERSION,
            pinned_digest: None,
            loaded_spec: None,
            custom_tools: Vec::new(),
            custom_tool_files: WatchedToolFiles::default(),
            pending_notifications: Vec::new(),
            trace_cache: TraceEngineCache::default(),
            spec_cache: SpecCache::default(),
        };
        let _ = pinned_session.handle_message(&json!({
            "jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25"}
        }));
        let pinned_ptr = Arc::as_ptr(&pinned_session.loaded_spec.as_ref().expect("loaded").core);
        let resolved = pinned_session
            .load_trace_spec(Some(spec_path))
            .expect("load pinned")
            .expect("some");
        assert_eq!(
            pinned_ptr,
            Arc::as_ptr(&resolved),
            "spec_path matching server --spec must fast-path Arc::clone(&loaded_spec.core)"
        );
        assert!(
            pinned_session.spec_cache.entries.is_empty(),
            "pinned fast-path must not populate SpecCache"
        );
    }

    #[test]
    fn mcp_spec_cache_tracks_imported_kayo_and_manifest_and_enforces_confinement_first() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let ws = tmp.path().join("ws");
        let proj = ws.join("proj");
        fs::create_dir_all(&proj).expect("mkdir proj");

        let helper_path = proj.join("helper.kayo");
        let entry_a = proj.join("main_a.kayo");
        let entry_b = proj.join("main_b.kayo");
        let manifest_path = proj.join("kayo.toml");

        fs::write(&helper_path, "pub fn thresh() -> U8 { 0 }\n").expect("write helper v1");
        fs::write(
            &entry_a,
            "import helper::{thresh};\n\
             machine Vault {\n\
                 tapes { bal: U8, }\n\
                 states { Open, Sealed, }\n\
                 rule seal(): Open -> Sealed { bal: b, } where { requires b == thresh(); }\n\
             }\n",
        )
        .expect("write main_a");
        fs::write(
            &entry_b,
            "machine AltVault {\n\
                 tapes { bal: U8, }\n\
                 states { Open, Sealed, }\n\
                 rule seal(): Open -> Sealed { bal: b, } where { requires b == 9; }\n\
             }\n",
        )
        .expect("write main_b");
        fs::write(
            &manifest_path,
            "[package]\nname = \"proj\"\nentry = \"main_a.kayo\"\n",
        )
        .expect("write kayo.toml");

        let canon_ws = fs::canonicalize(&ws).expect("canon ws");
        let mut cache = SpecCache::default();

        // (a) Editing a secondary imported `.kayo` file when `spec_path` is the entry `.kayo` file
        // invalidates the cached CoreProgram!
        let c1 = cache
            .get_or_load(&entry_a, Some(&canon_ws))
            .expect("load entry_a v1");
        let c1_hit = cache
            .get_or_load(&entry_a, Some(&canon_ws))
            .expect("hit entry_a v1");
        assert!(Arc::ptr_eq(&c1, &c1_hit), "unchanged entry + import must hit cache");

        fs::write(&helper_path, "pub fn thresh() -> U8 { 8 }\n").expect("edit helper v2");
        let c2 = cache
            .get_or_load(&entry_a, Some(&canon_ws))
            .expect("load entry_a v2 after helper edit");
        assert!(
            !Arc::ptr_eq(&c1, &c2),
            "editing imported helper.kayo must invalidate SpecCache"
        );
        assert_ne!(c1.semantic_digest, c2.semantic_digest);

        // (b) Editing `kayo.toml` (switching entry from main_a.kayo -> main_b.kayo) invalidates the cache!
        let m1 = cache
            .get_or_load(&proj, Some(&canon_ws))
            .expect("load manifest v1");
        assert!(m1.machines.iter().any(|m| m.name == "Vault"));
        let m1_hit = cache
            .get_or_load(&proj, Some(&canon_ws))
            .expect("hit manifest v1");
        assert!(Arc::ptr_eq(&m1, &m1_hit));

        fs::write(
            &manifest_path,
            "[package]\nname = \"proj\"\nentry = \"main_b.kayo\"\n",
        )
        .expect("edit kayo.toml -> main_b");
        let m2 = cache
            .get_or_load(&proj, Some(&canon_ws))
            .expect("load manifest v2");
        assert!(
            !Arc::ptr_eq(&m1, &m2),
            "editing kayo.toml must invalidate SpecCache"
        );
        assert!(
            m2.machines.iter().any(|m| m.name == "AltVault"),
            "reloaded manifest must resolve main_b.kayo"
        );

        // (c) Unconfined `spec_path` (nonexistent or outside workspace root) fails with -32602
        // BEFORE touching disk!
        let outside_nonexistent = tmp.path().join("outside_missing.kayo");
        let err_missing = cache
            .get_or_load(&outside_nonexistent, Some(&canon_ws))
            .expect_err("unconfined nonexistent path must fail");
        assert_eq!(
            err_missing.code, JSONRPC_INVALID_PARAMS,
            "unconfined path must fail with -32602 before stat/read: {err_missing:?}"
        );

        let outside_existing = tmp.path().join("outside_real.kayo");
        fs::write(&outside_existing, "fn x() -> Int { 1 }\n").expect("write outside");
        let err_existing = cache
            .get_or_load(&outside_existing, Some(&canon_ws))
            .expect_err("unconfined existing path must fail");
        assert_eq!(
            err_existing.code, JSONRPC_INVALID_PARAMS,
            "unconfined existing path must fail with -32602: {err_existing:?}"
        );
    }

    #[test]
    fn blind_test_polish_structural_slice_trim_preserves_state_and_why_value() {
        let huge_edges: Vec<Value> = (0..300)
            .map(|i| {
                json!({
                    "from_step": i,
                    "from_dim": "reserve",
                    "to_step": i + 1,
                    "to_dim": "fees",
                    "kind": "producer"
                })
            })
            .collect();
        let huge_nodes: Vec<Value> = (0..100)
            .map(|i| {
                json!({
                    "step": i,
                    "dim": "fees",
                    "rule": "auto_sweep",
                    "value": { "#bigint": i.to_string() }
                })
            })
            .collect();
        let payload = json!({
            "step": 199,
            "rule": "auto_sweep",
            "state": { "fees": { "#bigint": "2" }, "locked": { "#bigint": "704" } },
            "why_value": { "dim_path": "fees", "defining_step": 199, "rule": "auto_sweep" },
            "slice": { "nodes": huge_nodes, "edges": huge_edges }
        });
        let bounded = bound_trace_payload(payload, 2048).expect("bound");
        let serialized = serde_json::to_string(&bounded).expect("ser");
        assert!(serialized.len() <= 2048, "len={}", serialized.len());
        assert_eq!(bounded["truncated"], json!(true));
        assert_eq!(bounded["step"], json!(199));
        assert_eq!(bounded["rule"], json!("auto_sweep"));
        assert_eq!(bounded["state"]["fees"], json!({ "#bigint": "2" }));
        assert_eq!(bounded["why_value"]["defining_step"], json!(199));
        assert!(bounded.get("preview").is_none(), "structural trim should avoid raw preview fallback");
    }
}
