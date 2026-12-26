//! `kayo fmt` command: deterministic, self-checking CST-native formatter for `.kayo` files and
//! user-defined `grammar` DSLs (`FMT-21`/`FMT-22`/`FMT-26`).

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{SystemTime, UNIX_EPOCH};

use clap::Args;
use kayo_cas_core::fs::{CacheRoot, Durability, Perms, ReplaceSpec, atomic_replace};
use kayo_cas_core::{ExeStat, FileStat, is_lower_hex_digest, pinned_exe_stat};
use kayo_dsl::lang::audit::review::unified_diff;
use kayo_dsl::lang::cache::ToolchainId;
use kayo_dsl::lang::core_eval::NormativeLimits;
use kayo_dsl::lang::core_ir::CoreGrammar;
use kayo_lang_verify::lang::tool_provider::{ToolSandbox, call_tool_rule};
use kayo_lang_verify::lang::tool_registry::{DiscoveredToolHandler, discover_project_tools};
use kayo_dsl::lang::cst::parse_grammar_cst_resilient;
use kayo_dsl::lang::fmt::{
    FormatError, SmashedLineLint, SourceCorpusExclusionCache, expand_grammar_smashed_lines,
    expand_smashed_lines, fmt_policy_blake3, format_grammar_source_cow_with_lints,
    format_source_cow_with_lints, lint_grammar_smashed_lines, lint_kayo_smashed_lines,
    parse_kayo_cst, sort_imports,
};
use kayo_dsl::lang::grammar_lr::grammar_fmt_policy_blake3;
use kayo_process::{GitIndexSourceProvider, SourceProvider as _};
use serde::{Deserialize, Serialize};

use crate::CliError;

const CLEAN_INDEX_VERSION: u32 = 3;
const CLEAN_INDEX_DIR: &str = "v3";
const CLEAN_INDEX_MAX_ENTRIES: usize = 16_384;
const TOOLCHAIN_STAMP_FILENAME: &str = "toolchain.json";
/// Clock-skew slack between this process and the filesystem timestamp source.
const AMBIGUOUS_STAT_SLACK_NANOS: i128 = 2_000_000_000;
/// Minimum age before a hit rewrites an entry's `last_used` (bounds warm-run index writes).
const LAST_USED_REFRESH_SECS: u64 = 86_400;

/// Git-based file discovery flags for `kayo fmt`.
#[derive(Debug, Default, Args)]
pub struct GitScopeArgs {
    /// Format only git-staged files (`git diff -z --cached --name-only`).
    #[arg(long)]
    pub staged: bool,
    /// Format only git-changed files (`git diff -z --name-only HEAD`).
    #[arg(long)]
    pub changed: bool,
    /// Include `driver = "source"` corpus files declared in `hillclimb.toml` (excluded by default).
    #[arg(long)]
    pub include_source_corpus: bool,
}

/// Optional compiler-verified cleanup & cache control flags for `kayo fmt`.
#[derive(Debug, Default, Args)]
pub struct CleanupArgs {
    /// Disable local stat+BLAKE3 `O(1)` `--check` memoization.
    #[arg(long)]
    pub no_cache: bool,
    /// Opt-in compiler-verified cleanup: auto-expand `smashed-line` lists.
    #[arg(long)]
    pub expand_smashed: bool,
    /// Opt-in compiler-verified cleanup: sort contiguous top-level `import` blocks.
    #[arg(long)]
    pub sort_imports: bool,
}

/// Command-line arguments for `kayo fmt`.
#[derive(Debug, Default, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "clap CLI flag struct with independent boolean modes (--check/--diff/--stdout/--stdin)"
)]
pub struct FmtArgs {
    /// `.kayo` (or user-DSL) files or directories to format (defaults to current directory `.`).
    pub paths: Vec<PathBuf>,
    /// Check formatting without modifying any files (exits non-zero if any file would change).
    #[arg(long)]
    pub check: bool,
    /// Show unified diffs for files that would change without modifying any files (implies `--check`).
    #[arg(long)]
    pub diff: bool,
    /// Print formatted source for a single file to stdout without writing to disk.
    #[arg(long)]
    pub stdout: bool,
    /// Read source from stdin and write formatted output to stdout (or run `--check`/`--diff`).
    #[arg(long)]
    pub stdin: bool,
    /// Virtual file path reported in diagnostics and diffs when using `--stdin`.
    #[arg(long)]
    pub stdin_filepath: Option<PathBuf>,
    /// Optional `.kayo` specification or `kayo.toml` defining a `grammar` or `[tools]` formatter to format files of that user DSL.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
    /// Explicit `[tools]` formatter handler name (`<Handler>` or `<tool>::<Handler>`) when `--spec` exports multiple `Formatter`/`IdeFormatProvider` handlers.
    #[arg(long)]
    pub handler: Option<String>,
    /// Git & corpus-filtering scope flags.
    #[command(flatten)]
    pub scope: GitScopeArgs,
    /// Cache & compiler-verified cleanup flags.
    #[command(flatten)]
    pub cleanups: CleanupArgs,
}

#[derive(Debug, Serialize)]
struct FmtReport {
    schema: &'static str,
    check_mode: bool,
    checked: usize,
    formatted: usize,
    unchanged: usize,
    cas_hits: usize,
    skipped_source_corpus: usize,
    would_change: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    diffs: Vec<FmtDiffEntry>,
    #[serde(skip_serializing_if = "Option::is_none")]
    formatted_text: Option<String>,
    lints: Vec<FmtLintEntry>,
    errors: Vec<FmtFileError>,
}

#[derive(Debug, Serialize)]
struct FmtDiffEntry {
    path: String,
    diff: String,
}

#[derive(Debug, Serialize)]
struct FmtLintEntry {
    path: String,
    lint: SmashedLineLint,
}

#[derive(Debug, Serialize)]
struct FmtFileError {
    path: String,
    error: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    col: Option<usize>,
}

#[derive(Debug, Clone)]
struct FmtErrorDetail {
    message: String,
    line: Option<usize>,
    col: Option<usize>,
}

impl FmtErrorDetail {
    fn plain(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            line: None,
            col: None,
        }
    }

    fn from_kayo_err(err: &FormatError) -> Self {
        let (line, col) = match err {
            FormatError::InputParse(lang_err) => lang_err
                .span()
                .map_or((None, None), |sp| (Some(sp.line as usize), Some(sp.col as usize))),
            _ => (None, None),
        };
        Self {
            message: err.to_string(),
            line,
            col,
        }
    }

    fn from_grammar_err(g: &CoreGrammar, src: &str, msg: String) -> Self {
        let parsed = parse_grammar_cst_resilient(g, src);
        let (line, col) = parsed
            .diagnostics
            .first()
            .map_or((None, None), |d| (Some(d.span.line), Some(d.span.col)));
        Self {
            message: msg,
            line,
            col,
        }
    }
}

/// Whether a recorded [`FileStat`] alone proves the file is unchanged.
///
/// Mercurial's ambiguous-mtime rule: a stat is `Trusted` only when both its mtime and ctime are
/// older than the run start minus [`AMBIGUOUS_STAT_SLACK_NANOS`]. Any write after the file was
/// read lands at or after the run start, so it necessarily changes mtime or ctime even on
/// coarse-timestamp filesystems; younger stats are `HashOnly` and hit only through BLAKE3.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum StatTrust {
    Trusted,
    HashOnly,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct CleanIndexEntry {
    stat: FileStat,
    trust: StatTrust,
    content_blake3: String,
    lints: Vec<SmashedLineLint>,
    last_used: u64,
}

/// One `(toolchain, workspace)` shard of the clean index, keyed by
/// `(workspace-relative path, policy hash, flags hash)`.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct CleanIndexFile {
    version: u32,
    toolchain_hash: String,
    workspace_root: PathBuf,
    entries: BTreeMap<String, CleanIndexEntry>,
}

/// Pinned-executable stat → toolchain digest memo, so warm runs skip hashing the executable.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct ToolchainStamp {
    exe_stat: ExeStat,
    toolchain_hash: String,
}

/// `kayo fmt` clean index (`FMT-22`/`FMT-26`) at
/// `CacheRoot::fmt_clean()/v3/<toolchain[..32]>/<workspace-key>.json`.
///
/// Entries carry a [`StatTrust`] instead of relying on the index file's own mtime, are evicted
/// least-recently-used first, and are merged under an exclusive lock before an atomic replace.
struct CleanIndexStore {
    path: PathBuf,
    lock_path: PathBuf,
    toolchain_hash: String,
    workspace_root: PathBuf,
    flags_hash: String,
    run_start_nanos: i128,
    entries: BTreeMap<String, CleanIndexEntry>,
    updates: Mutex<Vec<(String, CleanIndexEntry)>>,
}

fn now_nanos() -> i128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| i128::try_from(d.as_nanos()).unwrap_or(i128::MAX))
}

fn stat_trust(stat: &FileStat, run_start_nanos: i128) -> StatTrust {
    let cutoff = run_start_nanos - AMBIGUOUS_STAT_SLACK_NANOS;
    let mtime = i128::from(stat.mtime_secs) * 1_000_000_000 + i128::from(stat.mtime_nanos);
    let ctime = i128::from(stat.ctime_secs) * 1_000_000_000 + i128::from(stat.ctime_nanos);
    if mtime < cutoff && ctime < cutoff {
        StatTrust::Trusted
    } else {
        StatTrust::HashOnly
    }
}

fn hex_prefix(bytes: &[u8], hex_len: usize) -> String {
    let full = blake3::hash(bytes).to_hex();
    full[..hex_len.min(full.len())].to_owned()
}

fn flags_hash(mode: FmtExecMode) -> String {
    hex_prefix(
        &[
            b"kayo-fmt-flags:v1\0".as_slice(),
            [u8::from(mode.expand_smashed), u8::from(mode.sort_imports)].as_slice(),
        ]
        .concat(),
        32,
    )
}

fn workspace_key(root: &Path) -> String {
    hex_prefix(
        &[b"kayo-fmt-workspace:v1\0".as_slice(), root.as_os_str().as_encoded_bytes()].concat(),
        32,
    )
}

/// Nearest ancestor of `start` holding `.git`, else `start` itself.
fn workspace_root_for(start: &Path) -> PathBuf {
    start
        .ancestors()
        .find(|dir| dir.join(".git").exists())
        .unwrap_or(start)
        .to_path_buf()
}

fn read_clean_index(path: &Path, toolchain_hash: &str, workspace_root: &Path) -> Option<BTreeMap<String, CleanIndexEntry>> {
    if !fs::symlink_metadata(path).ok()?.file_type().is_file() {
        return None;
    }
    let file = serde_json::from_slice::<CleanIndexFile>(&fs::read(path).ok()?).ok()?;
    (file.version == CLEAN_INDEX_VERSION
        && file.toolchain_hash == toolchain_hash
        && file.workspace_root == workspace_root)
        .then_some(file.entries)
}

fn write_cache_file(path: &Path, bytes: &[u8]) -> std::io::Result<FileStat> {
    atomic_replace(
        ReplaceSpec::new(path)
            .with_perms(Perms::Private0600)
            .with_durability(Durability::Cached),
        bytes,
    )
}

/// Resolves the toolchain digest, reusing the `v3/toolchain.json` memo when the pinned
/// executable's `(dev, ino, mtime, ctime, len)` still matches.
fn resolve_toolchain_hash(v3_dir: &Path) -> Option<String> {
    let stamp_path = v3_dir.join(TOOLCHAIN_STAMP_FILENAME);
    let exe_stat = pinned_exe_stat();
    if let Some(cur) = exe_stat
        && let Ok(bytes) = fs::read(&stamp_path)
        && let Ok(stamp) = serde_json::from_slice::<ToolchainStamp>(&bytes)
        && stamp.exe_stat == cur
        && is_lower_hex_digest(&stamp.toolchain_hash)
    {
        return Some(stamp.toolchain_hash);
    }
    let toolchain = ToolchainId::current();
    if !toolchain.is_persistable() {
        return None;
    }
    let toolchain_hash = toolchain.digest().to_string();
    if let Some(cur) = exe_stat
        && let Ok(bytes) = serde_json::to_vec(&ToolchainStamp {
            exe_stat: cur,
            toolchain_hash: toolchain_hash.clone(),
        })
    {
        let _ = write_cache_file(&stamp_path, &bytes);
    }
    Some(toolchain_hash)
}

fn evict_least_recently_used(entries: &mut BTreeMap<String, CleanIndexEntry>, cap: usize) {
    let excess = entries.len().saturating_sub(cap);
    if excess == 0 {
        return;
    }
    let mut by_age: Vec<(u64, String)> = entries
        .iter()
        .map(|(k, e)| (e.last_used, k.clone()))
        .collect();
    by_age.sort_unstable();
    for (_, key) in by_age.into_iter().take(excess) {
        entries.remove(&key);
    }
}

impl CleanIndexStore {
    fn open_shard(
        fmt_clean_dir: &Path,
        toolchain_hash: String,
        workspace_root: PathBuf,
        flags_hash: String,
        run_start_nanos: i128,
    ) -> Self {
        let shard = fmt_clean_dir
            .join(CLEAN_INDEX_DIR)
            .join(toolchain_hash.get(..32).unwrap_or(&toolchain_hash));
        let ws_key = workspace_key(&workspace_root);
        let path = shard.join(format!("{ws_key}.json"));
        let lock_path = shard.join(format!("{ws_key}.lock"));
        let entries = read_clean_index(&path, &toolchain_hash, &workspace_root).unwrap_or_default();
        Self {
            path,
            lock_path,
            toolchain_hash,
            workspace_root,
            flags_hash,
            run_start_nanos,
            entries,
            updates: Mutex::new(Vec::new()),
        }
    }

    #[cfg(test)]
    fn open(fmt_clean_dir: &Path, toolchain_hash: &str, workspace_root: &Path) -> Self {
        Self::open_shard(
            fmt_clean_dir,
            toolchain_hash.to_owned(),
            workspace_root.to_path_buf(),
            flags_hash(FmtExecMode {
                write: WriteMode::Check,
                expand_smashed: false,
                sort_imports: false,
            }),
            now_nanos(),
        )
    }

    /// Opens the shard for the running executable; the run-start clock is sampled before any
    /// source file is read.
    fn open_for_current_exe(fmt_clean_dir: &Path, workspace_root: PathBuf, mode: FmtExecMode) -> Option<Self> {
        let run_start_nanos = now_nanos();
        let toolchain_hash = resolve_toolchain_hash(&fmt_clean_dir.join(CLEAN_INDEX_DIR))?;
        Some(Self::open_shard(
            fmt_clean_dir,
            toolchain_hash,
            workspace_root,
            flags_hash(mode),
            run_start_nanos,
        ))
    }

    fn run_start_secs(&self) -> u64 {
        u64::try_from(self.run_start_nanos / 1_000_000_000).unwrap_or(0)
    }

    fn key(&self, policy_hash: &str, canonical_path: &Path) -> String {
        let rel = canonical_path
            .strip_prefix(&self.workspace_root)
            .unwrap_or(canonical_path);
        let rel = rel.to_str().map_or_else(
            || format!("\0os:{}", blake3::hash(rel.as_os_str().as_encoded_bytes()).to_hex()),
            |s| s.replace('\\', "/"),
        );
        format!("{rel}\0{policy_hash}\0{}", self.flags_hash)
    }

    /// Zero-read warm lookup: hits only a `Trusted` entry whose full
    /// `(dev, ino, mtime, ctime, len)` [`FileStat`] still matches.
    fn lookup_by_stat(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        stat: Option<FileStat>,
    ) -> Option<Vec<SmashedLineLint>> {
        let cur = stat?;
        let key = self.key(policy_hash, canonical_path);
        let entry = self.entries.get(&key)?;
        if entry.trust != StatTrust::Trusted || entry.stat != cur {
            return None;
        }
        if self.run_start_secs().saturating_sub(entry.last_used) > LAST_USED_REFRESH_SECS {
            self.record_entry(
                key,
                CleanIndexEntry {
                    last_used: self.run_start_secs(),
                    ..entry.clone()
                },
            );
        }
        Some(entry.lints.clone())
    }

    /// BLAKE3 content match for `HashOnly` entries or changed metadata, re-recording the entry
    /// under the current stat (which may now be `Trusted`).
    fn lookup_by_blake3(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        content_hash: &str,
        stat: Option<FileStat>,
    ) -> Option<Vec<SmashedLineLint>> {
        let key = self.key(policy_hash, canonical_path);
        let entry = self.entries.get(&key)?;
        if entry.content_blake3 != content_hash {
            return None;
        }
        if let Some(cur) = stat {
            let refreshed = CleanIndexEntry {
                stat: cur,
                trust: stat_trust(&cur, self.run_start_nanos),
                last_used: self.run_start_secs(),
                ..entry.clone()
            };
            if refreshed.stat != entry.stat
                || refreshed.trust != entry.trust
                || self.run_start_secs().saturating_sub(entry.last_used) > LAST_USED_REFRESH_SECS
            {
                self.record_entry(key, refreshed);
            }
        }
        Some(entry.lints.clone())
    }

    fn record_clean(
        &self,
        policy_hash: &str,
        canonical_path: &Path,
        canonical_bytes: &[u8],
        precomputed_hash: Option<String>,
        lints: &[SmashedLineLint],
        stat: Option<FileStat>,
    ) {
        let Some(cur) = stat else {
            return;
        };
        let key = self.key(policy_hash, canonical_path);
        let content_blake3 = precomputed_hash
            .unwrap_or_else(|| blake3::hash(canonical_bytes).to_hex().to_string());
        let entry = CleanIndexEntry {
            stat: cur,
            trust: stat_trust(&cur, self.run_start_nanos),
            content_blake3,
            lints: lints.to_vec(),
            last_used: self.run_start_secs(),
        };
        self.record_entry(key, entry);
    }

    fn record_entry(&self, key: String, entry: CleanIndexEntry) {
        if let Ok(mut guard) = self.updates.lock() {
            guard.push((key, entry));
        }
    }

    /// Persists recorded updates under an exclusive advisory lock, reloading and merging any
    /// concurrent process's entries, evicting least-recently-used entries above
    /// [`CLEAN_INDEX_MAX_ENTRIES`], and atomically replacing the shard (refusing symlinks).
    fn flush(self) {
        let pending = self.updates.into_inner().unwrap_or_default();
        if pending.is_empty() {
            return;
        }
        if let Some(parent) = self.path.parent()
            && fs::create_dir_all(parent).is_err()
        {
            return;
        }
        let lock_file = fs::OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&self.lock_path)
            .ok();
        let locked = lock_file.as_ref().is_some_and(|f| f.lock().is_ok());

        let mut merged = read_clean_index(&self.path, &self.toolchain_hash, &self.workspace_root)
            .unwrap_or(self.entries);
        let mut changed = false;
        for (k, v) in pending {
            if merged.get(&k) != Some(&v) {
                merged.insert(k, v);
                changed = true;
            }
        }
        if changed {
            evict_least_recently_used(&mut merged, CLEAN_INDEX_MAX_ENTRIES);
            let file = CleanIndexFile {
                version: CLEAN_INDEX_VERSION,
                toolchain_hash: self.toolchain_hash,
                workspace_root: self.workspace_root,
                entries: merged,
            };
            if let Ok(bytes) = serde_json::to_vec(&file) {
                let _ = write_cache_file(&self.path, &bytes);
            }
        }
        if locked && let Some(f) = lock_file {
            let _ = f.unlock();
        }
    }
}

fn file_stat_tuple(path: &Path) -> Option<FileStat> {
    FileStat::from_path(path)
}

/// Identity and permissions of a source file as observed on its open descriptor.
#[derive(Clone, Copy, Debug, Default)]
struct SourceMeta {
    stat: Option<FileStat>,
    mode: Option<u32>,
}

fn read_file_with_fstat(path: &Path) -> Result<(String, SourceMeta), std::io::Error> {
    let mut f = fs::File::open(path)?;
    let meta = f.metadata().ok();
    let stat = meta.as_ref().and_then(FileStat::from_metadata);
    #[cfg(unix)]
    let mode = meta.as_ref().map(|m| std::os::unix::fs::PermissionsExt::mode(&m.permissions()));
    #[cfg(not(unix))]
    let mode = None;
    let mut src = String::new();
    f.read_to_string(&mut src)?;
    Ok((src, SourceMeta { stat, mode }))
}

/// Loaded `[tools]` formatter handler (`IdeFormatProvider` or `Formatter`) invoked via
/// `tool_provider::call_tool_rule`.
struct ToolFormatter {
    handler: DiscoveredToolHandler,
    policy_hash: String,
}

/// Single unified formatting backend shared across `.kayo`, `--spec` `[tools]` formatters, and
/// `--spec` user DSL `[[grammar]]` formatters (`FMT-26`).
#[derive(Clone, Copy)]
enum FmtBackend<'a> {
    KayoLang,
    Generic(&'a CoreGrammar),
    Tool(&'a ToolFormatter),
}

impl FmtBackend<'_> {
    fn apply_cleanups(
        self,
        src: &str,
        mode: FmtExecMode,
    ) -> Result<Cow<'_, str>, FmtErrorDetail> {
        let mut working = Cow::Borrowed(src);
        if mode.sort_imports && matches!(self, Self::KayoLang) {
            // In polyglot auto-routing mode (`kayo fmt --sort-imports .`), non-`.kayo` DSL files
            // simply skip import sorting (explicit `--spec` + `--sort-imports` is rejected by
            // `validate_flags`).
            working = Cow::Owned(
                sort_imports(&working)
                    .map_err(|e| FmtErrorDetail::from_kayo_err(&e))?
                    .0,
            );
        }
        if mode.expand_smashed {
            working = match self {
                Self::KayoLang => Cow::Owned(
                    expand_smashed_lines(&working)
                        .map_err(|e| FmtErrorDetail::from_kayo_err(&e))?
                        .0,
                ),
                Self::Generic(g) => Cow::Owned(
                    expand_grammar_smashed_lines(g, &working)
                        .map_err(|msg| FmtErrorDetail::from_grammar_err(g, &working, msg))?
                        .0,
                ),
                Self::Tool(_) => working,
            };
        }
        Ok(working)
    }

    fn invoke_tool_formatter(tool: &ToolFormatter, src: &str) -> Result<String, FmtErrorDetail> {
        let args = serde_json::json!([src]);
        let outcome = call_tool_rule(
            &tool.handler,
            "fmt",
            &args,
            None,
            ToolSandbox::Auto,
            NormativeLimits::DEFAULT,
        )
        .map_err(|e| FmtErrorDetail::plain(e.to_string()))?;
        match outcome.result {
            serde_json::Value::String(formatted) => Ok(formatted),
            other => Err(FmtErrorDetail::plain(format!(
                "formatter tool `{}::fmt` returned non-string value: {other}",
                tool.handler.info.handler
            ))),
        }
    }

    fn format_with_tool_checked<'a>(
        tool: &ToolFormatter,
        src: &'a str,
    ) -> Result<kayo_dsl::lang::fmt::FormatCowOutput<'a>, FmtErrorDetail> {
        let first = Self::invoke_tool_formatter(tool, src)?;
        if !src.trim().is_empty() && first.trim().is_empty() {
            return Err(FmtErrorDetail::plain(format!(
                "formatter tool `{}::fmt` produced empty output (or whitespace-only) for non-empty input",
                tool.handler.info.handler
            )));
        }
        if first != src {
            let second = Self::invoke_tool_formatter(tool, &first)?;
            if second != first {
                return Err(FmtErrorDetail::plain(format!(
                    "formatter tool `{}::fmt` is not idempotent: fmt(fmt(x)) != fmt(x)",
                    tool.handler.info.handler
                )));
            }
        }
        let cow = if first == src {
            Cow::Borrowed(src)
        } else {
            Cow::Owned(first)
        };
        Ok((cow, Vec::new(), Vec::new()))
    }

    fn format_with_lints(
        self,
        src: &str,
    ) -> Result<kayo_dsl::lang::fmt::FormatCowOutput<'_>, FmtErrorDetail> {
        match self {
            Self::KayoLang => format_source_cow_with_lints(src)
                .map_err(|e| FmtErrorDetail::from_kayo_err(&e)),
            Self::Generic(g) => format_grammar_source_cow_with_lints(g, src)
                .map_err(|msg| FmtErrorDetail::from_grammar_err(g, src, msg)),
            Self::Tool(tool) => Self::format_with_tool_checked(tool, src),
        }
    }

    /// Computes lint offsets directly in input `src` coordinates (so `--check --json` `fix`
    /// byte spans on dirty files point into the actual on-disk input bytes!).
    fn lint_input(self, src: &str) -> Vec<SmashedLineLint> {
        match self {
            Self::KayoLang => {
                let parsed = parse_kayo_cst(src);
                if parsed.is_ok() {
                    lint_kayo_smashed_lines(src, &parsed)
                } else {
                    Vec::new()
                }
            }
            Self::Generic(g) => lint_grammar_smashed_lines(g, src),
            Self::Tool(_) => Vec::new(),
        }
    }
}

enum FileOutcome {
    Unchanged {
        lints: Vec<SmashedLineLint>,
        cas_hit: bool,
    },
    WouldChange {
        lints: Vec<SmashedLineLint>,
        diff: Option<String>,
    },
    Formatted(Vec<SmashedLineLint>),
    Error(FmtErrorDetail),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WriteMode {
    Write,
    Check,
    Diff,
}

#[derive(Clone, Copy)]
struct FmtExecMode {
    write: WriteMode,
    expand_smashed: bool,
    sort_imports: bool,
}

impl FmtExecMode {
    const fn is_check(self) -> bool {
        !matches!(self.write, WriteMode::Write)
    }
}

#[derive(Clone, Copy)]
struct FmtRunCtx<'a> {
    backend: FmtBackend<'a>,
    mode: FmtExecMode,
    index: Option<&'a CleanIndexStore>,
    policy_hash: &'a str,
}

/// Loaded `CoreProgram` + precomputed per-grammar `fmt_policy_blake3` hashes (shared across
/// threads via `Arc` with zero cloning).
struct LoadedSpec {
    core: Box<kayo_dsl::lang::core_ir::CoreProgram>,
    ext_to_idx: BTreeMap<String, usize>,
    policy_hashes: Vec<String>,
}

enum LazyManifestBackend {
    Grammars(Arc<LoadedSpec>),
    Tool(Arc<ToolFormatter>),
}

/// Per-`kayo.toml` lazy polyglot entry: discovery reads ONLY the tiny TOML `extensions` table,
/// deferring `load_spec_core` / tool discovery into `OnceLock` until a matching non-`.kayo` file
/// is actually formatted (zero cold-start tax on `.kayo` files — `FMT-29d`).
struct LazyManifest {
    manifest_path: PathBuf,
    ext_to_name: BTreeMap<String, Option<String>>,
    loaded: OnceLock<Result<LazyManifestBackend, String>>,
}

impl LazyManifest {
    fn get_or_load(&self) -> Result<&LazyManifestBackend, String> {
        let res = self.loaded.get_or_init(|| {
            if let Some(tool) = try_discover_tool_formatter(&self.manifest_path, None)
                .map_err(|e| e.to_string())?
            {
                return Ok(LazyManifestBackend::Tool(Arc::new(tool)));
            }
            let core = load_spec_core(&self.manifest_path).map_err(|e| e.to_string())?;
            let mut ext_to_idx = BTreeMap::new();
            for (ext, gname_opt) in &self.ext_to_name {
                match gname_opt {
                    Some(gname) => {
                        let Some(gidx) = core.grammars.iter().position(|g| {
                            g.name == *gname || core.decl_modules.source_name(&g.name) == *gname
                        }) else {
                            return Err(format!(
                                "manifest `{}` declares [[grammar]] `{gname}` which is not defined in its spec",
                                self.manifest_path.display()
                            ));
                        };
                        ext_to_idx.insert(ext.clone(), gidx);
                    }
                    None => {
                        if core.grammars.len() == 1 {
                            ext_to_idx.insert(ext.clone(), 0);
                        }
                    }
                }
            }
            let policy_hashes = core.grammars.iter().map(grammar_fmt_policy_blake3).collect();
            Ok(LazyManifestBackend::Grammars(Arc::new(LoadedSpec {
                core,
                ext_to_idx,
                policy_hashes,
            })))
        });
        res.as_ref().map_err(Clone::clone)
    }

    fn routes_extension(&self, lower_ext: &str) -> bool {
        let Some(gname_opt) = self.ext_to_name.get(lower_ext) else {
            return false;
        };
        if gname_opt.is_some() {
            return true;
        }
        match self.get_or_load() {
            Ok(LazyManifestBackend::Tool(_)) | Err(_) => true,
            Ok(LazyManifestBackend::Grammars(loaded)) => loaded.ext_to_idx.contains_key(lower_ext),
        }
    }
}

enum ResolvedBackend {
    KayoLang {
        policy_hash: String,
    },
    Generic {
        spec: Arc<LoadedSpec>,
        grammar_idx: usize,
    },
    Tool {
        tool: Arc<ToolFormatter>,
    },
}

impl ResolvedBackend {
    fn as_backend(&self) -> FmtBackend<'_> {
        match self {
            Self::KayoLang { .. } => FmtBackend::KayoLang,
            Self::Generic { spec, grammar_idx } => {
                FmtBackend::Generic(&spec.core.grammars[*grammar_idx])
            }
            Self::Tool { tool } => FmtBackend::Tool(tool),
        }
    }

    fn policy_hash(&self) -> &str {
        match self {
            Self::KayoLang { policy_hash } => policy_hash,
            Self::Generic { spec, grammar_idx } => &spec.policy_hashes[*grammar_idx],
            Self::Tool { tool } => &tool.policy_hash,
        }
    }
}

enum RouterMode {
    ExplicitSpec {
        spec: Arc<LoadedSpec>,
        grammar_idx: usize,
        allowed_extensions: BTreeSet<String>,
    },
    ExplicitTool {
        tool: Arc<ToolFormatter>,
        allowed_extensions: BTreeSet<String>,
    },
    Auto {
        manifests: Mutex<BTreeMap<PathBuf, Arc<LazyManifest>>>,
        dir_to_manifest: Mutex<BTreeMap<PathBuf, Option<PathBuf>>>,
        manifest_errors: Mutex<BTreeMap<PathBuf, String>>,
    },
}

/// Outcome of reading one candidate `kayo.toml` during routing.
enum ManifestProbe {
    Absent,
    WithoutGrammars,
    Grammars(Arc<LazyManifest>),
    /// Unreadable or malformed: routing below it is unknown, so the run must fail.
    Broken,
}

/// Single lazy workspace router unifying `.kayo`, explicit `--spec`, and multi-manifest
/// `kayo.toml` `[[grammar]]` routing across files, directories, `--stdin-filepath`, `--stdout`,
/// `--staged`/`--changed`, and `--sort-imports` (`FMT-29d`).
struct WorkspaceRouter {
    mode: RouterMode,
    kayo_policy_hash: String,
}

fn select_tool_formatter_handler(
    mut formatters: Vec<DiscoveredToolHandler>,
    explicit_handler: Option<&str>,
    spec_path: &Path,
) -> Result<Option<DiscoveredToolHandler>, CliError> {
    if let Some(explicit) = explicit_handler {
        let all_candidates: Vec<String> = formatters
            .iter()
            .map(DiscoveredToolHandler::qualified_name)
            .collect();
        formatters.retain(|h| {
            let source_name = h.core.decl_modules.source_name(&h.info.handler);
            h.info.handler == explicit
                || source_name == explicit
                || h.qualified_name() == explicit
                || format!("{}::{source_name}", h.info.tool) == explicit
        });
        match formatters.len() {
            0 => {
                let suffix = if all_candidates.is_empty() {
                    " (no `Formatter` or `IdeFormatProvider` handlers discovered)".to_owned()
                } else {
                    format!("; available: {}", all_candidates.join(", "))
                };
                return Err(CliError::InvalidArgument(format!(
                    "spec `{}`: no formatter tool handler `{explicit}` was found{suffix}",
                    spec_path.display()
                )));
            }
            1 => return Ok(Some(formatters.remove(0))),
            _ => {
                let candidates: Vec<String> = formatters
                    .iter()
                    .map(DiscoveredToolHandler::qualified_name)
                    .collect();
                return Err(CliError::InvalidArgument(format!(
                    "spec `{}`: multiple formatter tool handlers match `{explicit}` ({}); specify `--handler <tool>::<Handler>`",
                    spec_path.display(),
                    candidates.join(", ")
                )));
            }
        }
    }
    match formatters.len() {
        0 => Ok(None),
        1 => Ok(Some(formatters.remove(0))),
        _ => {
            let candidates: Vec<String> = formatters
                .iter()
                .map(DiscoveredToolHandler::qualified_name)
                .collect();
            Err(CliError::InvalidArgument(format!(
                "spec `{}` exports multiple formatter tool handlers ({}); specify `--handler <Name>`",
                spec_path.display(),
                candidates.join(", ")
            )))
        }
    }
}

fn try_discover_tool_formatter(
    spec_path: &Path,
    explicit_handler: Option<&str>,
) -> Result<Option<ToolFormatter>, CliError> {
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));
    if !is_manifest {
        if let Some(handler) = explicit_handler {
            return Err(CliError::InvalidArgument(format!(
                "`--handler {handler}` requires `--spec` to point to a `kayo.toml` manifest or project directory with `[tools]`"
            )));
        }
        return Ok(None);
    }
    let manifest_path = if spec_path.is_dir() {
        spec_path.join("kayo.toml")
    } else {
        spec_path.to_path_buf()
    };
    let manifest = kayo_dsl::lang::manifest::KayoManifest::load(&manifest_path)
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))?;
    if manifest.tools.is_empty() {
        if let Some(handler) = explicit_handler {
            return Err(CliError::InvalidArgument(format!(
                "spec `{}` declares no `[tools]` entries for `--handler {handler}`",
                spec_path.display()
            )));
        }
        return Ok(None);
    }

    let discovered = discover_project_tools(&manifest_path, None)
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))?;
    let formatters: Vec<DiscoveredToolHandler> = discovered
        .into_iter()
        .filter(|h| {
            (h.implements_effect("IdeFormatProvider") || h.implements_effect("Formatter"))
                && h.info.rules.iter().any(|r| r.name == "fmt")
        })
        .collect();

    let Some(handler) = select_tool_formatter_handler(formatters, explicit_handler, spec_path)?
    else {
        return Ok(None);
    };
    if manifest.grammars.len() > 1 && explicit_handler.is_none() {
        let grammar_names: Vec<&str> = manifest.grammars.iter().map(|g| g.name.as_str()).collect();
        return Err(CliError::InvalidArgument(format!(
            "spec `{}` declares multiple `[[grammar]]` entries ({}) with tool formatter `{}` and no per-grammar formatter binding; specify `--spec <spec> --grammar <Name>` or `--spec <spec> --handler <Name> <files>`",
            spec_path.display(),
            grammar_names.join(", "),
            handler.qualified_name()
        )));
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-fmt-tool-policy:v1\0");
    hasher.update(handler.core.compute_world1_digest().as_bytes());
    hasher.update(b"\0");
    hasher.update(handler.info.tool.as_bytes());
    hasher.update(b"\0");
    hasher.update(handler.info.handler.as_bytes());
    let policy_hash = hasher.finalize().to_hex().to_string();
    Ok(Some(ToolFormatter {
        handler,
        policy_hash,
    }))
}

fn normalize_ext_set(exts: impl IntoIterator<Item = String>) -> BTreeSet<String> {
    exts.into_iter()
        .map(|ext| ext.trim().trim_start_matches('.').to_ascii_lowercase())
        .filter(|ext| !ext.is_empty())
        .collect()
}

fn manifest_extensions_for_explicit_spec(
    spec_path: &Path,
    selected_grammar_name: Option<&str>,
    is_tool: bool,
) -> BTreeSet<String> {
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));
    if !is_manifest {
        return BTreeSet::new();
    }
    let manifest_path = if spec_path.is_dir() {
        spec_path.join("kayo.toml")
    } else {
        spec_path.to_path_buf()
    };
    let Ok(manifest) = kayo_dsl::lang::manifest::KayoManifest::load(&manifest_path) else {
        return BTreeSet::new();
    };
    if !manifest.grammars.is_empty() {
        if is_tool {
            if manifest.grammars.len() == 1 {
                return normalize_ext_set(manifest.grammars[0].extensions.iter().cloned());
            }
            return BTreeSet::new();
        }
        if let Some(gname) = selected_grammar_name {
            return manifest
                .grammars
                .iter()
                .find(|g| g.name == gname)
                .map(|decl| normalize_ext_set(decl.extensions.iter().cloned()))
                .unwrap_or_default();
        }
        return normalize_ext_set(
            manifest
                .grammars
                .iter()
                .flat_map(|g| g.extensions.iter().cloned()),
        );
    }
    if let Some(ide) = &manifest.ide {
        return normalize_ext_set(ide.extensions.iter().cloned());
    }
    BTreeSet::new()
}

impl WorkspaceRouter {
    fn for_args(args: &FmtArgs) -> Result<Self, CliError> {
        let kayo_policy_hash = fmt_policy_blake3().to_owned();
        if let Some(spec_path) = &args.spec {
            if args.grammar.is_none()
                && let Some(tool) =
                    try_discover_tool_formatter(spec_path, args.handler.as_deref())?
            {
                let allowed_extensions =
                    manifest_extensions_for_explicit_spec(spec_path, None, true);
                return Ok(Self {
                    mode: RouterMode::ExplicitTool {
                        tool: Arc::new(tool),
                        allowed_extensions,
                    },
                    kayo_policy_hash,
                });
            }
            let core = load_spec_core(spec_path)?;
            let grammar = select_grammar(&core, args.grammar.as_deref(), spec_path)?;
            let grammar_idx = core
                .grammars
                .iter()
                .position(|g| std::ptr::eq(g, grammar))
                .unwrap_or(0);
            let selected_name = core.decl_modules.source_name(&grammar.name).into_owned();
            let allowed_extensions = manifest_extensions_for_explicit_spec(
                spec_path,
                args.grammar.as_deref().or(Some(selected_name.as_str())),
                false,
            );
            let policy_hashes = core.grammars.iter().map(grammar_fmt_policy_blake3).collect();
            return Ok(Self {
                mode: RouterMode::ExplicitSpec {
                    spec: Arc::new(LoadedSpec {
                        core,
                        ext_to_idx: BTreeMap::new(),
                        policy_hashes,
                    }),
                    grammar_idx,
                    allowed_extensions,
                },
                kayo_policy_hash,
            });
        }
        if args.grammar.is_some() {
            return Err(CliError::InvalidArgument(
                "`--grammar <Name>` requires `--spec <spec>`".to_owned(),
            ));
        }
        if args.handler.is_some() {
            return Err(CliError::InvalidArgument(
                "`--handler <Name>` requires `--spec <spec>`".to_owned(),
            ));
        }
        Ok(Self {
            mode: RouterMode::Auto {
                manifests: Mutex::new(BTreeMap::new()),
                dir_to_manifest: Mutex::new(BTreeMap::new()),
                manifest_errors: Mutex::new(BTreeMap::new()),
            },
            kayo_policy_hash,
        })
    }

    const fn is_explicit_spec(&self) -> bool {
        matches!(
            self.mode,
            RouterMode::ExplicitSpec { .. } | RouterMode::ExplicitTool { .. }
        )
    }

    const fn explicit_spec_extensions(&self) -> Option<&BTreeSet<String>> {
        match &self.mode {
            RouterMode::ExplicitSpec {
                allowed_extensions, ..
            }
            | RouterMode::ExplicitTool {
                allowed_extensions, ..
            } => Some(allowed_extensions),
            RouterMode::Auto { .. } => None,
        }
    }

    /// Cached upward lookup for the nearest `kayo.toml` declaring `[[grammar]]` (reads ONLY the
    /// tiny TOML manifest, NEVER calling `load_spec_core`).
    fn nearest_lazy_manifest(&self, path: &Path) -> Option<Arc<LazyManifest>> {
        let RouterMode::Auto {
            manifests,
            dir_to_manifest,
            ..
        } = &self.mode
        else {
            return None;
        };
        let raw_dir = if path.is_dir() {
            path.to_path_buf()
        } else {
            path.parent()
                .filter(|p| !p.as_os_str().is_empty())
                .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
        };
        let start_dir = fs::canonicalize(&raw_dir).unwrap_or_else(|_| {
            let abs = if raw_dir.is_absolute() {
                raw_dir
            } else {
                std::env::current_dir()
                    .map(|cwd| cwd.join(&raw_dir))
                    .unwrap_or(raw_dir)
            };
            normalize_lexical_path(&abs)
        });
        if let Ok(guard) = dir_to_manifest.lock()
            && let Some(cached) = guard.get(&start_dir)
        {
            let mpath = cached.as_ref()?;
            return manifests.lock().ok()?.get(mpath).cloned();
        }

        let mut dir = start_dir.clone();
        let mut found: Option<(PathBuf, Arc<LazyManifest>)> = None;
        loop {
            if let Ok(guard) = dir_to_manifest.lock()
                && let Some(cached) = guard.get(&dir)
            {
                if let Some(mpath) = cached
                    && let Some(lm) = manifests.lock().ok().and_then(|m| m.get(mpath).cloned())
                {
                    found = Some((mpath.clone(), lm));
                }
                break;
            }
            match self.probe_manifest(&dir) {
                ManifestProbe::Grammars(lm) => {
                    found = Some((lm.manifest_path.clone(), lm));
                    break;
                }
                ManifestProbe::Broken => break,
                ManifestProbe::Absent | ManifestProbe::WithoutGrammars => {}
            }
            if !dir.pop() {
                break;
            }
        }
        if let Ok(mut guard) = dir_to_manifest.lock() {
            guard.insert(start_dir, found.as_ref().map(|(p, _)| p.clone()));
        }
        found.map(|(_, lm)| lm)
    }

    /// Checks if canonical directory `canon_dir` directly contains a `kayo.toml` with
    /// `[[grammar]]` declarations (keyed identically to `nearest_lazy_manifest` on
    /// `canon_dir.join("kayo.toml")` so symlinked manifests never drift or double-elaborate).
    fn manifest_directly_in_dir(&self, canon_dir: &Path) -> Option<Arc<LazyManifest>> {
        match self.probe_manifest(canon_dir) {
            ManifestProbe::Grammars(lm) => Some(lm),
            ManifestProbe::Absent | ManifestProbe::WithoutGrammars | ManifestProbe::Broken => None,
        }
    }

    /// Reads `dir/kayo.toml` (once per path) for `[[grammar]]` extension routing, recording a
    /// malformed or unreadable manifest in `manifest_errors` instead of silently skipping it.
    fn probe_manifest(&self, dir: &Path) -> ManifestProbe {
        let RouterMode::Auto {
            manifests,
            manifest_errors,
            ..
        } = &self.mode
        else {
            return ManifestProbe::Absent;
        };
        let candidate = dir.join("kayo.toml");
        if !candidate.is_file() {
            return ManifestProbe::Absent;
        }
        if let Ok(guard) = manifests.lock()
            && let Some(lm) = guard.get(&candidate)
        {
            return ManifestProbe::Grammars(Arc::clone(lm));
        }
        if manifest_errors
            .lock()
            .is_ok_and(|errors| errors.contains_key(&candidate))
        {
            return ManifestProbe::Broken;
        }
        let manifest = match kayo_dsl::lang::manifest::KayoManifest::load(&candidate) {
            Ok(manifest) => manifest,
            Err(err) => {
                if let Ok(mut errors) = manifest_errors.lock() {
                    errors.insert(candidate, err.to_string());
                }
                return ManifestProbe::Broken;
            }
        };
        let mut ext_to_name: BTreeMap<String, Option<String>> = manifest
            .grammars
            .iter()
            .flat_map(|decl| {
                decl.extensions.iter().filter_map(|ext| {
                    let norm = ext.trim().trim_start_matches('.').to_ascii_lowercase();
                    (!norm.is_empty()).then(|| (norm, Some(decl.name.clone())))
                })
            })
            .collect();
        if ext_to_name.is_empty()
            && !manifest.tools.is_empty()
            && let Some(ide) = &manifest.ide
        {
            let ide_grammar = ide
                .grammar
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_owned);
            for ext in &ide.extensions {
                let norm = ext.trim().trim_start_matches('.').to_ascii_lowercase();
                if !norm.is_empty() {
                    ext_to_name.insert(norm, ide_grammar.clone());
                }
            }
        }
        if ext_to_name.is_empty() {
            return ManifestProbe::WithoutGrammars;
        }
        manifests.lock().map_or(ManifestProbe::WithoutGrammars, |mut map| {
            ManifestProbe::Grammars(Arc::clone(map.entry(candidate.clone()).or_insert_with(|| {
                Arc::new(LazyManifest {
                    manifest_path: candidate,
                    ext_to_name,
                    loaded: OnceLock::new(),
                })
            })))
        })
    }

    /// Malformed or unreadable `kayo.toml` manifests met while routing, as `(path, error)`.
    fn manifest_errors(&self) -> Vec<(PathBuf, String)> {
        match &self.mode {
            RouterMode::Auto {
                manifest_errors, ..
            } => manifest_errors
                .lock()
                .map(|errors| errors.iter().map(|(p, e)| (p.clone(), e.clone())).collect())
                .unwrap_or_default(),
            RouterMode::ExplicitSpec { .. } | RouterMode::ExplicitTool { .. } => Vec::new(),
        }
    }

    /// Populates `dir_to_manifest` during a directory walk so subsequent `resolve_for_path` calls
    /// hit cache in `O(1)` without re-walking parent directories.
    fn cache_dir_manifest(&self, canon_dir: &Path, active: Option<&Arc<LazyManifest>>) {
        if let RouterMode::Auto {
            dir_to_manifest, ..
        } = &self.mode
            && let Ok(mut guard) = dir_to_manifest.lock()
        {
            guard.insert(
                canon_dir.to_path_buf(),
                active.map(|lm| lm.manifest_path.clone()),
            );
        }
    }

    /// Fast discovery filter (zero spec elaboration!): matches `.kayo` files and any file whose
    /// nearest `kayo.toml` declares its extension (or declared `[[grammar]]`/`[ide]` extensions in
    /// `--spec` mode).
    fn matches_path(&self, path: &Path) -> bool {
        let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
            return false;
        };
        let lower = ext.to_ascii_lowercase();
        if let Some(allowed) = self.explicit_spec_extensions() {
            return allowed.contains(&lower);
        }
        if lower == "kayo" {
            return true;
        }
        self.nearest_lazy_manifest(path)
            .is_some_and(|lm| lm.routes_extension(&lower))
    }

    /// Resolves the concrete formatter backend for `path`, lazily loading the manifest's spec
    /// ONLY when `path` matches a non-`.kayo` `[[grammar]]` extension!
    fn resolve_for_path(&self, path: Option<&Path>) -> Result<ResolvedBackend, FmtErrorDetail> {
        match &self.mode {
            RouterMode::ExplicitSpec {
                spec, grammar_idx, ..
            } => {
                return Ok(ResolvedBackend::Generic {
                    spec: Arc::clone(spec),
                    grammar_idx: *grammar_idx,
                });
            }
            RouterMode::ExplicitTool { tool, .. } => {
                return Ok(ResolvedBackend::Tool {
                    tool: Arc::clone(tool),
                });
            }
            RouterMode::Auto { .. } => {}
        }
        if let Some(p) = path
            && let Some(ext) = p.extension().and_then(|e| e.to_str())
        {
            let lower = ext.to_ascii_lowercase();
            if lower != "kayo"
                && let Some(lm) = self.nearest_lazy_manifest(p)
                && lm.ext_to_name.contains_key(&lower)
            {
                match lm.get_or_load().map_err(FmtErrorDetail::plain)? {
                    LazyManifestBackend::Tool(tool) => {
                        return Ok(ResolvedBackend::Tool {
                            tool: Arc::clone(tool),
                        });
                    }
                    LazyManifestBackend::Grammars(loaded) => {
                        if let Some(&gidx) = loaded.ext_to_idx.get(&lower) {
                            return Ok(ResolvedBackend::Generic {
                                spec: Arc::clone(loaded),
                                grammar_idx: gidx,
                            });
                        }
                    }
                }
            }
        }
        Ok(ResolvedBackend::KayoLang {
            policy_hash: self.kayo_policy_hash.clone(),
        })
    }
}

impl FmtArgs {
    const fn exec_mode(&self) -> FmtExecMode {
        let write = if self.diff {
            WriteMode::Diff
        } else if self.check {
            WriteMode::Check
        } else {
            WriteMode::Write
        };
        FmtExecMode {
            write,
            expand_smashed: self.cleanups.expand_smashed,
            sort_imports: self.cleanups.sort_imports,
        }
    }

    fn validate_flags(&self) -> Result<(), CliError> {
        if self.stdout && (self.check || self.diff) {
            return Err(CliError::InvalidArgument(
                "`--stdout` cannot be combined with `--check` or `--diff`".to_owned(),
            ));
        }
        if self.stdin && !self.paths.is_empty() {
            return Err(CliError::InvalidArgument(
                "`--stdin` cannot be combined with file paths (use `--stdin-filepath <path>`)"
                    .to_owned(),
            ));
        }
        if self.stdin && (self.scope.staged || self.scope.changed) {
            return Err(CliError::InvalidArgument(
                "`--stdin` cannot be combined with `--staged` or `--changed`".to_owned(),
            ));
        }
        if self.spec.is_some() && (self.scope.staged || self.scope.changed) && self.paths.is_empty()
        {
            return Err(CliError::InvalidArgument(
                "`--spec` with `--staged` or `--changed` requires explicit path filter(s) so non-DSL repository files are not formatted"
                    .to_owned(),
            ));
        }
        if self.spec.is_some() && self.cleanups.sort_imports {
            return Err(CliError::InvalidArgument(
                "`--sort-imports` is only supported for `.kayo` files (not `--spec`)".to_owned(),
            ));
        }
        if self.handler.is_some() && self.spec.is_none() {
            return Err(CliError::InvalidArgument(
                "`--handler <Name>` requires `--spec <spec>`".to_owned(),
            ));
        }
        if self.handler.is_some() && self.grammar.is_some() {
            return Err(CliError::InvalidArgument(
                "`--handler <Name>` cannot be combined with `--grammar <Name>`".to_owned(),
            ));
        }
        Ok(())
    }
}

/// Lexically normalizes `.` and `..` path components without touching the filesystem
/// (used when `fs::canonicalize` fails on non-existent virtual `--stdin-filepath` paths).
fn normalize_lexical_path(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp.as_os_str());
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// Executes `kayo fmt` through ONE unified lazy `WorkspaceRouter` pipeline (`FMT-29d`) and
/// returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid CLI arguments, I/O errors, or JSON serialization failure.
pub fn run(args: &FmtArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let cwd = std::env::current_dir()?;
    run_in(args, json_output, &cwd)
}

/// Fails when routing met a malformed or unreadable `kayo.toml` (single-target modes).
fn ensure_manifests_ok(router: &WorkspaceRouter) -> Result<(), CliError> {
    match router.manifest_errors().into_iter().next() {
        Some((path, err)) => Err(CliError::InvalidArgument(format!("{}: {err}", path.display()))),
        None => Ok(()),
    }
}

/// [`run`] with git discovery (`--staged`/`--changed`) and the clean-index workspace resolved
/// from `cwd`.
fn run_in(args: &FmtArgs, json_output: bool, cwd: &Path) -> Result<(bool, String), CliError> {
    args.validate_flags()?;
    let router = WorkspaceRouter::for_args(args)?;

    if args.stdin {
        let mut buf = String::new();
        std::io::stdin().read_to_string(&mut buf)?;
        let resolved = router
            .resolve_for_path(args.stdin_filepath.as_deref())
            .map_err(|e| CliError::InvalidArgument(e.message))?;
        ensure_manifests_ok(&router)?;
        return run_stdin_str(resolved.as_backend(), &buf, args, json_output);
    }

    let mode = args.exec_mode();
    let staged_index = args.scope.staged && !args.scope.changed && mode.is_check();
    let (inputs, git_top) = resolve_inputs(&router, args, cwd, staged_index)?;
    if args.stdout {
        if inputs.len() != 1 || !inputs[0].is_file() {
            return Err(CliError::InvalidArgument(
                "`kayo fmt --stdout` requires exactly one target file path".to_owned(),
            ));
        }
        let resolved = router
            .resolve_for_path(Some(&inputs[0]))
            .map_err(|e| CliError::InvalidArgument(e.message))?;
        ensure_manifests_ok(&router)?;
        return run_stdout(resolved.as_backend(), &inputs, args);
    }

    let index = open_clean_index(args, mode, cwd);
    let (active_files, skipped_source_corpus) = match git_top.filter(|_| staged_index) {
        Some(top) => discover_staged_files(&router, &inputs, args, &top)?,
        None => discover_active_files(&router, &inputs, args)?,
    };

    let mut per_file = run_parallel_lpt(&active_files, |file| {
        match router.resolve_for_path(Some(&file.display)) {
            Ok(resolved) => {
                let ctx = FmtRunCtx {
                    backend: resolved.as_backend(),
                    mode,
                    index: index.as_ref(),
                    policy_hash: resolved.policy_hash(),
                };
                process_single_file(file, ctx)
            }
            Err(err) => FileOutcome::Error(err),
        }
    });
    if let Some(store) = index {
        store.flush();
    }
    per_file.extend(
        router
            .manifest_errors()
            .into_iter()
            .map(|(path, err)| (path, FileOutcome::Error(FmtErrorDetail::plain(err)))),
    );

    let report = assemble_report(
        mode.is_check(),
        active_files.len(),
        skipped_source_corpus,
        None,
        per_file,
    );
    render_report(&report, json_output)
}

fn select_grammar<'a>(
    core: &'a kayo_dsl::lang::core_ir::CoreProgram,
    grammar_name: Option<&str>,
    spec_path: &Path,
) -> Result<&'a CoreGrammar, CliError> {
    if core.grammars.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "spec `{}` defines no `grammar` declarations",
            spec_path.display()
        )));
    }
    if let Some(name) = grammar_name {
        return core
            .grammars
            .iter()
            .find(|g| g.name == name)
            .ok_or_else(|| {
                let avail: Vec<&str> = core.grammars.iter().map(|g| g.name.as_str()).collect();
                CliError::InvalidArgument(format!(
                    "grammar `{name}` not found in `{}` (available: {})",
                    spec_path.display(),
                    avail.join(", ")
                ))
            });
    }
    if core.grammars.len() == 1 {
        return Ok(&core.grammars[0]);
    }
    let avail: Vec<&str> = core.grammars.iter().map(|g| g.name.as_str()).collect();
    Err(CliError::InvalidArgument(format!(
        "spec `{}` defines multiple grammars ({}); specify `--grammar <Name>`",
        spec_path.display(),
        avail.join(", ")
    )))
}

fn run_stdin_str(
    backend: FmtBackend<'_>,
    src: &str,
    args: &FmtArgs,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let label = args
        .stdin_filepath
        .as_ref()
        .map_or_else(|| "<stdin>".to_owned(), |p| p.display().to_string());
    let mode = args.exec_mode();
    let working = backend
        .apply_cleanups(src, mode)
        .map_err(|err| CliError::InvalidArgument(format!("{label}: {}", err.message)))?;
    let (formatted, before_lints, post_lints) = backend
        .format_with_lints(&working)
        .map_err(|err| CliError::InvalidArgument(format!("{label}: {}", err.message)))?;
    if !mode.is_check() && !json_output {
        return Ok((true, formatted.into_owned()));
    }
    let unchanged = formatted.as_ref() == src;
    let lints = if mode.is_check() && !unchanged {
        if working.as_ref() == src {
            before_lints
        } else {
            backend.lint_input(src)
        }
    } else {
        post_lints
    };
    let formatted_text = (!mode.is_check() && json_output).then(|| formatted.as_ref().to_owned());
    let outcome = if unchanged {
        FileOutcome::Unchanged {
            lints,
            cas_hit: false,
        }
    } else if mode.is_check() {
        let diff = if mode.write == WriteMode::Diff {
            let (_, _, diff_text) = unified_diff(
                src,
                formatted.as_ref(),
                &format!("a/{label}"),
                &format!("b/{label}"),
                3,
            );
            Some(diff_text)
        } else {
            None
        };
        FileOutcome::WouldChange { lints, diff }
    } else {
        FileOutcome::Formatted(lints)
    };
    let report = assemble_report(
        mode.is_check(),
        1,
        0,
        formatted_text,
        vec![(PathBuf::from(&label), outcome)],
    );
    render_report(&report, json_output)
}

/// Resolves target paths, plus the canonical git top-level for `--staged`/`--changed` runs.
///
/// With `staged_index`, staged paths are kept even when absent from the working tree, since
/// their content is read from the index.
fn resolve_inputs(
    router: &WorkspaceRouter,
    args: &FmtArgs,
    cwd: &Path,
    staged_index: bool,
) -> Result<(Vec<PathBuf>, Option<PathBuf>), CliError> {
    if args.scope.staged || args.scope.changed {
        let (top, rels) = collect_git_targets(cwd, args.scope.staged, args.scope.changed)?;
        let mut git_files: Vec<PathBuf> = rels
            .iter()
            .map(|rel| top.join(rel))
            .filter(|p| staged_index || p.is_file())
            .collect();
        git_files.retain(|p| router.matches_path(p));
        if !args.paths.is_empty() {
            // Intersect git-changed files with explicitly provided path filters when both are given.
            let canon_roots: Vec<PathBuf> = args
                .paths
                .iter()
                .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
                .collect();
            git_files.retain(|f| {
                let cf = fs::canonicalize(f).unwrap_or_else(|_| f.clone());
                canon_roots.iter().any(|root| cf.starts_with(root))
            });
        }
        git_files.sort();
        git_files.dedup();
        return Ok((git_files, Some(top)));
    }
    if args.paths.is_empty() {
        if !router.is_explicit_spec() {
            return Ok((vec![PathBuf::from(".")], None));
        }
        return Err(CliError::InvalidArgument(
            "`kayo fmt --spec <spec>` requires at least one target file or directory path"
                .to_owned(),
        ));
    }
    Ok((args.paths.clone(), None))
}

fn run_stdout(
    backend: FmtBackend<'_>,
    inputs: &[PathBuf],
    args: &FmtArgs,
) -> Result<(bool, String), CliError> {
    if inputs.len() != 1 || !inputs[0].is_file() {
        return Err(CliError::InvalidArgument(
            "`kayo fmt --stdout` requires exactly one target file path".to_owned(),
        ));
    }
    let src = fs::read_to_string(&inputs[0])?;
    let mode = args.exec_mode();
    let working = backend
        .apply_cleanups(&src, mode)
        .map_err(|err| CliError::InvalidArgument(format!("{}: {}", inputs[0].display(), err.message)))?;
    let (formatted, _, _) = backend
        .format_with_lints(&working)
        .map_err(|err| CliError::InvalidArgument(format!("{}: {}", inputs[0].display(), err.message)))?;
    Ok((true, formatted.into_owned()))
}

/// Pre-canonicalized file entry carrying display path, canonical path, and once-fetched `stat`
/// metadata across discovery, LPT scheduling, and clean-index lookup (eliminating ~4× redundant
/// `canonicalize`/`metadata` syscalls per file — `FMT-32`).
struct DiscoveredFile {
    display: PathBuf,
    canonical: PathBuf,
    stat: Option<FileStat>,
    /// Git-index blob to check instead of the working-tree file (`--staged --check`).
    staged: Option<Vec<u8>>,
}

#[cfg(test)]
fn canonical_dedup_paths(paths: Vec<PathBuf>) -> Vec<DiscoveredFile> {
    dedup_discovered_pairs(
        paths
            .into_iter()
            .map(|p| {
                let canon = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
                (p, canon)
            })
            .collect(),
    )
}

fn dedup_discovered_pairs(pairs: Vec<(PathBuf, PathBuf)>) -> Vec<DiscoveredFile> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(pairs.len());
    for (display, canonical) in pairs {
        if seen.insert(canonical.clone()) {
            let stat = file_stat_tuple(&canonical);
            out.push(DiscoveredFile {
                display,
                canonical,
                stat,
                staged: None,
            });
        }
    }
    out
}

/// Builds the `--staged --check` work list from git-index blobs of `inputs` (absolute paths
/// under the canonical git top-level `top`); a path missing from the index is an error.
fn discover_staged_files(
    router: &WorkspaceRouter,
    inputs: &[PathBuf],
    args: &FmtArgs,
    top: &Path,
) -> Result<(Vec<DiscoveredFile>, usize), CliError> {
    let mut provider = GitIndexSourceProvider::new(top);
    let mut excl_cache =
        SourceCorpusExclusionCache::with_resolver(kayo_dsl::lang::flow::resolve_source_corpus_files);
    let mut files = Vec::with_capacity(inputs.len());
    let mut skipped = 0usize;
    for abs in inputs {
        let rel = abs.strip_prefix(top).map_err(|_| {
            CliError::InvalidArgument(format!("{} is outside git work tree {}", abs.display(), top.display()))
        })?;
        if !router.is_explicit_spec() && !args.scope.include_source_corpus && excl_cache.is_excluded_canonical(abs) {
            skipped += 1;
            continue;
        }
        let blob = provider
            .read_required(rel)
            .map_err(|e| CliError::InvalidArgument(format!("--staged: {e}")))?;
        files.push(DiscoveredFile {
            display: abs.clone(),
            canonical: abs.clone(),
            stat: None,
            staged: Some(blob),
        });
    }
    Ok((files, skipped))
}

fn discover_active_files(
    router: &WorkspaceRouter,
    inputs: &[PathBuf],
    args: &FmtArgs,
) -> Result<(Vec<DiscoveredFile>, usize), CliError> {
    let mut pairs = Vec::new();
    for input in inputs {
        if !input.exists() {
            return Err(CliError::InvalidArgument(format!(
                "path does not exist: {}",
                input.display()
            )));
        }
        collect_targets(input, router, &mut pairs)?;
    }
    pairs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let files = dedup_discovered_pairs(pairs);

    if router.is_explicit_spec() || args.scope.include_source_corpus {
        return Ok((files, 0));
    }
    let mut skipped = 0usize;
    let mut active = Vec::with_capacity(files.len());
    let mut excl_cache =
        SourceCorpusExclusionCache::with_resolver(kayo_dsl::lang::flow::resolve_source_corpus_files);
    for file in files {
        if excl_cache.is_excluded_canonical(&file.canonical) {
            skipped += 1;
        } else {
            active.push(file);
        }
    }
    Ok((active, skipped))
}

/// Opens the clean-index shard for this toolchain and the workspace containing `cwd` (entries
/// are keyed by the cleanup flags, so `--expand-smashed`/`--sort-imports` runs are cached too).
fn open_clean_index(args: &FmtArgs, mode: FmtExecMode, cwd: &Path) -> Option<CleanIndexStore> {
    if args.cleanups.no_cache {
        return None;
    }
    let fmt_clean_dir = CacheRoot::user_default()?.fmt_clean();
    let cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    CleanIndexStore::open_for_current_exe(&fmt_clean_dir, workspace_root_for(&cwd), mode)
}

fn assemble_report(
    check_mode: bool,
    checked: usize,
    skipped_source_corpus: usize,
    formatted_text: Option<String>,
    per_file: Vec<(PathBuf, FileOutcome)>,
) -> FmtReport {
    let mut report = FmtReport {
        schema: "kayo-fmt/1",
        check_mode,
        checked,
        formatted: 0,
        unchanged: 0,
        cas_hits: 0,
        skipped_source_corpus,
        would_change: Vec::new(),
        diffs: Vec::new(),
        formatted_text,
        lints: Vec::new(),
        errors: Vec::new(),
    };

    for (path, outcome) in per_file {
        let path_str = path.display().to_string();
        match outcome {
            FileOutcome::Unchanged { lints, cas_hit } => {
                report.unchanged += 1;
                if cas_hit {
                    report.cas_hits += 1;
                }
                for lint in lints {
                    report.lints.push(FmtLintEntry {
                        path: path_str.clone(),
                        lint,
                    });
                }
            }
            FileOutcome::WouldChange { lints, diff } => {
                report.would_change.push(path_str.clone());
                if let Some(d) = diff {
                    report.diffs.push(FmtDiffEntry {
                        path: path_str.clone(),
                        diff: d,
                    });
                }
                for lint in lints {
                    report.lints.push(FmtLintEntry {
                        path: path_str.clone(),
                        lint,
                    });
                }
            }
            FileOutcome::Formatted(lints) => {
                report.formatted += 1;
                for lint in lints {
                    report.lints.push(FmtLintEntry {
                        path: path_str.clone(),
                        lint,
                    });
                }
            }
            FileOutcome::Error(err) => {
                report.errors.push(FmtFileError {
                    path: path_str,
                    error: err.message,
                    line: err.line,
                    col: err.col,
                });
            }
        }
    }
    report
}

/// Executes `process` across `files` on the shared `kayo_par` pool using
/// Longest-Processing-Time-first (LPT, sorted by byte size descending) dynamic claiming, then
/// restores original path order.
///
/// A panic while processing one file becomes that file's [`FileOutcome::Error`].
fn run_parallel_lpt<F>(files: &[DiscoveredFile], process: F) -> Vec<(PathBuf, FileOutcome)>
where
    F: Fn(&DiscoveredFile) -> FileOutcome + Sync,
{
    let guarded = |file: &DiscoveredFile| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| process(file))).unwrap_or_else(|_| {
            FileOutcome::Error(FmtErrorDetail::plain("formatter worker panicked on this file"))
        })
    };
    if files.len() <= 2 {
        return files
            .iter()
            .map(|f| (f.display.clone(), guarded(f)))
            .collect();
    }

    let mut order: Vec<(usize, u64)> = files
        .iter()
        .enumerate()
        .map(|(idx, f)| {
            let len = f.staged.as_ref().map_or_else(
                || f.stat.map_or(0, |s| s.len),
                |blob| u64::try_from(blob.len()).unwrap_or(u64::MAX),
            );
            (idx, len)
        })
        .collect();
    order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let mut outcomes = kayo_par::map_dynamic(&order, |&(idx, _)| (idx, guarded(&files[idx])));
    outcomes.sort_unstable_by_key(|&(idx, _)| idx);
    files
        .iter()
        .zip(outcomes.into_iter().map(|(_, outcome)| outcome))
        .map(|(f, outcome)| (f.display.clone(), outcome))
        .collect()
}

fn process_single_file(file: &DiscoveredFile, ctx: FmtRunCtx<'_>) -> FileOutcome {
    let path = file.display.as_path();
    let canon = file.canonical.as_path();

    // Index blobs have no working-tree stat and are never written back.
    let (src, meta, ctx) = if let Some(blob) = &file.staged {
        match String::from_utf8(blob.clone()) {
            Ok(src) => (src, SourceMeta::default(), FmtRunCtx { index: None, ..ctx }),
            Err(_) => {
                return FileOutcome::Error(FmtErrorDetail::plain(
                    "staged content is not valid UTF-8",
                ));
            }
        }
    } else {
        // 1. Zero-read warm stat hit on a `Trusted` entry.
        if let Some(store) = ctx.index
            && let Some(cached_lints) = store.lookup_by_stat(ctx.policy_hash, canon, file.stat)
        {
            return FileOutcome::Unchanged {
                lints: cached_lints,
                cas_hit: true,
            };
        }
        // 2. Open once and fstat the open descriptor (zero pre-read stat TOCTOU).
        match read_file_with_fstat(canon) {
            Ok((src, meta)) => (src, meta, ctx),
            Err(e) => return FileOutcome::Error(FmtErrorDetail::plain(e.to_string())),
        }
    };

    // 3. BLAKE3 content hit for `HashOnly` entries or changed metadata; the hash is reused
    //    when recording a clean result.
    let mut precomputed_hash: Option<String> = None;
    if let Some(store) = ctx.index {
        let hash = blake3::hash(src.as_bytes()).to_hex().to_string();
        if let Some(cached_lints) = store.lookup_by_blake3(ctx.policy_hash, canon, &hash, meta.stat) {
            return FileOutcome::Unchanged {
                lints: cached_lints,
                cas_hit: true,
            };
        }
        precomputed_hash = Some(hash);
    }

    let working = match ctx.backend.apply_cleanups(&src, ctx.mode) {
        Ok(w) => w,
        Err(err) => return FileOutcome::Error(err),
    };

    match ctx.backend.format_with_lints(&working) {
        Ok((formatted, before_lints, post_lints)) => {
            let input_lints_opt = (working.as_ref() == src).then_some(before_lints);
            finalize_file_outcome(
                path,
                canon,
                &src,
                &formatted,
                precomputed_hash,
                input_lints_opt,
                post_lints,
                meta,
                ctx,
            )
        }
        Err(err) => FileOutcome::Error(err),
    }
}

#[expect(clippy::too_many_arguments, reason = "internal file finalizer avoiding redundant dirty --check re-parse")]
fn finalize_file_outcome(
    display_path: &Path,
    canonical_path: &Path,
    src: &str,
    formatted: &str,
    precomputed_src_hash: Option<String>,
    input_lints_opt: Option<Vec<SmashedLineLint>>,
    post_lints: Vec<SmashedLineLint>,
    meta: SourceMeta,
    ctx: FmtRunCtx<'_>,
) -> FileOutcome {
    if formatted == src {
        if let Some(store) = ctx.index {
            store.record_clean(
                ctx.policy_hash,
                canonical_path,
                src.as_bytes(),
                precomputed_src_hash,
                &post_lints,
                meta.stat,
            );
        }
        return FileOutcome::Unchanged {
            lints: post_lints,
            cas_hit: false,
        };
    }
    if ctx.mode.is_check() {
        let diff = if ctx.mode.write == WriteMode::Diff {
            let label = display_path.display().to_string();
            let (_, _, diff_text) = unified_diff(
                src,
                formatted,
                &format!("a/{label}"),
                &format!("b/{label}"),
                3,
            );
            Some(diff_text)
        } else {
            None
        };
        // Report lints in input `src` coordinates so `--check --json` `fix.{start,end}` edits
        // apply cleanly against the unmodified file on disk (zero redundant re-parse when no
        // pre-cleanup modified `src` — `FMT-30c`)!
        let input_lints = input_lints_opt.unwrap_or_else(|| ctx.backend.lint_input(src));
        return FileOutcome::WouldChange {
            lints: input_lints,
            diff,
        };
    }
    let new_stat = match write_formatted_preserving_meta(canonical_path, formatted.as_bytes(), meta) {
        Ok(stat) => stat,
        Err(e) => return FileOutcome::Error(FmtErrorDetail::plain(e.to_string())),
    };
    if let Some(store) = ctx.index {
        store.record_clean(
            ctx.policy_hash,
            canonical_path,
            formatted.as_bytes(),
            None,
            &post_lints,
            Some(new_stat),
        );
    }
    FileOutcome::Formatted(post_lints)
}

fn load_spec_core(spec_path: &Path) -> Result<Box<kayo_dsl::lang::core_ir::CoreProgram>, CliError> {
    if spec_path.is_dir()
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
        let loaded = Box::new(
            kayo_dsl::lang::project::load_project(&manifest_path).map_err(|e| {
                CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
            })?,
        );
        return kayo_dsl::lang::check::check_and_elaborate(&loaded.program)
            .map(Box::new)
            .map_err(|e| {
                CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display()))
            });
    }
    kayo_dsl::lang::load_and_elaborate_with_overrides(spec_path, &BTreeMap::new())
        .map(|(_, core)| Box::new(core))
        .map_err(|e| CliError::InvalidArgument(format!("spec `{}`: {e}", spec_path.display())))
}

/// Replaces the canonical source file `path` with `bytes` through
/// [`kayo_cas_core::fs::atomic_replace`]: compare-and-swap against the stat observed when the
/// source was read (a concurrent edit is refused, never clobbered), original permission bits,
/// [`Durability::Cached`] (formatter output is re-derivable), and refusal of symlinks or
/// non-regular files at `path`.
fn write_formatted_preserving_meta(
    path: &Path,
    bytes: &[u8],
    meta: SourceMeta,
) -> Result<FileStat, std::io::Error> {
    let expected = meta.stat.ok_or_else(|| {
        std::io::Error::other(format!(
            "`{}` has no usable stat to guard the rewrite; not overwritten",
            path.display()
        ))
    })?;
    atomic_replace(
        ReplaceSpec::new(path)
            .expecting(Some(expected))
            .with_perms(meta.mode.map_or(Perms::Default, Perms::Mode))
            .with_durability(Durability::Cached),
        bytes,
    )
}

fn render_report(report: &FmtReport, json_output: bool) -> Result<(bool, String), CliError> {
    let clean = report.errors.is_empty() && (!report.check_mode || report.would_change.is_empty());

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)
            .map_err(|err| CliError::InvalidArgument(format!("fmt JSON: {err}")))?;
        out.push('\n');
        return Ok((clean, out));
    }

    let mut out = String::new();
    for entry in &report.diffs {
        out.push_str(&entry.diff);
        if !entry.diff.ends_with('\n') {
            out.push('\n');
        }
    }
    if report.diffs.is_empty() {
        for path in &report.would_change {
            let _ = writeln!(out, "would format: {path}");
        }
    }
    for entry in &report.lints {
        let _ = writeln!(
            out,
            "lint[smashed-line]: {}:{}:{}: {}",
            entry.path, entry.lint.line, entry.lint.col, entry.lint.message
        );
    }
    for err in &report.errors {
        let _ = writeln!(out, "error: {}: {}", err.path, err.error);
    }
    let _ = writeln!(
        out,
        "fmt: checked={}, formatted={}, unchanged={}, cas_hits={}, skipped_source_corpus={}, lints={}, errors={}",
        report.checked,
        report.formatted,
        report.unchanged,
        report.cas_hits,
        report.skipped_source_corpus,
        report.lints.len(),
        report.errors.len()
    );
    Ok((clean, out))
}

/// Resolves the canonical git top-level of `cwd` and the top-relative paths staged and/or changed
/// against `HEAD` (`git -C <top> diff -z --no-relative`, unioned for `--staged --changed`).
///
/// Non-UTF-8 paths are kept as raw bytes on Unix and refused elsewhere, never dropped.
fn collect_git_targets(cwd: &Path, staged: bool, changed: bool) -> Result<(PathBuf, Vec<PathBuf>), CliError> {
    let top_out = kayo_process::run(
        &kayo_process::ProcessSpec::new("git")
            .arg("-C")
            .arg(cwd)
            .args(["rev-parse", "--show-toplevel"]),
    )
    .map_err(|e| CliError::InvalidArgument(format!("failed to resolve git repository root: {e}")))?;
    if !top_out.success() {
        return Err(CliError::InvalidArgument(format!(
            "git rev-parse failed: {}",
            top_out.stderr_lossy().trim()
        )));
    }
    let top = PathBuf::from(top_out.stdout_lossy().trim_end_matches(['\n', '\r']));
    let top = fs::canonicalize(&top).unwrap_or(top);

    let mut rels = BTreeSet::new();
    let mut query_one = |extra_arg: &str| -> Result<(), CliError> {
        let spec = kayo_process::ProcessSpec::new("git").arg("-C").arg(&top).args([
            "diff",
            "-z",
            "--name-only",
            "--no-relative",
            "--diff-filter=ACMR",
            extra_arg,
        ]);
        let out = kayo_process::run(&spec).map_err(|e| {
            CliError::InvalidArgument(format!("failed to query git changed files: {e}"))
        })?;
        if !out.success() {
            return Err(CliError::InvalidArgument(format!(
                "git diff failed: {}",
                out.stderr_lossy().trim()
            )));
        }
        for slice in out.stdout.split(|&b| b == 0).filter(|s| !s.is_empty()) {
            rels.insert(git_path_from_bytes(slice)?);
        }
        Ok(())
    };

    if staged {
        query_one("--cached")?;
    }
    if changed {
        query_one("HEAD")?;
    }
    Ok((top, rels.into_iter().collect()))
}

fn git_path_from_bytes(bytes: &[u8]) -> Result<PathBuf, CliError> {
    #[cfg(unix)]
    let path = Some(PathBuf::from(
        <std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(bytes),
    ));
    #[cfg(not(unix))]
    let path = std::str::from_utf8(bytes).ok().map(PathBuf::from);
    path.ok_or_else(|| {
        CliError::InvalidArgument(format!(
            "git reported a non-UTF-8 path `{}` that cannot be represented here",
            String::from_utf8_lossy(bytes)
        ))
    })
}

fn collect_targets(
    path: &Path,
    router: &WorkspaceRouter,
    out: &mut Vec<(PathBuf, PathBuf)>,
) -> Result<(), CliError> {
    if path.is_file() {
        if router.is_explicit_spec() || router.matches_path(path) {
            let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
            out.push((path.to_path_buf(), canon));
        }
        return Ok(());
    }
    if let Some(allowed) = router.explicit_spec_extensions()
        && allowed.is_empty()
    {
        return Err(CliError::InvalidArgument(format!(
            "cannot format directory `{}` with `--spec`: specification declares no `[[grammar]]` (or `[ide]`) extensions; pass explicit file paths instead",
            path.display()
        )));
    }
    let canon_root = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let root_manifest = router.nearest_lazy_manifest(&canon_root);
    collect_targets_dir(path, &canon_root, router, root_manifest.as_ref(), out)
}

fn collect_targets_dir(
    dir: &Path,
    canon_dir: &Path,
    router: &WorkspaceRouter,
    inherited_manifest: Option<&Arc<LazyManifest>>,
    out: &mut Vec<(PathBuf, PathBuf)>,
) -> Result<(), CliError> {
    let local_manifest = if router.is_explicit_spec() {
        None
    } else {
        router.manifest_directly_in_dir(canon_dir)
    };
    let active_manifest = local_manifest.as_ref().or(inherited_manifest);
    if !router.is_explicit_spec() {
        router.cache_dir_manifest(canon_dir, active_manifest);
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if let Some(s) = name.to_str()
            && matches!(s, ".git" | "target" | ".lake" | "node_modules")
        {
            continue;
        }
        let ft = entry.file_type()?;
        let child = entry.path();
        if ft.is_dir() {
            let child_canon = canon_dir.join(&name);
            collect_targets_dir(&child, &child_canon, router, active_manifest, out)?;
        } else if ft.is_file() || (ft.is_symlink() && child.is_file()) {
            let matched = if let Some(allowed) = router.explicit_spec_extensions() {
                child
                    .extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|ext| allowed.contains(&ext.to_ascii_lowercase()))
            } else if let Some(ext) = child.extension().and_then(|e| e.to_str()) {
                let lower = ext.to_ascii_lowercase();
                lower == "kayo" || active_manifest.is_some_and(|lm| lm.routes_extension(&lower))
            } else {
                false
            };
            if matched {
                let child_canon = if ft.is_symlink() {
                    fs::canonicalize(&child).unwrap_or_else(|_| canon_dir.join(&name))
                } else {
                    canon_dir.join(&name)
                };
                out.push((child, child_canon));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;
    use tempfile::tempdir;

    use super::{
        CleanIndexStore, CleanupArgs, FmtArgs, FmtBackend, FmtExecMode, FmtRunCtx, GitScopeArgs,
        WriteMode, canonical_dedup_paths, file_stat_tuple, process_single_file, run, run_stdin_str,
    };

    fn test_args(path: std::path::PathBuf, check: bool, diff: bool) -> FmtArgs {
        FmtArgs {
            paths: vec![path],
            check,
            diff,
            stdout: false,
            stdin: false,
            stdin_filepath: None,
            spec: None,
            grammar: None,
            handler: None,
            scope: GitScopeArgs::default(),
            cleanups: CleanupArgs {
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
            },
        }
    }

    #[test]
    fn fmt_check_diff_write_and_source_corpus_exclusion_end_to_end() {
        let dir = tempdir().expect("create tempdir");
        fs::write(
            dir.path().join("hillclimb.toml"),
            "[spec]\nentry = \"spec/main.kayo\"\ndriver = \"source\"\n\n[[case]]\nid = \"p1\"\nfile = \"corpus/p1.kayo\"\n",
        )
        .expect("write hillclimb.toml");

        let spec_dir = dir.path().join("spec");
        let corpus_dir = dir.path().join("corpus");
        fs::create_dir_all(&spec_dir).expect("mkdir spec");
        fs::create_dir_all(&corpus_dir).expect("mkdir corpus");

        let spec_file = spec_dir.join("main.kayo");
        let corpus_file = corpus_dir.join("p1.kayo");
        let raw_spec = "pub   fn   add(x:Int,y:Int)->Int{x+y}\n";
        let raw_corpus = "test   keep_ws  {   1+2   }\n";
        fs::write(&spec_file, raw_spec).expect("write spec");
        fs::write(&corpus_file, raw_corpus).expect("write corpus");

        let (clean_diff, diff_out) =
            run(&test_args(dir.path().to_path_buf(), false, true), false).expect("fmt --diff runs");
        assert!(!clean_diff, "unformatted spec must fail --diff");
        assert!(diff_out.contains("--- a/"), "expected unified diff header:\n{diff_out}");
        assert!(diff_out.contains("+pub fn add(x: Int, y: Int) -> Int {"), "{diff_out}");
        assert_eq!(
            fs::read_to_string(&spec_file).expect("read spec"),
            raw_spec,
            "--diff must not modify files"
        );

        let (clean_before, check_out) =
            run(&test_args(dir.path().to_path_buf(), true, false), false).expect("fmt --check");
        assert!(!clean_before, "unformatted spec must fail --check");
        assert!(check_out.contains("skipped_source_corpus=1"), "{check_out}");

        let (clean_write, write_out) =
            run(&test_args(dir.path().to_path_buf(), false, false), false).expect("fmt write");
        assert!(clean_write, "fmt write must succeed: {write_out}");
        assert!(write_out.contains("formatted=1"), "{write_out}");
        assert!(write_out.contains("skipped_source_corpus=1"), "{write_out}");
        assert_eq!(
            fs::read_to_string(&corpus_file).expect("read corpus"),
            raw_corpus,
            "driver=\"source\" corpus file must remain untouched"
        );
        assert_eq!(
            fs::read_to_string(&spec_file).expect("read formatted spec"),
            "pub fn add(x: Int, y: Int) -> Int {\n    x + y\n}\n"
        );

        let (clean_after, after_out) =
            run(&test_args(dir.path().to_path_buf(), true, false), false)
                .expect("fmt --check after write");
        assert!(clean_after, "formatted tree must pass --check: {after_out}");
        assert!(after_out.contains("unchanged=1"), "{after_out}");
    }

    #[test]
    fn fmt_spec_supports_diff_directories_and_rejects_sort_imports() {
        let dir = tempdir().expect("create tempdir");
        let spec_file = dir.path().join("arith.kayo");
        fs::write(
            &spec_file,
            r#"
enum Expr { Lit(Int), Add(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar Arith: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
}
"#,
        )
        .expect("write spec");

        let sub = dir.path().join("programs");
        fs::create_dir_all(&sub).expect("mkdir");
        let ok_file = sub.join("good.arith");
        let bad_file = sub.join("bad.arith");
        fs::write(&ok_file, "1+2\n").expect("write good");
        fs::write(&bad_file, "1 + +\n").expect("write bad");

        // Directory walk under a standalone `.kayo` `--spec` without `[[grammar]]` extensions
        // must refuse cleanly; explicit files on the command line still work!
        let dir_err = run(
            &FmtArgs {
                paths: vec![sub],
                check: false,
                diff: true,
                stdout: false,
                stdin: false,
                stdin_filepath: None,
                spec: Some(spec_file.clone()),
                grammar: None,
                handler: None,
                scope: GitScopeArgs::default(),
                cleanups: CleanupArgs {
                    no_cache: true,
                    expand_smashed: false,
                    sort_imports: false,
                },
            },
            false,
        )
        .expect_err("standalone .kayo --spec without extensions must refuse directory walk");
        assert!(
            dir_err.to_string().contains("extensions"),
            "expected actionable extension hint: {dir_err}"
        );

        let args = FmtArgs {
            paths: vec![ok_file, bad_file],
            check: false,
            diff: true,
            stdout: false,
            stdin: false,
            stdin_filepath: None,
            spec: Some(spec_file.clone()),
            grammar: None,
            handler: None,
            scope: GitScopeArgs::default(),
            cleanups: CleanupArgs {
                no_cache: true,
                expand_smashed: false,
                sort_imports: false,
            },
        };
        let (clean, out) = run(&args, false).expect("spec --diff on explicit files");
        assert!(!clean);
        assert!(out.contains("+1 + 2"), "expected unified diff for good.arith:\n{out}");
        assert!(out.contains("errors=1"), "expected per-file error count:\n{out}");

        // `--sort-imports` with `--spec` errors clearly instead of silently doing nothing.
        let bad_sort = FmtArgs {
            spec: Some(spec_file),
            cleanups: CleanupArgs {
                sort_imports: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        assert!(run(&bad_sort, false).is_err());
    }

    #[test]
    fn fmt_hardening_clean_index_stdout_conflict_stdin_and_json_fix() {
        let bad = FmtArgs {
            stdout: true,
            check: true,
            ..FmtArgs::default()
        };
        assert!(run(&bad, false).is_err(), "--stdout + --check must error");

        // Dirty file with smashed-line lint: `--check --json` `fix` offsets must point into `src`!
        let dirty_crammed = "fn   f()  ->  S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
        let stdin_args = FmtArgs {
            stdin: true,
            stdin_filepath: Some(std::path::PathBuf::from("virtual/demo.kayo")),
            check: true,
            ..FmtArgs::default()
        };
        let (clean, json_out) =
            run_stdin_str(FmtBackend::KayoLang, dirty_crammed, &stdin_args, true)
                .expect("stdin json");
        assert!(!clean, "dirty input must fail --check: {json_out}");
        let v: serde_json::Value = serde_json::from_str(&json_out).expect("valid json");
        let fix_start = usize::try_from(
            v["lints"][0]["lint"]["fix"]["start"]
                .as_u64()
                .expect("fix.start"),
        )
        .expect("fix.start fits usize");
        assert!(
            dirty_crammed[fix_start..].trim_start().starts_with("beta_field_two"),
            "fix.start={fix_start} must point into original dirty `src` (got {:?})",
            &dirty_crammed[fix_start..fix_start.saturating_add(30).min(dirty_crammed.len())]
        );

        // `--stdin --json` (non-check mode) returns `formatted_text` instead of dropping it!
        let write_stdin_args = FmtArgs {
            stdin: true,
            ..FmtArgs::default()
        };
        let (ok_w, w_json) =
            run_stdin_str(FmtBackend::KayoLang, "fn f()->Int{1}\n", &write_stdin_args, true)
                .expect("stdin write json");
        assert!(ok_w);
        let wv: serde_json::Value = serde_json::from_str(&w_json).expect("valid json");
        assert_eq!(
            wv["formatted_text"].as_str(),
            Some("fn f() -> Int {\n    1\n}\n")
        );

        // Single-file stat+BLAKE3 clean index hits on warm check and supports reload-merge.
        let dir = tempdir().expect("tempdir");
        let file = dir.path().join("clean.kayo");
        let canon_src = "fn id(x: Int) -> Int {\n    x\n}\n";
        fs::write(&file, canon_src).expect("write clean.kayo");
        let cache_dir = dir.path().join("cache");
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();

        let ws = fs::canonicalize(dir.path()).expect("canon ws");
        let mut store1 = CleanIndexStore::open(&cache_dir, "tc-v1", &ws);
        store1.run_start_nanos = super::now_nanos() + 10_000_000_000;
        let ctx1 = FmtRunCtx {
            backend: FmtBackend::KayoLang,
            mode: FmtExecMode {
                write: WriteMode::Check,
                expand_smashed: false,
                sort_imports: false,
            },
            index: Some(&store1),
            policy_hash: policy,
        };
        let df = super::DiscoveredFile {
            canonical: fs::canonicalize(&file).unwrap_or_else(|_| file.clone()),
            stat: file_stat_tuple(&file),
            display: file.clone(),
            staged: None,
        };
        let out1 = process_single_file(&df, ctx1);
        assert!(matches!(
            out1,
            super::FileOutcome::Unchanged { cas_hit: false, .. }
        ));
        store1.flush();

        let store2 = CleanIndexStore::open(&cache_dir, "tc-v1", &ws);
        let canon = fs::canonicalize(&file).expect("canon");
        let stat = file_stat_tuple(&canon);
        assert!(
            store2.lookup_by_stat(policy, &canon, stat).is_some(),
            "warm clean index must hit on unchanged stat"
        );

        let deduped = canonical_dedup_paths(vec![file.clone(), dir.path().join("./clean.kayo")]);
        assert_eq!(deduped.len(), 1);
    }

    #[test]
    fn fmt_polyglot_kayo_toml_and_grammar_flag() {
        let dir = tempdir().expect("tempdir");
        fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"poly\"\nentry = \"spec.kayo\"\n\n[[grammar]]\nname = \"MiniA\"\nextensions = [\"minia\"]\n",
        )
        .expect("write kayo.toml");
        let spec_file = dir.path().join("spec.kayo");
        fs::write(
            &spec_file,
            r#"
enum Expr { Lit(Int), Add(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar MiniA: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
}
grammar MiniB: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
}
"#,
        )
        .expect("write spec");
        let dsl_file = dir.path().join("sample.minia");
        fs::write(&dsl_file, "1+2\n").expect("write minia");

        // 1. Zero-flag polyglot `kayo fmt` discovers `kayo.toml` `[[grammar]]` and formats `.minia`!
        let poly_args = FmtArgs {
            paths: vec![dir.path().to_path_buf()],
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let (ok, out) = run(&poly_args, false).expect("polyglot fmt");
        assert!(ok, "polyglot fmt failed: {out}");
        assert_eq!(fs::read_to_string(&dsl_file).expect("read"), "1 + 2\n");

        // 2. Multi-grammar `--spec` without `--grammar` errors clearly listing available grammars;
        //    passing `--grammar MiniB` succeeds!
        let ambig = FmtArgs {
            paths: vec![dsl_file.clone()],
            spec: Some(spec_file.clone()),
            check: true,
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let err = run(&ambig, false).expect_err("ambiguous multi-grammar must error");
        assert!(err.to_string().contains("MiniA") && err.to_string().contains("MiniB"));

        let explicit = FmtArgs {
            grammar: Some("MiniB".to_owned()),
            ..ambig
        };
        let (ok2, _) = run(&explicit, false).expect("explicit --grammar MiniB");
        assert!(ok2);
    }

    #[test]
    fn fmt29_workspace_router_lazy_stdin_sort_imports_multi_manifest_and_json_locs() {
        let root = tempdir().expect("tempdir");

        // Workspace A: `.minia` grammar + `.kayo` file with unsorted imports.
        let dir_a = root.path().join("ws_a");
        fs::create_dir_all(&dir_a).expect("mkdir ws_a");
        fs::write(
            dir_a.join("kayo.toml"),
            "[package]\nname = \"a\"\nentry = \"spec.kayo\"\n\n[[grammar]]\nname = \"MiniA\"\nextensions = [\"minia\"]\n",
        )
        .expect("write a kayo.toml");
        fs::write(
            dir_a.join("spec.kayo"),
            "enum E { Lit(Int), Add(E, E) }\ntokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\ngrammar MiniA: L <-> E {\n    Num(n) <-> E::Lit(n);\n    a \"+\" b <-> E::Add(a, b);\n}\n",
        )
        .expect("write a spec");
        let a_dsl = dir_a.join("prog.minia");
        fs::write(&a_dsl, "1+2\n").expect("write prog.minia");
        let a_kayo = dir_a.join("imports.kayo");
        fs::write(&a_kayo, "import z_mod;\nimport a_mod;\nfn f() -> Int { 1 }\n")
            .expect("write imports.kayo");

        // Workspace B: distinct `kayo.toml` for `.minib`!
        let dir_b = root.path().join("ws_b");
        fs::create_dir_all(&dir_b).expect("mkdir ws_b");
        fs::write(
            dir_b.join("kayo.toml"),
            "[package]\nname = \"b\"\nentry = \"spec.kayo\"\n\n[[grammar]]\nname = \"MiniB\"\nextensions = [\"minib\"]\n",
        )
        .expect("write b kayo.toml");
        fs::write(
            dir_b.join("spec.kayo"),
            "enum E { Lit(Int), Mul(E, E) }\ntokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\ngrammar MiniB: L <-> E {\n    Num(n) <-> E::Lit(n);\n    a \"*\" b <-> E::Mul(a, b);\n}\n",
        )
        .expect("write b spec");
        let b_dsl = dir_b.join("prog.minib");
        fs::write(&b_dsl, "3*4\n").expect("write prog.minib");

        // 1. Multi-manifest + `--sort-imports` in ONE invocation: sorts `.kayo` imports AND
        //    formats BOTH `.minia` (ws_a) and `.minib` (ws_b) without erroring on DSL files!
        let multi_args = FmtArgs {
            paths: vec![dir_a.clone(), dir_b.clone()],
            cleanups: CleanupArgs {
                no_cache: true,
                expand_smashed: false,
                sort_imports: true,
            },
            ..FmtArgs::default()
        };
        let (ok, out) = run(&multi_args, false).expect("multi-manifest --sort-imports");
        assert!(ok, "multi-manifest failed:\n{out}");
        assert_eq!(fs::read_to_string(&a_dsl).expect("read a"), "1 + 2\n");
        assert_eq!(fs::read_to_string(&b_dsl).expect("read b"), "3 * 4\n");
        let sorted_kayo = fs::read_to_string(&a_kayo).expect("read imports.kayo");
        assert!(
            sorted_kayo.starts_with("import a_mod;\nimport z_mod;\n"),
            "expected sorted imports in polyglot run, got:\n{sorted_kayo}"
        );

        // 2. `--stdin --stdin-filepath` resolves nearest `kayo.toml` `[[grammar]]`!
        let stdin_args = FmtArgs {
            stdin: true,
            stdin_filepath: Some(dir_a.join("virtual.minia")),
            ..FmtArgs::default()
        };
        let router = super::WorkspaceRouter::for_args(&stdin_args).expect("router");
        let resolved = router
            .resolve_for_path(stdin_args.stdin_filepath.as_deref())
            .expect("resolve minia");
        let (ok_in, fmt_in) =
            run_stdin_str(resolved.as_backend(), "7+8\n", &stdin_args, false).expect("stdin minia");
        assert!(ok_in);
        assert_eq!(fmt_in, "7 + 8\n");
    }

    #[test]
    fn fmt29_workspace_router_lazy_load_and_json_error_locs() {
        let root = tempdir().expect("tempdir");

        // 3. Lazy loading proof: a broken `kayo.toml` spec NEVER triggers when formatting `.kayo`!
        let dir_c = root.path().join("ws_c");
        fs::create_dir_all(&dir_c).expect("mkdir ws_c");
        fs::write(
            dir_c.join("kayo.toml"),
            "[package]\nname = \"broken\"\nentry = \"missing_spec.kayo\"\n\n[[grammar]]\nname = \"Never\"\nextensions = [\"never\"]\n",
        )
        .expect("write broken kayo.toml");
        let c_kayo = dir_c.join("only.kayo");
        fs::write(&c_kayo, "fn ok()->Int{1}\n").expect("write only.kayo");
        let lazy_args = FmtArgs {
            paths: vec![c_kayo.clone()],
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let (ok_lazy, out_lazy) = run(&lazy_args, false).expect("lazy .kayo must not load spec");
        assert!(ok_lazy, "lazy .kayo failed: {out_lazy}");
        assert_eq!(
            fs::read_to_string(&c_kayo).expect("read only.kayo"),
            "fn ok() -> Int {\n    1\n}\n"
        );

        // 4. Structured `line` / `col` on `FmtFileError` in `--check --json`!
        let bad_kayo = dir_c.join("bad.kayo");
        fs::write(&bad_kayo, "fn ok() -> Int {\n    1 + +\n}\n").expect("write bad.kayo");
        let err_args = FmtArgs {
            paths: vec![bad_kayo],
            check: true,
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };
        let (ok_err, err_json) = run(&err_args, true).expect("json error report");
        assert!(!ok_err);
        let ev: serde_json::Value = serde_json::from_str(&err_json).expect("valid json");
        assert_eq!(ev["errors"][0]["line"].as_u64(), Some(2));
        assert!(
            ev["errors"][0]["col"].as_u64().is_some_and(|c| c >= 1),
            "expected positive col in FmtFileError:\n{err_json}"
        );
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "covers all 12 FMT-30a CLI failure modes, cache recovery, racily-clean, and --expand-smashed combinations")]
    fn fmt30a_cli_failure_modes_cache_recovery_racily_clean_and_expand_smashed() {
        let root = tempdir().expect("tempdir");

        // 1. `--grammar` without `--spec` errors.
        let grammar_no_spec = FmtArgs {
            grammar: Some("MiniA".to_owned()),
            ..FmtArgs::default()
        };
        assert!(run(&grammar_no_spec, false).is_err());

        // 2. 0-grammar `--spec` errors.
        let no_gram_spec = root.path().join("no_grammar.kayo");
        fs::write(&no_gram_spec, "fn f() -> Int { 1 }\n").expect("write no_grammar");
        let target_file = root.path().join("t.txt");
        fs::write(&target_file, "1\n").expect("write target");
        let zero_gram = FmtArgs {
            spec: Some(no_gram_spec),
            paths: vec![target_file.clone()],
            ..FmtArgs::default()
        };
        assert!(run(&zero_gram, false).is_err());

        // 3. Unknown `--grammar` errors.
        let one_gram_spec = root.path().join("one_grammar.kayo");
        fs::write(
            &one_gram_spec,
            "enum E { Lit(Int), Add(E, E) }\ntokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\ngrammar Mini: L <-> E {\n    Num(n) <-> E::Lit(n);\n    a \"+\" b <-> E::Add(a, b);\n}\n",
        )
        .expect("write one_grammar");
        let bad_gram = FmtArgs {
            spec: Some(one_gram_spec.clone()),
            grammar: Some("DoesNotExist".to_owned()),
            paths: vec![target_file.clone()],
            ..FmtArgs::default()
        };
        assert!(run(&bad_gram, false).is_err());

        // 4. `--stdout` with a directory or `--diff` errors.
        let stdout_dir = FmtArgs {
            stdout: true,
            paths: vec![root.path().to_path_buf()],
            ..FmtArgs::default()
        };
        assert!(run(&stdout_dir, false).is_err());
        let stdout_diff = FmtArgs {
            stdout: true,
            diff: true,
            paths: vec![target_file.clone()],
            ..FmtArgs::default()
        };
        assert!(run(&stdout_diff, false).is_err());

        // 5. `--stdin` with `--staged` or `--changed` errors.
        let stdin_staged = FmtArgs {
            stdin: true,
            scope: GitScopeArgs {
                staged: true,
                ..GitScopeArgs::default()
            },
            ..FmtArgs::default()
        };
        assert!(run(&stdin_staged, false).is_err());

        // 6. `--spec` with `--staged` without explicit path filter errors!
        let spec_staged = FmtArgs {
            spec: Some(one_gram_spec.clone()),
            scope: GitScopeArgs {
                staged: true,
                ..GitScopeArgs::default()
            },
            ..FmtArgs::default()
        };
        assert!(run(&spec_staged, false).is_err());

        // 7. Non-UTF-8 `.kayo` file reports an error cleanly instead of panicking.
        let bad_utf8 = root.path().join("bad_utf8.kayo");
        fs::write(&bad_utf8, [0xff_u8, 0xfe_u8, 0xfd_u8]).expect("write bad utf8");
        let (ok_utf8, json_utf8) = run(
            &FmtArgs {
                paths: vec![bad_utf8],
                check: true,
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            true,
        )
        .expect("non-utf8 returns report");
        assert!(!ok_utf8);
        let uv: serde_json::Value = serde_json::from_str(&json_utf8).expect("valid json");
        assert_eq!(uv["errors"].as_array().map(Vec::len), Some(1));

        // 8. Broken lazy `kayo.toml` errors ONLY when formatting a file with its matching extension.
        let broken_dir = root.path().join("broken_ws");
        fs::create_dir_all(&broken_dir).expect("mkdir broken_ws");
        fs::write(
            broken_dir.join("kayo.toml"),
            "[package]\nname = \"b\"\nentry = \"missing.kayo\"\n\n[[grammar]]\nname = \"G\"\nextensions = [\"brk\"]\n",
        )
        .expect("write broken kayo.toml");
        let brk_file = broken_dir.join("demo.brk");
        fs::write(&brk_file, "1+2\n").expect("write demo.brk");
        let (ok_brk, json_brk) = run(
            &FmtArgs {
                paths: vec![brk_file],
                check: true,
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            true,
        )
        .expect("broken lazy manifest reports file error");
        assert!(!ok_brk);
        let bv: serde_json::Value = serde_json::from_str(&json_brk).expect("valid json");
        assert_eq!(bv["errors"].as_array().map(Vec::len), Some(1));

        // 9. A corrupt clean-index shard recovers cleanly (empty index, no crash).
        let cache_dir = root.path().join("corrupt_cache");
        let ws = fs::canonicalize(root.path()).expect("canon ws");
        let shard_path = CleanIndexStore::open(&cache_dir, "tc-v1", &ws).path;
        fs::create_dir_all(shard_path.parent().expect("shard dir")).expect("mkdir shard");
        fs::write(&shard_path, b"{not valid json!!!").expect("write corrupt index");
        let recovered = CleanIndexStore::open(&cache_dir, "tc-v1", &ws);
        assert!(recovered.entries.is_empty());

        // 10. Ambiguous-mtime guard: a stat recorded within the slack of the run start is
        //     `HashOnly`, so `lookup_by_stat` declines and BLAKE3 must confirm the content.
        let racy_file = root.path().join("racy.kayo");
        let racy_src = b"fn f() -> Int {\n    1\n}\n";
        fs::write(&racy_file, racy_src).expect("write racy");
        let canon = fs::canonicalize(&racy_file).expect("canon");
        let stat = file_stat_tuple(&canon);
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();
        let store_racy = CleanIndexStore::open(&cache_dir, "tc-v1", &ws);
        store_racy.record_clean(policy, &canon, racy_src, None, &[], stat);
        store_racy.flush();
        let reopened = CleanIndexStore::open(&cache_dir, "tc-v1", &ws);
        assert!(
            reopened.lookup_by_stat(policy, &canon, stat).is_none(),
            "a stat as young as the run start must not be trusted"
        );
        let hash = blake3::hash(racy_src).to_hex().to_string();
        assert!(reopened.lookup_by_blake3(policy, &canon, &hash, stat).is_some());

        // 11. Lexical `..` normalization in `nearest_lazy_manifest` for non-existent `--stdin-filepath`.
        let sub_virtual = broken_dir.join("nested/../virtual_nonexistent.brk");
        let router = super::WorkspaceRouter::for_args(&FmtArgs {
            stdin: true,
            stdin_filepath: Some(sub_virtual.clone()),
            ..FmtArgs::default()
        })
        .expect("router");
        assert!(
            router.nearest_lazy_manifest(&sub_virtual).is_some(),
            "lexical normalization must locate parent kayo.toml for non-existent path with `..`"
        );

        // 12. `--expand-smashed` works cleanly with `--check`, `--diff`, `--json`, and `--spec`.
        let smashed_file = root.path().join("smashed.kayo");
        fs::write(
            &smashed_file,
            "fn f() -> List<Int> {\n    [1000000000000000000, 2000000000000000000, 3000000000000000000, 4000000000000000000, 5000000000000000000, 6000000000000000000, 7000000000000000000]\n}\n",
        )
        .expect("write smashed");
        let (expand_check_ok, json_ec) = run(
            &FmtArgs {
                paths: vec![smashed_file.clone()],
                check: true,
                cleanups: CleanupArgs {
                    expand_smashed: true,
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            true,
        )
        .expect("--expand-smashed --check --json");
        assert!(
            !expand_check_ok,
            "smashed file must need change under --expand-smashed --check"
        );
        let ecv: serde_json::Value = serde_json::from_str(&json_ec).expect("valid json");
        assert_eq!(ecv["would_change"].as_array().map(Vec::len), Some(1));

        let (expand_diff_ok, diff_out) = run(
            &FmtArgs {
                paths: vec![smashed_file],
                diff: true,
                cleanups: CleanupArgs {
                    expand_smashed: true,
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("--expand-smashed --diff");
        assert!(!expand_diff_ok);
        assert!(diff_out.contains("+++ b/"), "expected unified diff:\n{diff_out}");

        let dsl_smashed = root.path().join("smashed.mini");
        fs::write(&dsl_smashed, "1+2\n").expect("write smashed.mini");
        let (expand_spec_ok, _) = run(
            &FmtArgs {
                spec: Some(one_gram_spec),
                paths: vec![dsl_smashed],
                check: true,
                cleanups: CleanupArgs {
                    expand_smashed: true,
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("--expand-smashed --spec --check");
        assert!(!expand_spec_ok);
    }

    #[test]
    fn clean_index_fail_closed_exe_stat_persist_and_dangling_symlink() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let cache_dir = tmp.path().join("cas");
        let sample = tmp.path().join("clean.kayo");
        fs::write(&sample, "fn ok() -> Int {\n    1\n}\n").expect("write sample");
        let canon = fs::canonicalize(&sample).expect("canon");
        let stat = file_stat_tuple(&canon);
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();

        let ws = fs::canonicalize(tmp.path()).expect("canon ws");

        // 1. An entry recorded long after the file's mtime/ctime is `Trusted` and hits by stat.
        let mut store = CleanIndexStore::open(&cache_dir, "tc-test", &ws);
        store.run_start_nanos = super::now_nanos() + 10_000_000_000;
        store.record_clean(policy, &canon, b"fn ok() -> Int {\n    1\n}\n", None, &[], stat);
        store.flush();
        let reopened = CleanIndexStore::open(&cache_dir, "tc-test", &ws);
        assert!(reopened.lookup_by_stat(policy, &canon, stat).is_some());

        // 2. The same entry is invisible under another toolchain or workspace shard.
        assert!(
            CleanIndexStore::open(&cache_dir, "tc-other", &ws)
                .lookup_by_stat(policy, &canon, stat)
                .is_none()
        );
        let other_ws = CleanIndexStore::open(&cache_dir, "tc-test", &ws.join("nested"));
        assert_ne!(other_ws.path, reopened.path);
        assert!(other_ws.lookup_by_stat(policy, &canon, stat).is_none());

        // 3. Directory walk skips dangling symlinks cleanly without failing.
        #[cfg(unix)]
        {
            let dir = tmp.path().join("walk_dir");
            fs::create_dir_all(&dir).expect("mkdir");
            fs::write(dir.join("real.kayo"), "fn a() -> Int {\n    1\n}\n").expect("write real");
            std::os::unix::fs::symlink(dir.join("missing.kayo"), dir.join("dangling.kayo"))
                .expect("symlink");
            let router = super::WorkspaceRouter::for_args(&FmtArgs::default()).expect("router");
            let (active, _) = super::discover_active_files(&router, &[dir], &FmtArgs::default())
                .expect("discover must skip dangling symlink");
            assert_eq!(active.len(), 1);
            assert!(active[0].display.ends_with("real.kayo"));
        }

        // 4. Same `(mtime, len)` with different `(ino, ctime)` (e.g. `mv b.kayo a.kayo`) must MISS `lookup_by_stat`!
        let mut swapped_stat = stat.expect("stat");
        swapped_stat.ino = swapped_stat.ino.wrapping_add(1);
        assert!(
            reopened
                .lookup_by_stat(policy, &canon, Some(swapped_stat))
                .is_none(),
            "file replacement with identical (mtime, len) but different inode must fail closed"
        );
    }

    #[test]
    fn clean_index_keys_flags_evicts_lru_and_refuses_symlinked_shards() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let cache_dir = tmp.path().join("cas");
        let ws = fs::canonicalize(tmp.path()).expect("canon ws");
        let sample = ws.join("a.kayo");
        let src = b"fn ok() -> Int {\n    1\n}\n";
        fs::write(&sample, src).expect("write sample");
        let stat = file_stat_tuple(&sample);
        let policy = kayo_dsl::lang::fmt::fmt_policy_blake3();

        let mut plain = CleanIndexStore::open(&cache_dir, "tc", &ws);
        plain.run_start_nanos = super::now_nanos() + 10_000_000_000;
        assert!(plain.key(policy, &sample).starts_with("a.kayo\0"), "keys are workspace-relative");
        plain.record_clean(policy, &sample, src, None, &[], stat);
        plain.flush();

        // Cleanup flags are part of the key.
        let mut expanding = CleanIndexStore::open(&cache_dir, "tc", &ws);
        expanding.flags_hash = super::flags_hash(FmtExecMode {
            write: WriteMode::Check,
            expand_smashed: true,
            sort_imports: false,
        });
        assert!(expanding.lookup_by_stat(policy, &sample, stat).is_none());
        assert!(CleanIndexStore::open(&cache_dir, "tc", &ws).lookup_by_stat(policy, &sample, stat).is_some());

        // Least-recently-used entries go first.
        let mut entries = CleanIndexStore::open(&cache_dir, "tc", &ws).entries;
        let template = entries.values().next().cloned().expect("one entry");
        for age in 0..5_u64 {
            entries.insert(format!("old{age}"), super::CleanIndexEntry { last_used: age, ..template.clone() });
        }
        super::evict_least_recently_used(&mut entries, 3);
        assert_eq!(entries.len(), 3);
        assert!(entries.keys().any(|k| k.starts_with("a.kayo")));
        assert!(!entries.contains_key("old0") && !entries.contains_key("old1"));

        // A symlinked shard is neither read nor overwritten.
        #[cfg(unix)]
        {
            let shard = CleanIndexStore::open(&cache_dir, "tc", &ws).path;
            let decoy = tmp.path().join("decoy.json");
            fs::rename(&shard, &decoy).expect("move shard");
            std::os::unix::fs::symlink(&decoy, &shard).expect("symlink shard");
            let through_link = CleanIndexStore::open(&cache_dir, "tc", &ws);
            assert!(through_link.entries.is_empty(), "symlinked shard must not be trusted");
            through_link.record_clean(policy, &sample, src, None, &[], stat);
            through_link.flush();
            assert!(fs::symlink_metadata(&shard).expect("shard").file_type().is_symlink());
        }
    }

    #[test]
    fn formatter_writes_are_compare_and_swap_and_keep_permissions() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let target = tmp.path().join("t.kayo");
        fs::write(&target, "fn a()->Int{1}\n").expect("write");
        #[cfg(unix)]
        fs::set_permissions(&target, std::os::unix::fs::PermissionsExt::from_mode(0o640)).expect("chmod");
        let (_, meta) = super::read_file_with_fstat(&target).expect("read");

        let new_stat = super::write_formatted_preserving_meta(&target, b"fn a() -> Int {\n    1\n}\n", meta)
            .expect("unchanged target is replaced");
        assert_eq!(Some(new_stat), file_stat_tuple(&target));
        #[cfg(unix)]
        assert_eq!(
            std::os::unix::fs::PermissionsExt::mode(&fs::metadata(&target).expect("meta").permissions()) & 0o777,
            0o640
        );

        // The stat observed before the first write no longer matches: a concurrent edit wins.
        fs::write(&target, "fn edited() -> Int {\n    2\n}\n").expect("concurrent edit");
        let err = super::write_formatted_preserving_meta(&target, b"clobber\n", meta)
            .expect_err("stale stat must be refused");
        assert!(matches!(
            kayo_cas_core::fs::replace_refusal(&err),
            Some(kayo_cas_core::fs::ReplaceRefusal::TargetChanged { .. })
        ));
        assert_eq!(fs::read_to_string(&target).expect("read"), "fn edited() -> Int {\n    2\n}\n");

        #[cfg(unix)]
        {
            let link = tmp.path().join("link.kayo");
            std::os::unix::fs::symlink(&target, &link).expect("symlink");
            let (_, link_meta) = super::read_file_with_fstat(&link).expect("read link");
            assert!(super::write_formatted_preserving_meta(&link, b"x\n", link_meta).is_err());
            assert_eq!(fs::read_to_string(&target).expect("read"), "fn edited() -> Int {\n    2\n}\n");
        }
    }

    #[test]
    fn malformed_kayo_toml_fails_check_instead_of_skipping_dsl_files() {
        let tmp = tempfile::tempdir().expect("tempdir");
        fs::write(tmp.path().join("kayo.toml"), "[package\nname = ").expect("write kayo.toml");
        let dsl = tmp.path().join("foo.mydsl");
        fs::write(&dsl, "1+2\n").expect("write dsl");
        for target in [tmp.path().to_path_buf(), dsl] {
            let (ok, json) = run(&test_args(target, true, false), true).expect("report");
            assert!(!ok, "malformed kayo.toml must fail --check: {json}");
            let v: serde_json::Value = serde_json::from_str(&json).expect("json");
            assert!(
                v["errors"]
                    .as_array()
                    .is_some_and(|errs| errs.iter().any(|e| e["path"].as_str().is_some_and(|p| p.ends_with("kayo.toml")))),
                "{json}"
            );
        }
    }

    #[test]
    fn staged_check_reads_index_blobs_not_the_working_tree() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let repo = fs::canonicalize(tmp.path()).expect("canon");
        let git = |args: &[&str]| {
            kayo_process::run(
                &kayo_process::ProcessSpec::new("git")
                    .arg("-C")
                    .arg(&repo)
                    .args(["-c", "user.name=kayo", "-c", "user.email=kayo@example.invalid"])
                    .args(["-c", "commit.gpgsign=false"])
                    .args(args),
            )
            .is_ok_and(|out| out.success())
        };
        if !git(&["init", "-q"]) {
            return;
        }
        fs::write(repo.join("README"), "x\n").expect("readme");
        assert!(git(&["add", "README"]) && git(&["commit", "-q", "-m", "init"]));
        let file = repo.join("a.kayo");
        let formatted = "fn a() -> Int {\n    1\n}\n";
        let unformatted = "fn a()->Int{1}\n";
        let staged_args = FmtArgs {
            check: true,
            scope: GitScopeArgs {
                staged: true,
                ..GitScopeArgs::default()
            },
            cleanups: CleanupArgs {
                no_cache: true,
                ..CleanupArgs::default()
            },
            ..FmtArgs::default()
        };

        fs::write(&file, unformatted).expect("stage unformatted");
        assert!(git(&["add", "a.kayo"]));
        fs::write(&file, formatted).expect("clean working tree");
        let (ok, out) = super::run_in(&staged_args, false, &repo).expect("staged check");
        assert!(!ok && out.contains("would format"), "index blob must be checked: {out}");

        fs::write(&file, formatted).expect("stage formatted");
        assert!(git(&["add", "a.kayo"]));
        fs::write(&file, unformatted).expect("dirty working tree");
        let (ok, out) = super::run_in(&staged_args, false, &repo).expect("staged check");
        assert!(ok, "unstaged working-tree edits must not fail --staged --check: {out}");
    }

    #[test]
    fn manifest_exclusion_cache_racily_clean_and_symlink_corpus() {
        let tmp = tempfile::tempdir().expect("tempdir");
        // 5. Fresh per-run `hillclimb.toml` exclusion + recursive nested `project` dir exclusion.
        let hc_dir = tmp.path().join("hc_cached");
        fs::create_dir_all(hc_dir.join("corpus/pkg/sub")).expect("mkdir pkg");
        fs::create_dir_all(hc_dir.join("spec")).expect("mkdir spec");
        fs::write(
            hc_dir.join("hillclimb.toml"),
            "[spec]\nentry = \"spec/main.kayo\"\ndriver = \"source\"\n\n[[case]]\nid = \"p1\"\nproject = \"corpus/pkg/kayo.toml\"\n",
        )
        .expect("write hillclimb.toml");
        fs::write(
            hc_dir.join("corpus/pkg/kayo.toml"),
            "[package]\nname = \"p1\"\nentry = \"main.kayo\"\n",
        )
        .expect("write pkg kayo.toml");
        fs::write(hc_dir.join("corpus/pkg/sub/nested.kayo"), "fn x()->Int{1}\n").expect("write nested");
        fs::write(hc_dir.join("spec/main.kayo"), "fn main() -> Int {\n    1\n}\n").expect("write spec");
        let discover = || {
            let router = super::WorkspaceRouter::for_args(&FmtArgs::default()).expect("router");
            super::discover_active_files(&router, std::slice::from_ref(&hc_dir), &FmtArgs::default())
                .expect("discover")
        };
        let (active_hc, skipped_hc) = discover();
        assert_eq!(skipped_hc, 1, "nested project subdir file must be excluded");
        assert_eq!(active_hc.len(), 1);
        assert!(active_hc[0].display.ends_with("spec/main.kayo"));

        // 6. Exclusions are never persisted: an immediate manifest edit takes effect next run.
        fs::write(
            hc_dir.join("hillclimb.toml"),
            "[spec]\nentry = \"spec/main.kayo\"\ndriver = \"source\"\n",
        )
        .expect("rewrite hillclimb.toml");
        let (active_after, skipped_after) = discover();
        assert_eq!(skipped_after, 0, "{:?}", active_after.iter().map(|f| &f.display).collect::<Vec<_>>());
        assert_eq!(active_after.len(), 2);

        // 7. Symlinked relative corpus file (`corpus/link.kayo -> real.kayo`) must be excluded!
        #[cfg(unix)]
        {
            let sym_dir = tmp.path().join("hc_symlink_corpus");
            fs::create_dir_all(sym_dir.join("corpus")).expect("mkdir corpus");
            fs::create_dir_all(sym_dir.join("spec")).expect("mkdir spec");
            fs::write(sym_dir.join("corpus/real.kayo"), "fn x()->Int{1}\n").expect("write real");
            std::os::unix::fs::symlink(
                sym_dir.join("corpus/real.kayo"),
                sym_dir.join("corpus/link.kayo"),
            )
            .expect("symlink");
            fs::write(sym_dir.join("spec/main.kayo"), "fn main() -> Int {\n    1\n}\n")
                .expect("write spec");
            fs::write(
                sym_dir.join("hillclimb.toml"),
                "[spec]\nentry = \"spec/main.kayo\"\ndriver = \"source\"\n\n[[case]]\nid = \"s1\"\nfile = \"corpus/link.kayo\"\n",
            )
            .expect("write hillclimb.toml");
            let router_sym = super::WorkspaceRouter::for_args(&FmtArgs::default()).expect("router");
            let (active_sym, skipped_sym) = super::discover_active_files(
                &router_sym,
                std::slice::from_ref(&sym_dir),
                &FmtArgs::default(),
            )
            .expect("discover symlink corpus");
            assert_eq!(skipped_sym, 1, "symlinked relative corpus file must be excluded");
            assert_eq!(active_sym.len(), 1);
            assert!(active_sym[0].display.ends_with("spec/main.kayo"));
        }
    }

    #[test]
    fn fmt_spec_discovers_tools_formatter_handler_and_falls_back_to_grammar() {
        let tmp = tempdir().expect("tempdir");

        // 1. Project with `[tools]` implementing `IdeFormatProvider` (and a second `Formatter`
        //    handler selectable via `--handler`).
        let tool_spec = tmp.path().join("tool_fmt_spec");
        fs::create_dir_all(tool_spec.join("src")).expect("mkdir src");
        fs::create_dir_all(tool_spec.join("tools")).expect("mkdir tools");
        fs::write(
            tool_spec.join("kayo.toml"),
            "[package]\nname = \"tool-fmt\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(tool_spec.join("src/main.kayo"), "pub fn noop() -> U8 { 0 }\n")
            .expect("write src/main.kayo");
        fs::write(
            tool_spec.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_prefix(src: Str) -> Str {\n\
                 if Str::starts_with(src, \"FMT:\") { src } else { \"FMT:\" ++ src }\n\
             }\n\
             pub machine PrefixFmt : IdeFormatProvider {\n\
                 rule fmt = fmt_prefix;\n\
             }\n",
        )
        .expect("write tools/fmt.kayo");

        let target = tmp.path().join("sample.dsl");
        fs::write(&target, "hello\n").expect("write target");

        // `--check` fails before formatting.
        let (clean_before, out_before) = run(
            &FmtArgs {
                paths: vec![target.clone()],
                check: true,
                spec: Some(tool_spec.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("tool fmt --check");
        assert!(!clean_before, "unformatted target must fail --check: {out_before}");

        // `--stdout` prints formatted output without modifying disk.
        let (clean_stdout, out_stdout) = run(
            &FmtArgs {
                paths: vec![target.clone()],
                stdout: true,
                spec: Some(tool_spec.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("tool fmt --stdout");
        assert!(clean_stdout);
        assert_eq!(out_stdout, "FMT:hello\n");
        assert_eq!(fs::read_to_string(&target).expect("read target"), "hello\n");

        // In-place write formats file cleanly, then `--check` passes.
        let (clean_write, out_write) = run(
            &FmtArgs {
                paths: vec![target.clone()],
                spec: Some(tool_spec.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("tool fmt write");
        assert!(clean_write, "{out_write}");
        assert_eq!(
            fs::read_to_string(&target).expect("read formatted target"),
            "FMT:hello\n"
        );
        let (clean_after, _) = run(
            &FmtArgs {
                paths: vec![target.clone()],
                check: true,
                spec: Some(tool_spec.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("tool fmt --check after write");
        assert!(clean_after);

        // 2. Add a second `Formatter` handler -> ambiguous without `--handler`, works with `--handler`.
        fs::write(
            tool_spec.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             pub effect Formatter { fn fmt(src: Str) -> Str; }\n\
             fn fmt_a(src: Str) -> Str { if Str::starts_with(src, \"A:\") { src } else { \"A:\" ++ src } }\n\
             fn fmt_b(src: Str) -> Str { if Str::starts_with(src, \"B:\") { src } else { \"B:\" ++ src } }\n\
             pub machine FmtA : IdeFormatProvider { rule fmt = fmt_a; }\n\
             pub machine FmtB : Formatter { rule fmt = fmt_b; }\n",
        )
        .expect("write two formatters");
        let ambig_err = run(
            &FmtArgs {
                paths: vec![target.clone()],
                stdout: true,
                spec: Some(tool_spec.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect_err("ambiguous formatters must error");
        let ambig_msg = ambig_err.to_string();
        assert!(
            ambig_msg.contains("FmtA") && ambig_msg.contains("FmtB"),
            "expected both candidates in ambiguity error: {ambig_msg}"
        );
        let (_, selected_out) = run(
            &FmtArgs {
                paths: vec![target],
                stdout: true,
                spec: Some(tool_spec),
                handler: Some("FmtB".to_owned()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("explicit --handler FmtB");
        assert_eq!(selected_out, "B:FMT:hello\n");

        // 3. Project with `[tools]` containing NO `Formatter`/`IdeFormatProvider` falls back to `[[grammar]]`.
        let fallback_spec = tmp.path().join("grammar_fallback_spec");
        fs::create_dir_all(fallback_spec.join("src")).expect("mkdir src");
        fs::create_dir_all(fallback_spec.join("tools")).expect("mkdir tools");
        fs::write(
            fallback_spec.join("kayo.toml"),
            "[package]\nname = \"gram-fallback\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"Arith\"\nextensions = [\"arith\"]\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\n",
        )
        .expect("write fallback kayo.toml");
        fs::write(
            fallback_spec.join("src/main.kayo"),
            r#"
enum Expr { Lit(Int), Add(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar Arith: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
}
"#,
        )
        .expect("write fallback main.kayo");
        fs::write(
            fallback_spec.join("tools/audit.kayo"),
            "pub effect Audit { fn ping(x: U64) -> U64; }\n\
             fn id_u64(x: U64) -> U64 { x }\n\
             pub machine PingAudit : Audit { rule ping = id_u64; }\n",
        )
        .expect("write fallback audit.kayo");

        let arith_file = tmp.path().join("expr.arith");
        fs::write(&arith_file, "1+2\n").expect("write expr.arith");
        let (ok_fb, out_fb) = run(
            &FmtArgs {
                paths: vec![arith_file],
                stdout: true,
                spec: Some(fallback_spec),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("grammar fallback fmt");
        assert!(ok_fb);
        assert_eq!(out_fb.trim(), "1 + 2");
    }

    #[test]
    fn fmt_spec_directory_walk_filters_by_grammar_extensions_and_refuses_undeclared() {
        let tmp = tempdir().expect("tempdir");

        // 1. Project declaring `extensions = ["toy"]` + tool formatter: directory walk formats ONLY `.toy` files!
        let proj = tmp.path().join("toy_proj");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::create_dir_all(proj.join("samples")).expect("mkdir samples");
        let manifest_content = "[package]\nname = \"toy-proj\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"Toy\"\nextensions = [\"toy\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n";
        let main_content = "pub fn ok() -> U8 { 1 }\n";
        let tool_content = "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_toy(src: Str) -> Str {\n\
                 if Str::starts_with(src, \"TOY:\") { src } else { \"TOY:\" ++ src }\n\
             }\n\
             pub machine ToyFmt : IdeFormatProvider { rule fmt = fmt_toy; }\n";
        let readme_content = "# Toy project README\n";
        fs::write(proj.join("kayo.toml"), manifest_content).expect("write kayo.toml");
        fs::write(proj.join("src/main.kayo"), main_content).expect("write main.kayo");
        fs::write(proj.join("tools/fmt.kayo"), tool_content).expect("write tools/fmt.kayo");
        fs::write(proj.join("README.md"), readme_content).expect("write README.md");
        fs::write(proj.join("samples/hello.toy"), "abc\n").expect("write hello.toy");

        let (clean, out) = run(
            &FmtArgs {
                paths: vec![proj.clone()],
                spec: Some(proj.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("fmt --spec <proj> <proj>");
        assert!(clean, "{out}");
        assert_eq!(
            fs::read_to_string(proj.join("samples/hello.toy")).expect("read toy"),
            "TOY:abc\n"
        );
        assert_eq!(
            fs::read_to_string(proj.join("kayo.toml")).expect("read kayo.toml"),
            manifest_content,
            "kayo.toml must NEVER be modified by fmt --spec <proj> <dir>"
        );
        assert_eq!(
            fs::read_to_string(proj.join("README.md")).expect("read README.md"),
            readme_content,
            "README.md must NEVER be modified by fmt --spec <proj> <dir>"
        );
        assert_eq!(
            fs::read_to_string(proj.join("src/main.kayo")).expect("read main.kayo"),
            main_content,
            ".kayo source must NEVER be modified when extensions = [\"toy\"]"
        );
        assert_eq!(
            fs::read_to_string(proj.join("tools/fmt.kayo")).expect("read tools/fmt.kayo"),
            tool_content,
            "tools/fmt.kayo must NEVER be modified when extensions = [\"toy\"]"
        );

        // 2. Project with NO declared extensions refuses directory walks, while explicit file works!
        let no_ext = tmp.path().join("no_ext_proj");
        fs::create_dir_all(no_ext.join("src")).expect("mkdir src");
        fs::create_dir_all(no_ext.join("tools")).expect("mkdir tools");
        fs::write(
            no_ext.join("kayo.toml"),
            "[package]\nname = \"no-ext\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(no_ext.join("src/main.kayo"), main_content).expect("write main.kayo");
        fs::write(no_ext.join("tools/fmt.kayo"), tool_content).expect("write tools/fmt.kayo");
        let explicit_file = no_ext.join("explicit.txt");
        fs::write(&explicit_file, "raw\n").expect("write explicit.txt");

        let dir_err = run(
            &FmtArgs {
                paths: vec![no_ext.clone()],
                spec: Some(no_ext.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect_err("directory walk without declared extensions must be refused");
        assert!(
            dir_err.to_string().contains("extensions"),
            "expected actionable extensions error: {dir_err}"
        );
        let (clean_explicit, _) = run(
            &FmtArgs {
                paths: vec![explicit_file.clone()],
                spec: Some(no_ext),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("explicit file target still works without manifest extensions");
        assert!(clean_explicit);
        assert_eq!(
            fs::read_to_string(&explicit_file).expect("read explicit"),
            "TOY:raw\n"
        );
    }

    #[test]
    fn tool_formatter_rejects_non_idempotent_and_empty_output_without_writing_or_caching() {
        let tmp = tempdir().expect("tempdir");

        // 1. Non-idempotent formatter (`src ++ "!"`) is refused before write and never cached clean.
        let non_idem = tmp.path().join("non_idem");
        fs::create_dir_all(non_idem.join("src")).expect("mkdir src");
        fs::create_dir_all(non_idem.join("tools")).expect("mkdir tools");
        fs::write(
            non_idem.join("kayo.toml"),
            "[package]\nname = \"non-idem\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(non_idem.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n")
            .expect("write main.kayo");
        fs::write(
            non_idem.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn bad_fmt(src: Str) -> Str { src ++ \"!\" }\n\
             pub machine BadFmt : IdeFormatProvider { rule fmt = bad_fmt; }\n",
        )
        .expect("write tools/fmt.kayo");
        let target = non_idem.join("doc.txt");
        fs::write(&target, "hello\n").expect("write target");

        let (clean_write, out_write) = run(
            &FmtArgs {
                paths: vec![target.clone()],
                spec: Some(non_idem.clone()),
                cleanups: CleanupArgs {
                    no_cache: false,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("run non-idempotent write");
        assert!(!clean_write, "non-idempotent formatter must fail: {out_write}");
        assert!(
            out_write.contains("not idempotent"),
            "expected idempotence error detail: {out_write}"
        );
        assert_eq!(
            fs::read_to_string(&target).expect("read target"),
            "hello\n",
            "non-idempotent output must NOT overwrite the file"
        );
        let (clean_check, _) = run(
            &FmtArgs {
                paths: vec![target.clone()],
                check: true,
                spec: Some(non_idem),
                cleanups: CleanupArgs {
                    no_cache: false,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("run --check after refused non-idempotent write");
        assert!(!clean_check, "refused file must not be cached as clean");

        // 2. Formatter returning "" for non-empty input is refused before wiping the file.
        let empty_proj = tmp.path().join("empty_fmt");
        fs::create_dir_all(empty_proj.join("src")).expect("mkdir src");
        fs::create_dir_all(empty_proj.join("tools")).expect("mkdir tools");
        fs::write(
            empty_proj.join("kayo.toml"),
            "[package]\nname = \"empty-fmt\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(empty_proj.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n")
            .expect("write main.kayo");
        fs::write(
            empty_proj.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn wipe(src: Str) -> Str { \"\" }\n\
             pub machine WipeFmt : IdeFormatProvider { rule fmt = wipe; }\n",
        )
        .expect("write tools/fmt.kayo");
        let keep_file = empty_proj.join("keep.txt");
        fs::write(&keep_file, "important content\n").expect("write keep.txt");

        let (clean_empty, out_empty) = run(
            &FmtArgs {
                paths: vec![keep_file.clone()],
                spec: Some(empty_proj),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("run empty-output formatter");
        assert!(!clean_empty, "empty output for non-empty input must fail: {out_empty}");
        assert!(
            out_empty.contains("empty output"),
            "expected empty output refusal: {out_empty}"
        );
        assert_eq!(
            fs::read_to_string(&keep_file).expect("read keep.txt"),
            "important content\n",
            "empty formatter output must NOT wipe file on disk"
        );
    }

    #[test]
    fn auto_routing_matches_explicit_spec_when_manifest_declares_tool_formatter() {
        let tmp = tempdir().expect("tempdir");
        let proj = tmp.path().join("auto_tool");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"auto-tool\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"Mini\"\nextensions = [\"mini\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            proj.join("src/main.kayo"),
            "enum E { Id(Str) }\n\
             tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Ident: Str = \"[a-z]+\", }\n\
             grammar Mini: L <-> E {\n\
                 Ident(x) \";\" <-> E::Id(x);\n\
             }\n",
        )
        .expect("write main.kayo");
        fs::write(
            proj.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_mini(src: Str) -> Str {\n\
                 if Str::starts_with(src, \"TOOL:\") { src } else { \"TOOL:\" ++ src }\n\
             }\n\
             pub machine MiniFmt : IdeFormatProvider { rule fmt = fmt_mini; }\n",
        )
        .expect("write tools/fmt.kayo");
        let sample = proj.join("a.mini");
        fs::write(&sample, "a;\n").expect("write a.mini");

        let (ok_spec, spec_out) = run(
            &FmtArgs {
                paths: vec![sample.clone()],
                stdout: true,
                spec: Some(proj),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("--spec stdout");
        assert!(ok_spec);

        let (ok_auto, auto_out) = run(
            &FmtArgs {
                paths: vec![sample],
                stdout: true,
                spec: None,
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("auto-routed stdout");
        assert!(ok_auto);
        assert_eq!(auto_out, "TOOL:a;\n");
        assert_eq!(
            auto_out, spec_out,
            "auto-routing and --spec must agree on tool formatter output"
        );
    }

    #[test]
    fn r2b_m1_auto_routing_handles_ide_and_non_formatter_tools_cleanly() {
        let tmp = tempdir().expect("tempdir");
        // Case A: [ide] with extensions + non-formatter [tools] and a single grammar in entry.
        let proj_a = tmp.path().join("ide_one_grammar");
        fs::create_dir_all(proj_a.join("src")).expect("mkdir src");
        fs::create_dir_all(proj_a.join("tools")).expect("mkdir tools");
        fs::write(
            proj_a.join("kayo.toml"),
            "[package]\nname = \"ide-one-grammar\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [ide]\nextensions = [\"mini\"]\n\n\
             [tools]\nhelper = \"tools/helper.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            proj_a.join("src/main.kayo"),
            "enum E { Id(Str) }\n\
             tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Ident: Str = \"[a-z]+\", }\n\
             grammar Mini: L <-> E {\n\
                 Ident(x) \";\" <-> E::Id(x);\n\
             }\n",
        )
        .expect("write main.kayo");
        fs::write(
            proj_a.join("tools/helper.kayo"),
            "pub fn helper(x: U64) -> U64 {\n    x + 1\n}\n",
        )
        .expect("write helper.kayo");
        let sample_a = proj_a.join("x.mini");
        fs::write(&sample_a, "abc;\n").expect("write x.mini");

        let (ok_spec, spec_out) = run(
            &FmtArgs {
                paths: vec![sample_a.clone()],
                stdout: true,
                spec: Some(proj_a.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("--spec stdout");
        assert!(ok_spec);

        let (ok_auto, auto_report) = run(&test_args(proj_a.clone(), false, false), false)
            .expect("auto-routing directory format must succeed on [ide] + non-formatter [tools]");
        assert!(ok_auto, "auto fmt should succeed cleanly:\n{auto_report}");
        assert_eq!(
            fs::read_to_string(&sample_a).expect("read x.mini"),
            spec_out,
            "auto-routed file output must match --spec"
        );

        // Case B: [ide] with extensions + non-formatter [tools] and NO grammar -> unrouted, not errored.
        let proj_b = tmp.path().join("ide_no_grammar");
        fs::create_dir_all(proj_b.join("src")).expect("mkdir src");
        fs::create_dir_all(proj_b.join("tools")).expect("mkdir tools");
        fs::write(
            proj_b.join("kayo.toml"),
            "[package]\nname = \"ide-no-grammar\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [ide]\nextensions = [\"dat\"]\n\n\
             [tools]\nhelper = \"tools/helper.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            proj_b.join("src/main.kayo"),
            "pub fn noop(x: U64) -> U64 {\n    x\n}\n",
        )
        .expect("write main.kayo");
        fs::write(
            proj_b.join("tools/helper.kayo"),
            "pub fn helper(x: U64) -> U64 {\n    x + 1\n}\n",
        )
        .expect("write helper.kayo");
        let sample_b = proj_b.join("raw.dat");
        fs::write(&sample_b, "not valid kayo @@@\n").expect("write raw.dat");

        let (ok_b, out_b) = run(&test_args(proj_b, false, false), false)
            .expect("unrouted [ide] extension must not fail or parse as .kayo");
        assert!(ok_b, "unexpected error:\n{out_b}");
        assert_eq!(
            fs::read_to_string(&sample_b).expect("read raw.dat"),
            "not valid kayo @@@\n"
        );
    }

    #[test]
    fn r2b_m2_and_m2_minor_multi_grammar_tool_and_undeclared_grammar_refused() {
        let tmp = tempdir().expect("tempdir");
        let proj = tmp.path().join("multi_grammar");
        fs::create_dir_all(proj.join("src")).expect("mkdir src");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"multi-grammar\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"Arith\"\nextensions = [\"arith\"]\n\n\
             [[grammar]]\nname = \"Other\"\nextensions = [\"oth\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            proj.join("src/main.kayo"),
            "enum A { Id(Str) }\n\
             enum O { Id(Str) }\n\
             tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Ident: Str = \"[a-z]+\", }\n\
             grammar Arith: L <-> A { Ident(x) \";\" <-> A::Id(x); }\n\
             grammar Other: L <-> O { Ident(x) \".\" <-> O::Id(x); }\n",
        )
        .expect("write main.kayo");
        fs::write(
            proj.join("tools/fmt.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_arith(src: Str) -> Str {\n\
                 if Str::starts_with(src, \"ARITH:\") { src } else { \"ARITH:\" ++ src }\n\
             }\n\
             pub machine ArithFmt : IdeFormatProvider { rule fmt = fmt_arith; }\n",
        )
        .expect("write tools/fmt.kayo");
        let oth_file = proj.join("y.oth");
        fs::write(&oth_file, "abc.\n").expect("write y.oth");

        // Auto-routing must refuse applying one unbound tool formatter across multiple grammars.
        let (ok_auto, auto_out) = run(&test_args(proj.clone(), false, false), false)
            .expect("auto run returns report");
        assert!(!ok_auto, "expected refusal on multi-grammar tool formatter:\n{auto_out}");
        assert!(
            auto_out.contains("multiple `[[grammar]]`"),
            "expected multi-grammar refusal message:\n{auto_out}"
        );
        assert_eq!(
            fs::read_to_string(&oth_file).expect("read y.oth"),
            "abc.\n",
            "y.oth must not be rewritten"
        );

        // Explicit --spec without --grammar or --handler must also refuse.
        let err = run(
            &FmtArgs {
                paths: vec![proj.clone()],
                spec: Some(proj.clone()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect_err("explicit --spec on multi-grammar tool formatter without binding must fail");
        assert!(
            err.to_string().contains("multiple `[[grammar]]`"),
            "unexpected err: {err}"
        );

        // R2B-m2: undeclared --grammar must NOT widen directory walk to another grammar's extensions.
        let proj_u = tmp.path().join("undeclared_grammar");
        fs::create_dir_all(proj_u.join("src")).expect("mkdir src");
        fs::write(
            proj_u.join("kayo.toml"),
            "[package]\nname = \"undeclared-grammar\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"Arith\"\nextensions = [\"arith\"]\n",
        )
        .expect("write kayo.toml");
        fs::write(
            proj_u.join("src/main.kayo"),
            "enum A { Id(Str) }\n\
             enum O { Id(Str) }\n\
             tokens L { #[skip] Ws = \"[ \\t\\r\\n]+\", Ident: Str = \"[a-z]+\", }\n\
             grammar Arith: L <-> A { Ident(x) \";\" <-> A::Id(x); }\n\
             grammar Other: L <-> O { Ident(x) \".\" <-> O::Id(x); }\n",
        )
        .expect("write main.kayo");
        let arith_file = proj_u.join("a.arith");
        fs::write(&arith_file, "x;\n").expect("write a.arith");

        let err_u = run(
            &FmtArgs {
                paths: vec![proj_u.clone()],
                spec: Some(proj_u),
                grammar: Some("Other".to_owned()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect_err("undeclared --grammar Other on directory walk must refuse instead of widening to .arith");
        assert!(
            err_u.to_string().contains("cannot format directory"),
            "unexpected err: {err_u}"
        );
        assert_eq!(fs::read_to_string(&arith_file).expect("read a.arith"), "x;\n");
    }

    #[test]
    fn r2b_m1_minor_whitespace_only_tool_output_rejected_and_blank_input_allowed() {
        let tmp = tempdir().expect("tempdir");
        let proj = tmp.path().join("ws_guard");
        fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"ws-guard\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [ide]\nextensions = [\"txt\"]\n\n\
             [tools]\nws_erase = \"tools/ws_erase.kayo\"\nblank_trim = \"tools/blank_trim.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(proj.join("main.kayo"), "pub fn noop() -> U64 { 0 }\n").expect("write main");
        fs::write(
            proj.join("tools/ws_erase.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn erase(_src: Str) -> Str { \"\\n\" }\n\
             pub machine EraseFmt : IdeFormatProvider { rule fmt = erase; }\n",
        )
        .expect("write ws_erase");
        fs::write(
            proj.join("tools/blank_trim.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn trim_blank(_src: Str) -> Str { \"\" }\n\
             pub machine BlankFmt : IdeFormatProvider { rule fmt = trim_blank; }\n",
        )
        .expect("write blank_trim");

        let nonempty = proj.join("nonempty.txt");
        fs::write(&nonempty, "1+2\n").expect("write nonempty.txt");
        let (ok_erase, out_erase) = run(
            &FmtArgs {
                paths: vec![nonempty.clone()],
                spec: Some(proj.clone()),
                handler: Some("EraseFmt".to_owned()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("run erase");
        assert!(!ok_erase, "whitespace-only erasure must be rejected:\n{out_erase}");
        assert!(
            out_erase.contains("whitespace-only"),
            "expected whitespace-only error:\n{out_erase}"
        );
        assert_eq!(fs::read_to_string(&nonempty).expect("read"), "1+2\n");

        // Whitespace-only input formatted to "" is valid and allowed.
        let blank = proj.join("blank.txt");
        fs::write(&blank, "   \n").expect("write blank.txt");
        let (ok_blank, out_blank) = run(
            &FmtArgs {
                paths: vec![blank.clone()],
                spec: Some(proj),
                handler: Some("BlankFmt".to_owned()),
                cleanups: CleanupArgs {
                    no_cache: true,
                    ..CleanupArgs::default()
                },
                ..FmtArgs::default()
            },
            false,
        )
        .expect("run blank");
        assert!(ok_blank, "whitespace-only -> empty must be allowed:\n{out_blank}");
        assert_eq!(fs::read_to_string(&blank).expect("read"), "");
    }
}
