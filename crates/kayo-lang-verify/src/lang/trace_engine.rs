#![forbid(unsafe_code)]
//! Unified time-travel trace inspection, predicate evaluation, bisection, watchpoint, and
//! counterfactual replay-probe engine across ADR-015 `.itf.json` and Tier-2 `.ktrc` traces.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufRead as _, BufReader, Read as _, Seek as _, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use kayo_budget::{Budget, HostBudgetLimits, NormativeLimits};
#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::store::{CasStore, parse_digest_hex};
use kayo_hooks::tape::HookCassette;
use kayo_native_rt::KayoInt;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use thiserror::Error;

use super::core_eval::{EvalOutcome, MachineSession, PreparedProgram, SessionStep};
use super::core_ir::{CoreMachine, CoreProgram, RuleDecl, TypeExpr};
use super::itf_export::itf_value;
#[cfg(not(target_arch = "wasm32"))]
use super::itf_replay::{ReplaySpecSnapshot, elaborate_from_snapshot};
use super::itf_replay::{
    DeclDigestDiff, ReplayAction, decode_itf_value, decode_itf_variant, prepare_core_for_init_state,
};
use super::kayotrc::{
    CheckpointCache, KayotrcError, KayotrcReader, MAX_ACTIONS, MAX_FILE_BYTES, WireRefinementMeta,
    WireStepEntry, WireVal, build_replaying_hooks_at, capture_hook_cursors, is_ktrc_file,
    load_header_hook_cassettes, seek_session_with_hooks_at, wire_end_to_json,
};
use super::project::WasmHooks;
use super::slicing::{LockstepEntry, SpecStateSnapshot};
use super::val::Val;

/// File size threshold above which `.itf.json` files use streaming byte-offset indexing
/// instead of loading the entire JSON DOM into RAM (32 MiB).
pub const LARGE_ITF_THRESHOLD_BYTES: u64 = 32 * 1024 * 1024;

/// Maximum byte size of a single JSON state object accepted by the streaming ITF indexer.
pub const MAX_SINGLE_ITF_STATE_BYTES: usize = 16 * 1024 * 1024;

/// Maximum total AST nodes permitted in a [`TracePredicate`].
pub const MAX_PREDICATE_NODES: usize = 64;

/// Maximum nesting depth permitted in a [`TracePredicate`].
pub const MAX_PREDICATE_DEPTH: usize = 8;

/// Default call-fuel cap applied to [`TracePredicate::KayoQuery`].
pub const DEFAULT_QUERY_FUEL: u64 = 10_000;

/// Hard upper bound on call fuel permitted for [`TracePredicate::KayoQuery`].
pub const MAX_QUERY_FUEL: u64 = 100_000;

/// Maximum byte length of an inline [`TracePredicate::KayoQuery`] expression.
pub const MAX_INLINE_QUERY_EXPR_BYTES: usize = 4_096;

/// Default maximum counterfactual steps produced by [`TraceEngine::replay_probe`].
pub const DEFAULT_PROBE_MAX_STEPS: u64 = 1_024;

const STATE_VAR: &str = "kayo::state";
const RULE_VAR: &str = "kayo::rule";
const INPUTS_VAR: &str = "kayo::inputs";
const EVENTS_VAR: &str = "kayo::events";
const INCARNATION_VAR: &str = "kayo::incarnation";
const ABSENT_MARKER: &str = "kayo::absent";

/// Errors returned by [`TraceEngine`] operations.
#[derive(Debug, Error)]
pub enum TraceEngineError {
    /// I/O error reading a trace file.
    #[error("trace engine I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// JSON parsing or serialization error.
    #[error("trace engine JSON error: {0}")]
    Json(#[from] serde_json::Error),
    /// Underlying `KAYOTRC` format or integrity error.
    #[error("kayotrc error: {0}")]
    Kayotrc(#[from] KayotrcError),
    /// The trace file is malformed or missing required fields.
    #[error("malformed trace: {0}")]
    Malformed(String),
    /// Requested step index is out of range.
    #[error("step {step} out of range (total_steps={total_steps})")]
    StepOutOfRange {
        /// Requested step index.
        step: u64,
        /// Total steps in the trace.
        total_steps: u64,
    },
    /// Invalid or oversized [`TracePredicate`] AST.
    #[error("invalid trace predicate: {0}")]
    InvalidPredicate(String),
    /// [`TracePredicate::KayoQuery`] evaluated without a [`CoreProgram`] or failed execution.
    #[error("kayo query evaluation error: {0}")]
    QueryError(String),
    /// Target machine could not be resolved from trace metadata, refinement, or override.
    #[error("cannot resolve target machine: {0}")]
    UnknownMachine(String),
    /// Target specification's tape/typestate schema is incompatible with the trace state.
    #[error("schema incompatible for counterfactual replay: {0}")]
    SchemaIncompatible(String),
    /// Counterfactual replay probe failed during session initialization or execution.
    #[error("replay probe error: {0}")]
    ReplayProbe(String),
    /// CAS snapshot loading or re-elaboration failed.
    #[error("CAS snapshot error: {0}")]
    CasSnapshot(String),
}

// ============================================================================
// UTF-8-safe bounded truncation envelope
// ============================================================================

/// Truncates `s` to at most `max_bytes` bytes without splitting any multi-byte UTF-8 codepoint.
///
/// Returns `(prefix, was_truncated)`.
#[must_use]
pub fn truncate_utf8_bytes(s: &str, max_bytes: usize) -> (&str, bool) {
    if s.len() <= max_bytes {
        return (s, false);
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    (&s[..end], true)
}

/// Bounded response envelope ensuring agent/MCP outputs respect byte caps without corrupting UTF-8.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TruncatedOutput<T> {
    /// Payload (possibly truncated).
    pub data: T,
    /// Whether truncation occurred.
    pub truncated: bool,
    /// Original un-truncated byte size of the rendered output.
    pub total_bytes: usize,
    /// Configured byte budget.
    pub max_bytes: usize,
    /// Optional count of omitted trailing items when truncating a collection.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub omitted_items: Option<usize>,
}

/// Serializes `value` to compact JSON and applies UTF-8-safe byte truncation if it exceeds
/// `max_bytes`.
///
/// # Errors
///
/// Returns [`TraceEngineError::Json`] if serialization fails.
pub fn render_bounded_json<T: Serialize>(
    value: &T,
    max_bytes: usize,
) -> Result<TruncatedOutput<String>, TraceEngineError> {
    let full = serde_json::to_string(value)?;
    let total_bytes = full.len();
    let (prefix, truncated) = truncate_utf8_bytes(&full, max_bytes);
    Ok(TruncatedOutput {
        data: prefix.to_owned(),
        truncated,
        total_bytes,
        max_bytes,
        omitted_items: None,
    })
}

/// Recursively truncates all JSON strings within `value` to at most `max_str_bytes` bytes on a
/// valid UTF-8 character boundary.
#[must_use]
pub fn truncate_json_strings(value: &Value, max_str_bytes: usize) -> (Value, bool) {
    match value {
        Value::String(s) => {
            let (prefix, truncated) = truncate_utf8_bytes(s, max_str_bytes);
            if truncated {
                (Value::String(format!("{prefix}...")), true)
            } else {
                (Value::String(s.clone()), false)
            }
        }
        Value::Array(items) => {
            let mut any = false;
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                let (v, t) = truncate_json_strings(item, max_str_bytes);
                any |= t;
                out.push(v);
            }
            (Value::Array(out), any)
        }
        Value::Object(map) => {
            let mut any = false;
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                let (tv, t) = truncate_json_strings(v, max_str_bytes);
                any |= t;
                out.insert(k.clone(), tv);
            }
            (Value::Object(out), any)
        }
        other => (other.clone(), false),
    }
}

// ============================================================================
// Streaming byte-offset indexer for large .itf.json files (> 32 MiB)
// ============================================================================

/// Streaming byte-offset indexed `.itf.json` reader that keeps only `(offset, len)` per state
/// in memory instead of loading the entire JSON DOM.
#[derive(Debug)]
struct IndexedItfFile {
    file: File,
    meta: Value,
    vars: Vec<String>,
    state_spans: Vec<(u64, u32)>,
}

impl IndexedItfFile {
    fn open(path: &Path) -> Result<Self, TraceEngineError> {
        let file = File::open(path)?;
        let file_len = file.metadata()?.len();
        if file_len > MAX_FILE_BYTES as u64 {
            return Err(TraceEngineError::Malformed(format!(
                "ITF file size {file_len} exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})"
            )));
        }

        let mut scanner = JsonStreamScanner::new(BufReader::with_capacity(64 * 1024, file));
        scanner.skip_ws()?;
        if scanner.read_byte()? != Some(b'{') {
            return Err(TraceEngineError::Malformed(
                "ITF JSON must start with `{`".to_owned(),
            ));
        }

        let mut meta = Value::Null;
        let mut vars: Vec<String> = Vec::new();
        let mut state_spans: Vec<(u64, u32)> = Vec::new();
        let mut saw_states = false;

        loop {
            scanner.skip_ws()?;
            match scanner.peek_byte()? {
                Some(b'}') => {
                    let _ = scanner.read_byte()?;
                    break;
                }
                Some(b',') => {
                    let _ = scanner.read_byte()?;
                    continue;
                }
                Some(b'"') => {}
                other => {
                    return Err(TraceEngineError::Malformed(format!(
                        "unexpected byte {other:?} at top-level ITF object"
                    )));
                }
            }

            let key_bytes = scanner.read_string_raw()?;
            let key: String = serde_json::from_slice(&key_bytes)?;
            scanner.skip_ws()?;
            if scanner.read_byte()? != Some(b':') {
                return Err(TraceEngineError::Malformed(format!(
                    "expected `:` after top-level key `{key}`"
                )));
            }
            scanner.skip_ws()?;

            match key.as_str() {
                "#meta" => {
                    let raw = scanner.read_value_raw(MAX_SINGLE_ITF_STATE_BYTES)?;
                    meta = serde_json::from_slice(&raw)?;
                }
                "vars" => {
                    let raw = scanner.read_value_raw(MAX_SINGLE_ITF_STATE_BYTES)?;
                    vars = serde_json::from_slice(&raw)?;
                }
                "states" => {
                    saw_states = true;
                    state_spans = scanner.index_states_array()?;
                }
                _ => {
                    scanner.skip_value()?;
                }
            }
        }

        if meta["format"].as_str() != Some("ITF") {
            return Err(TraceEngineError::Malformed(
                "expected `#meta.format == \"ITF\"`".to_owned(),
            ));
        }
        if !saw_states {
            return Err(TraceEngineError::Malformed(
                "missing top-level `states` array".to_owned(),
            ));
        }

        let file = scanner.into_inner();
        Ok(Self {
            file,
            meta,
            vars,
            state_spans,
        })
    }

    fn read_state(&mut self, idx: usize) -> Result<Value, TraceEngineError> {
        let &(offset, len) = self.state_spans.get(idx).ok_or(TraceEngineError::StepOutOfRange {
            step: idx as u64,
            total_steps: self.state_spans.len() as u64,
        })?;
        let len_usize = len as usize;
        if len_usize > MAX_SINGLE_ITF_STATE_BYTES {
            return Err(TraceEngineError::Malformed(format!(
                "state {idx} size {len_usize} exceeds cap {MAX_SINGLE_ITF_STATE_BYTES}"
            )));
        }
        self.file.seek(SeekFrom::Start(offset))?;
        let mut buf = vec![0_u8; len_usize];
        self.file.read_exact(&mut buf)?;
        Ok(serde_json::from_slice(&buf)?)
    }
}

struct JsonStreamScanner {
    reader: BufReader<File>,
    pos: u64,
}

impl JsonStreamScanner {
    const fn new(reader: BufReader<File>) -> Self {
        Self { reader, pos: 0 }
    }

    fn into_inner(self) -> File {
        self.reader.into_inner()
    }

    fn peek_byte(&mut self) -> Result<Option<u8>, TraceEngineError> {
        let buf = self.reader.fill_buf()?;
        Ok(buf.first().copied())
    }

    fn read_byte(&mut self) -> Result<Option<u8>, TraceEngineError> {
        let buf = self.reader.fill_buf()?;
        let Some(&b) = buf.first() else {
            return Ok(None);
        };
        self.reader.consume(1);
        self.pos += 1;
        Ok(Some(b))
    }

    fn skip_ws(&mut self) -> Result<(), TraceEngineError> {
        loop {
            let buf = self.reader.fill_buf()?;
            let buf_len = buf.len();
            if buf_len == 0 {
                return Ok(());
            }
            let non_ws = buf
                .iter()
                .position(|b| !b.is_ascii_whitespace())
                .unwrap_or(buf_len);
            self.reader.consume(non_ws);
            self.pos += non_ws as u64;
            if non_ws < buf_len {
                return Ok(());
            }
        }
    }

    fn read_string_raw(&mut self) -> Result<Vec<u8>, TraceEngineError> {
        let mut out = Vec::new();
        let Some(first) = self.read_byte()? else {
            return Err(TraceEngineError::Malformed(
                "unexpected EOF in string".to_owned(),
            ));
        };
        if first != b'"' {
            return Err(TraceEngineError::Malformed("expected `\"`".to_owned()));
        }
        out.push(first);
        let mut escaped = false;
        loop {
            let buf = self.reader.fill_buf()?;
            if buf.is_empty() {
                return Err(TraceEngineError::Malformed(
                    "unterminated JSON string".to_owned(),
                ));
            }
            let mut end_idx = None;
            for (i, &b) in buf.iter().enumerate() {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    end_idx = Some(i + 1);
                    break;
                }
            }
            let take = end_idx.unwrap_or(buf.len());
            if out.len().saturating_add(take) > MAX_SINGLE_ITF_STATE_BYTES {
                return Err(TraceEngineError::Malformed("string exceeds cap".to_owned()));
            }
            out.extend_from_slice(&buf[..take]);
            self.reader.consume(take);
            self.pos += take as u64;
            if end_idx.is_some() {
                return Ok(out);
            }
        }
    }

    fn skip_string(&mut self) -> Result<(), TraceEngineError> {
        if self.read_byte()? != Some(b'"') {
            return Err(TraceEngineError::Malformed("expected `\"`".to_owned()));
        }
        let mut escaped = false;
        loop {
            let buf = self.reader.fill_buf()?;
            if buf.is_empty() {
                return Err(TraceEngineError::Malformed(
                    "unterminated JSON string".to_owned(),
                ));
            }
            let mut end_idx = None;
            for (i, &b) in buf.iter().enumerate() {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    end_idx = Some(i + 1);
                    break;
                }
            }
            let take = end_idx.unwrap_or(buf.len());
            self.reader.consume(take);
            self.pos += take as u64;
            if end_idx.is_some() {
                return Ok(());
            }
        }
    }

    fn read_value_raw(&mut self, max_bytes: usize) -> Result<Vec<u8>, TraceEngineError> {
        self.skip_ws()?;
        let Some(first) = self.peek_byte()? else {
            return Err(TraceEngineError::Malformed(
                "unexpected EOF in value".to_owned(),
            ));
        };
        match first {
            b'"' => {
                let s = self.read_string_raw()?;
                if s.len() > max_bytes {
                    return Err(TraceEngineError::Malformed(
                        "JSON string exceeds cap".to_owned(),
                    ));
                }
                Ok(s)
            }
            b'{' | b'[' => {
                let mut out = Vec::new();
                let mut depth = 0_usize;
                let mut in_string = false;
                let mut escaped = false;
                loop {
                    let buf = self.reader.fill_buf()?;
                    if buf.is_empty() {
                        return Err(TraceEngineError::Malformed(
                            "unterminated JSON container".to_owned(),
                        ));
                    }
                    let mut end_idx = None;
                    for (i, &b) in buf.iter().enumerate() {
                        if in_string {
                            if escaped {
                                escaped = false;
                            } else if b == b'\\' {
                                escaped = true;
                            } else if b == b'"' {
                                in_string = false;
                            }
                        } else {
                            match b {
                                b'"' => in_string = true,
                                b'{' | b'[' => depth += 1,
                                b'}' | b']' => {
                                    depth = depth.saturating_sub(1);
                                    if depth == 0 {
                                        end_idx = Some(i + 1);
                                        break;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    let take = end_idx.unwrap_or(buf.len());
                    if out.len().saturating_add(take) > max_bytes {
                        return Err(TraceEngineError::Malformed(
                            "JSON value exceeds cap".to_owned(),
                        ));
                    }
                    out.extend_from_slice(&buf[..take]);
                    self.reader.consume(take);
                    self.pos += take as u64;
                    if end_idx.is_some() {
                        return Ok(out);
                    }
                }
            }
            _ => {
                let mut out = Vec::new();
                loop {
                    let buf = self.reader.fill_buf()?;
                    if buf.is_empty() {
                        return Ok(out);
                    }
                    let stop = buf
                        .iter()
                        .position(|&b| matches!(b, b',' | b'}' | b']') || b.is_ascii_whitespace());
                    let take = stop.unwrap_or(buf.len());
                    if out.len().saturating_add(take) > max_bytes {
                        return Err(TraceEngineError::Malformed(
                            "JSON primitive exceeds cap".to_owned(),
                        ));
                    }
                    out.extend_from_slice(&buf[..take]);
                    self.reader.consume(take);
                    self.pos += take as u64;
                    if stop.is_some() {
                        return Ok(out);
                    }
                }
            }
        }
    }

    fn skip_value(&mut self) -> Result<(), TraceEngineError> {
        self.skip_ws()?;
        let Some(first) = self.peek_byte()? else {
            return Err(TraceEngineError::Malformed(
                "unexpected EOF skipping value".to_owned(),
            ));
        };
        match first {
            b'"' => self.skip_string(),
            b'{' | b'[' => {
                let mut depth = 0_usize;
                let mut in_string = false;
                let mut escaped = false;
                loop {
                    let buf = self.reader.fill_buf()?;
                    if buf.is_empty() {
                        return Err(TraceEngineError::Malformed(
                            "unterminated JSON container".to_owned(),
                        ));
                    }
                    let mut end_idx = None;
                    for (i, &b) in buf.iter().enumerate() {
                        if in_string {
                            if escaped {
                                escaped = false;
                            } else if b == b'\\' {
                                escaped = true;
                            } else if b == b'"' {
                                in_string = false;
                            }
                        } else {
                            match b {
                                b'"' => in_string = true,
                                b'{' | b'[' => depth += 1,
                                b'}' | b']' => {
                                    depth = depth.saturating_sub(1);
                                    if depth == 0 {
                                        end_idx = Some(i + 1);
                                        break;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    let take = end_idx.unwrap_or(buf.len());
                    self.reader.consume(take);
                    self.pos += take as u64;
                    if end_idx.is_some() {
                        return Ok(());
                    }
                }
            }
            _ => loop {
                let buf = self.reader.fill_buf()?;
                if buf.is_empty() {
                    return Ok(());
                }
                let stop = buf
                    .iter()
                    .position(|&b| matches!(b, b',' | b'}' | b']') || b.is_ascii_whitespace());
                let take = stop.unwrap_or(buf.len());
                self.reader.consume(take);
                self.pos += take as u64;
                if stop.is_some() {
                    return Ok(());
                }
            },
        }
    }

    fn index_states_array(&mut self) -> Result<Vec<(u64, u32)>, TraceEngineError> {
        self.skip_ws()?;
        if self.read_byte()? != Some(b'[') {
            return Err(TraceEngineError::Malformed(
                "`states` must be a JSON array".to_owned(),
            ));
        }
        let mut spans = Vec::new();
        loop {
            self.skip_ws()?;
            match self.peek_byte()? {
                Some(b']') => {
                    let _ = self.read_byte()?;
                    break;
                }
                Some(b',') => {
                    let _ = self.read_byte()?;
                }
                Some(b'{') => {
                    if spans.len() >= MAX_ACTIONS {
                        return Err(TraceEngineError::Malformed(format!(
                            "ITF `states` array exceeds MAX_ACTIONS ({MAX_ACTIONS})"
                        )));
                    }
                    let start = self.pos;
                    self.skip_value()?;
                    let len = self.pos.saturating_sub(start);
                    let len_u32 = u32::try_from(len).map_err(|_| {
                        TraceEngineError::Malformed("single state exceeds u32 length".to_owned())
                    })?;
                    if len_u32 as usize > MAX_SINGLE_ITF_STATE_BYTES {
                        return Err(TraceEngineError::Malformed(
                            "single state exceeds MAX_SINGLE_ITF_STATE_BYTES".to_owned(),
                        ));
                    }
                    spans.push((start, len_u32));
                }
                other => {
                    return Err(TraceEngineError::Malformed(format!(
                        "expected state object in `states` array, got {other:?}"
                    )));
                }
            }
        }
        Ok(spans)
    }
}

// ============================================================================
// Unified TraceSource & TraceEngine
// ============================================================================

/// Backing trace container behind [`TraceEngine`].
#[derive(Debug)]
enum TraceSource {
    ItfMemory {
        meta: Value,
        vars: Vec<String>,
        states: Vec<Value>,
    },
    ItfIndexed(Box<IndexedItfFile>),
    Kayotrc(Box<KayotrcReader>),
}

/// Informational metadata extracted from `#meta.kayo.crash` when present.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrashMetaInfo {
    /// Entry specification path recorded in the crash trace.
    pub entry: Option<String>,
    /// World-1 semantic digest recorded in the crash trace.
    pub spec_world1_digest: Option<String>,
    /// Refinement name recorded in `#meta.kayo.crash.refinement`.
    pub refinement: Option<String>,
    /// Crash depth.
    pub depth: Option<u64>,
    /// Failure diagnosis classification.
    pub diagnosis: Option<String>,
    /// Observed mismatch description.
    pub mismatch: Option<String>,
}

/// Summary of one incarnation (boot epoch) in a trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncarnationEpoch {
    /// Zero-based incarnation identifier.
    pub incarnation: u64,
    /// First global step index in this incarnation (inclusive).
    pub start_step: u64,
    /// Last global step index in this incarnation (inclusive).
    pub end_step: u64,
    /// Total steps in this incarnation.
    pub step_count: u64,
    /// Hardware faults applied at the start of this incarnation (empty for incarnation 0).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub crash_faults: Vec<Value>,
}

/// Normalized step representation shared across `.itf.json` and `.ktrc` sources.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NormalizedStep {
    /// Zero-based global step index.
    pub step: u64,
    /// Incarnation epoch (`0` for non-crash traces).
    pub incarnation: u64,
    /// Fired rule name (e.g. `"kayo::init"`, `"kayo::crash"`, or rule name).
    pub rule: String,
    /// Rule input arguments (or crash faults at `kayo::crash`).
    pub inputs: Vec<Value>,
    /// Emitted events during this step.
    pub events: Vec<Value>,
    /// State variables (tapes + optional `kayo::state`) in canonical ADR-015 JSON form.
    pub state_vars: BTreeMap<String, Value>,
}

/// Unified trace engine over `.itf.json` (in-memory or byte-offset indexed) and `.ktrc` archives.
#[derive(Debug)]
pub struct TraceEngine {
    source: TraceSource,
    total_steps: u64,
    incarnations: Vec<IncarnationEpoch>,
    crash_meta: Option<CrashMetaInfo>,
    refinement_meta: Option<WireRefinementMeta>,
    checkpoint_cache: CheckpointCache,
    checkpoint_cache_key: Option<(String, String, NormativeLimits)>,
}

impl TraceEngine {
    /// Opens a `.ktrc` or `.itf.json` trace from `path`.
    ///
    /// Automatically detects `KAYOTRC` magic bytes (`b"KAYOTRC\0"`) or `.ktrc` extension; for
    /// `.itf.json` files larger than [`LARGE_ITF_THRESHOLD_BYTES`] (32 MiB), switches
    /// automatically to streaming byte-offset indexing.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] on I/O, format, or integrity failure.
    pub fn open(path: &Path) -> Result<Self, TraceEngineError> {
        Self::open_with_itf_threshold(path, LARGE_ITF_THRESHOLD_BYTES)
    }

    /// Same as [`Self::open`], allowing an explicit byte threshold for streaming `.itf.json`
    /// byte-offset indexing.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] on I/O, format, or integrity failure.
    pub fn open_with_itf_threshold(
        path: &Path,
        itf_stream_threshold: u64,
    ) -> Result<Self, TraceEngineError> {
        if is_ktrc_file(path)? {
            let reader = KayotrcReader::open(path)?;
            return Self::from_ktrc_reader(reader);
        }

        let file_len = std::fs::metadata(path)?.len();
        if file_len >= itf_stream_threshold {
            let indexed = IndexedItfFile::open(path)?;
            return Self::from_indexed_itf(indexed);
        }

        if file_len > MAX_FILE_BYTES as u64 {
            return Err(TraceEngineError::Malformed(format!(
                "ITF file size {file_len} exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})"
            )));
        }
        let text = std::fs::read_to_string(path)?;
        let itf: Value = serde_json::from_str(&text)?;
        Self::from_itf_json(itf)
    }

    /// Constructs a [`TraceEngine`] from an in-memory ADR-015 ITF JSON document.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError::Malformed`] if `#meta.format != "ITF"` or `states` is not an
    /// array.
    pub fn from_itf_json(itf: Value) -> Result<Self, TraceEngineError> {
        let Value::Object(mut root) = itf else {
            return Err(TraceEngineError::Malformed(
                "ITF trace root must be a JSON object".to_owned(),
            ));
        };
        let meta = root.remove("#meta").unwrap_or(Value::Null);
        if meta["format"].as_str() != Some("ITF") {
            return Err(TraceEngineError::Malformed(
                "expected `#meta.format == \"ITF\"`".to_owned(),
            ));
        }
        let vars: Vec<String> = root
            .remove("vars")
            .and_then(|v| match v {
                Value::Array(arr) => Some(
                    arr.into_iter()
                        .filter_map(|x| match x {
                            Value::String(s) => Some(s),
                            _ => None,
                        })
                        .collect(),
                ),
                _ => None,
            })
            .unwrap_or_default();
        let Some(Value::Array(states)) = root.remove("states") else {
            return Err(TraceEngineError::Malformed(
                "missing top-level `states` array".to_owned(),
            ));
        };
        let total_steps = states.len() as u64;
        let crash_meta = extract_crash_meta(&meta);
        let refinement_meta = extract_refinement_meta(&meta);
        let mut engine = Self {
            source: TraceSource::ItfMemory { meta, vars, states },
            total_steps,
            incarnations: Vec::new(),
            crash_meta,
            refinement_meta,
            checkpoint_cache: CheckpointCache::default(),
            checkpoint_cache_key: None,
        };
        engine.incarnations = engine.compute_incarnations()?;
        Ok(engine)
    }

    /// Constructs a [`TraceEngine`] from an in-memory `KAYOTRC` v2 byte buffer.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] if archive verification fails.
    pub fn from_ktrc_bytes(bytes: Vec<u8>) -> Result<Self, TraceEngineError> {
        let reader = KayotrcReader::from_bytes(bytes)?;
        Self::from_ktrc_reader(reader)
    }

    /// Constructs a [`TraceEngine`] from an already-opened and verified [`KayotrcReader`].
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] if incarnation metadata decoding fails.
    pub fn from_ktrc_reader(reader: KayotrcReader) -> Result<Self, TraceEngineError> {
        let total_steps = reader.header().total_steps;
        let header_incarnations = reader.header().incarnations.clone();
        let crash_meta = reader
            .header()
            .extensions
            .as_ref()
            .and_then(|ext| ext.crash.as_ref())
            .map(|c| CrashMetaInfo {
                entry: Some(c.entry.clone()),
                spec_world1_digest: Some(c.spec_world1_digest.clone()),
                refinement: Some(c.refinement.clone()),
                depth: Some(c.depth),
                diagnosis: Some(c.diagnosis.clone()),
                mismatch: Some(c.observed_mismatch.clone()),
            });
        let refinement_meta = reader
            .header()
            .extensions
            .as_ref()
            .and_then(|ext| ext.refinement.clone());
        let mut engine = Self {
            source: TraceSource::Kayotrc(Box::new(reader)),
            total_steps,
            incarnations: Vec::new(),
            crash_meta,
            refinement_meta,
            checkpoint_cache: CheckpointCache::default(),
            checkpoint_cache_key: None,
        };
        if header_incarnations.is_empty() {
            engine.incarnations = if total_steps == 0 {
                Vec::new()
            } else {
                vec![IncarnationEpoch {
                    incarnation: 0,
                    start_step: 0,
                    end_step: total_steps - 1,
                    step_count: total_steps,
                    crash_faults: Vec::new(),
                }]
            };
        } else {
            let mut epochs = Vec::with_capacity(header_incarnations.len());
            for inc in header_incarnations {
                let mut faults = Vec::with_capacity(inc.crash_faults.len());
                for (tape, wv) in inc.crash_faults {
                    let val = wv.into_val()?;
                    faults.push(json!({ "tape": tape, "fault": itf_value(&val) }));
                }
                let step_count = inc.end_step.saturating_sub(inc.start_step) + 1;
                epochs.push(IncarnationEpoch {
                    incarnation: inc.incarnation,
                    start_step: inc.start_step,
                    end_step: inc.end_step,
                    step_count,
                    crash_faults: faults,
                });
            }
            engine.incarnations = epochs;
        }
        Ok(engine)
    }

    fn from_indexed_itf(indexed: IndexedItfFile) -> Result<Self, TraceEngineError> {
        let total_steps = indexed.state_spans.len() as u64;
        let crash_meta = extract_crash_meta(&indexed.meta);
        let refinement_meta = extract_refinement_meta(&indexed.meta);
        let mut engine = Self {
            source: TraceSource::ItfIndexed(Box::new(indexed)),
            total_steps,
            incarnations: Vec::new(),
            crash_meta,
            refinement_meta,
            checkpoint_cache: CheckpointCache::default(),
            checkpoint_cache_key: None,
        };
        // Only scan incarnations eagerly if `#meta.kayo.crash` or `kayo::incarnation` var exists.
        let has_incarnations = engine.crash_meta.is_some()
            || engine.vars().iter().any(|v| v == INCARNATION_VAR);
        if has_incarnations {
            engine.incarnations = engine.compute_incarnations()?;
        } else if total_steps > 0 {
            engine.incarnations = vec![IncarnationEpoch {
                incarnation: 0,
                start_step: 0,
                end_step: total_steps - 1,
                step_count: total_steps,
                crash_faults: Vec::new(),
            }];
        }
        Ok(engine)
    }

    fn compute_incarnations(&mut self) -> Result<Vec<IncarnationEpoch>, TraceEngineError> {
        if self.total_steps == 0 {
            return Ok(Vec::new());
        }
        let mut epochs: Vec<IncarnationEpoch> = Vec::new();
        match &mut self.source {
            TraceSource::ItfMemory { states, .. } => {
                for (idx, raw) in states.iter().enumerate() {
                    let (incarnation, crash_faults) = extract_itf_incarnation_step(raw);
                    push_incarnation_step(&mut epochs, idx as u64, incarnation, crash_faults);
                }
            }
            TraceSource::ItfIndexed(indexed) => {
                for s in 0..self.total_steps {
                    let idx = usize::try_from(s).map_err(|_| TraceEngineError::StepOutOfRange {
                        step: s,
                        total_steps: self.total_steps,
                    })?;
                    let raw = indexed.read_state(idx)?;
                    let (incarnation, crash_faults) = extract_itf_incarnation_step(&raw);
                    push_incarnation_step(&mut epochs, s, incarnation, crash_faults);
                }
            }
            TraceSource::Kayotrc(reader) => {
                for s in 0..self.total_steps {
                    let entry = reader.read_step_ref(s)?;
                    let incarnation = entry.incarnation;
                    let crash_faults = if entry.rule_name == "kayo::crash" {
                        let mut out = Vec::with_capacity(entry.inputs.len());
                        for wv in &entry.inputs {
                            out.push(itf_value(&wv.clone().into_val()?));
                        }
                        out
                    } else {
                        Vec::new()
                    };
                    push_incarnation_step(&mut epochs, s, incarnation, crash_faults);
                }
            }
        }
        Ok(epochs)
    }

    /// Returns whether this engine is backed by streaming byte-offset ITF indexing.
    #[must_use]
    pub const fn is_stream_indexed_itf(&self) -> bool {
        matches!(self.source, TraceSource::ItfIndexed(_))
    }

    /// Returns `"ktrc"` for `KAYOTRC` traces or `"itf"` for ADR-015 ITF traces.
    #[must_use]
    pub const fn source_kind(&self) -> &'static str {
        match self.source {
            TraceSource::Kayotrc(_) => "ktrc",
            TraceSource::ItfMemory { .. } | TraceSource::ItfIndexed(_) => "itf",
        }
    }

    /// Total number of recorded states/steps in the trace.
    #[must_use]
    pub const fn total_steps(&self) -> u64 {
        self.total_steps
    }

    /// Returns the recorded incarnation epochs.
    #[must_use]
    pub fn incarnations(&self) -> &[IncarnationEpoch] {
        &self.incarnations
    }

    /// Returns crash metadata from `#meta.kayo.crash` or `KAYOTRC` v2 extensions if present.
    #[must_use]
    pub const fn crash_meta(&self) -> Option<&CrashMetaInfo> {
        self.crash_meta.as_ref()
    }

    /// Returns refinement post-mortem metadata from `#meta.kayo.refinement` or `KAYOTRC` v2
    /// extensions if present.
    #[must_use]
    pub const fn refinement_meta(&self) -> Option<&WireRefinementMeta> {
        self.refinement_meta.as_ref()
    }

    /// Returns the trace's declared variable / dimension names.
    #[must_use]
    pub fn vars(&self) -> Vec<String> {
        match &self.source {
            TraceSource::ItfMemory { vars, .. } => vars.clone(),
            TraceSource::ItfIndexed(idx) => idx.vars.clone(),
            TraceSource::Kayotrc(reader) => reader.header().dim_table.clone(),
        }
    }

    /// Returns the recorded machine name from `#meta.kayo.replay.machine` or `KAYOTRC` header,
    /// if present.
    #[must_use]
    pub fn recorded_machine(&self) -> Option<String> {
        match &self.source {
            TraceSource::Kayotrc(r) => Some(r.header().machine.clone()),
            TraceSource::ItfMemory { meta, .. } => meta["kayo"]["replay"]["machine"]
                .as_str()
                .map(ToOwned::to_owned),
            TraceSource::ItfIndexed(idx) => idx.meta["kayo"]["replay"]["machine"]
                .as_str()
                .map(ToOwned::to_owned),
        }
    }

    /// Returns the optional CAS `spec_snapshot_digest` recorded in this trace.
    #[must_use]
    pub fn spec_snapshot_digest(&self) -> Option<String> {
        match &self.source {
            TraceSource::Kayotrc(r) => r.header().spec_snapshot_digest.clone(),
            TraceSource::ItfMemory { meta, .. } => meta["kayo"]["replay"]["spec_snapshot_digest"]
                .as_str()
                .map(ToOwned::to_owned),
            TraceSource::ItfIndexed(idx) => idx.meta["kayo"]["replay"]["spec_snapshot_digest"]
                .as_str()
                .map(ToOwned::to_owned),
        }
    }

    /// Returns the `#meta.kayo.end` value (or normalized equivalent for `.ktrc`).
    #[must_use]
    pub fn end_summary(&self) -> Value {
        match &self.source {
            TraceSource::ItfMemory { meta, .. } => meta["kayo"]["end"].clone(),
            TraceSource::ItfIndexed(idx) => idx.meta["kayo"]["end"].clone(),
            TraceSource::Kayotrc(r) => wire_end_to_json(&r.header().end),
        }
    }

    /// Reads and normalizes step `step`.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError::StepOutOfRange`] if `step >= total_steps`, or a decoding error.
    pub fn read_step(&mut self, step: u64) -> Result<NormalizedStep, TraceEngineError> {
        if step >= self.total_steps {
            return Err(TraceEngineError::StepOutOfRange {
                step,
                total_steps: self.total_steps,
            });
        }
        match &mut self.source {
            TraceSource::ItfMemory { states, .. } => {
                let idx = usize::try_from(step).map_err(|_| TraceEngineError::StepOutOfRange {
                    step,
                    total_steps: self.total_steps,
                })?;
                Ok(normalize_itf_state(step, &states[idx]))
            }
            TraceSource::ItfIndexed(indexed) => {
                let idx = usize::try_from(step).map_err(|_| TraceEngineError::StepOutOfRange {
                    step,
                    total_steps: self.total_steps,
                })?;
                let val = indexed.read_state(idx)?;
                Ok(normalize_itf_state(step, &val))
            }
            TraceSource::Kayotrc(reader) => {
                let entry = reader.read_step_ref(step)?;
                let mut state_vars = BTreeMap::new();
                for (k, wv) in &entry.tapes {
                    state_vars.insert(k.clone(), itf_value(&wv.clone().into_val()?));
                }
                let st_val = entry.state.clone().into_val()?;
                if st_val != Val::Unit {
                    state_vars.insert(STATE_VAR.to_owned(), itf_value(&st_val));
                }
                let mut inputs = Vec::with_capacity(entry.inputs.len());
                for wv in &entry.inputs {
                    inputs.push(itf_value(&wv.clone().into_val()?));
                }
                let mut events = Vec::with_capacity(entry.events.len());
                for wv in &entry.events {
                    events.push(itf_value(&wv.clone().into_val()?));
                }
                Ok(NormalizedStep {
                    step: entry.step_index,
                    incarnation: entry.incarnation,
                    rule: entry.rule_name.clone(),
                    inputs,
                    events,
                    state_vars,
                })
            }
        }
    }

    // ========================================================================
    // summarize(mode)
    // ========================================================================

    /// Summarizes the trace according to `mode`.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] if any step read fails or `Window` bounds are invalid.
    #[expect(clippy::too_many_lines, reason = "handles all five SummaryMode variants across ktrc and itf fast paths")]
    pub fn summarize(&mut self, mode: SummaryMode) -> Result<TraceSummary, TraceEngineError> {
        let mut rule_histogram: BTreeMap<String, u64> = BTreeMap::new();
        let mut phases: Vec<PhaseSummary> = Vec::new();
        let mut changed_dims: BTreeSet<String> = BTreeSet::new();
        let mut window_steps: Option<Vec<StepDigest>> = None;

        let (scan_start, scan_end) = match mode {
            SummaryMode::Window { start, end } => {
                if self.total_steps == 0 {
                    (0, 0)
                } else {
                    let s = start.min(self.total_steps - 1);
                    let e = end.min(self.total_steps - 1);
                    if s > e {
                        return Err(TraceEngineError::Malformed(format!(
                            "invalid summary window [{start}, {end}]"
                        )));
                    }
                    (s, e)
                }
            }
            _ => (0, self.total_steps.saturating_sub(1)),
        };

        let need_steps = self.total_steps > 0 && !matches!(mode, SummaryMode::Incarnations);
        let need_rules = matches!(
            mode,
            SummaryMode::Overview | SummaryMode::Rules | SummaryMode::Window { .. }
        );
        let need_phases = matches!(mode, SummaryMode::Phases | SummaryMode::Overview);
        let need_diffs = matches!(mode, SummaryMode::Overview | SummaryMode::Window { .. });
        let is_window = matches!(mode, SummaryMode::Window { .. });

        if need_steps {
            let mut collected_window = is_window.then(Vec::new);
            match &mut self.source {
                TraceSource::Kayotrc(reader) => {
                    let dim_table = reader.header().dim_table.clone();
                    for s in scan_start..=scan_end {
                        let entry = reader.read_step_ref(s)?;
                        if need_rules {
                            *rule_histogram.entry(entry.rule_name.clone()).or_insert(0) += 1;
                        }
                        let mut step_changed = Vec::new();
                        if need_diffs && s > 0 {
                            for &dim_id in &entry.changed_dims {
                                if let Some(name) = dim_table.get(dim_id as usize) {
                                    changed_dims.insert(name.clone());
                                    if is_window {
                                        step_changed.push(name.clone());
                                    }
                                }
                            }
                        }
                        if need_phases {
                            let phase_label = wire_state_tag(&entry.state);
                            match phases.last_mut() {
                                Some(last)
                                    if last.incarnation == entry.incarnation
                                        && last.state_tag == phase_label =>
                                {
                                    last.end_step = s;
                                    last.step_count += 1;
                                }
                                _ => {
                                    phases.push(PhaseSummary {
                                        incarnation: entry.incarnation,
                                        state_tag: phase_label.to_owned(),
                                        start_step: s,
                                        end_step: s,
                                        step_count: 1,
                                    });
                                }
                            }
                        }
                        if let Some(ref mut w) = collected_window {
                            w.push(StepDigest {
                                step: entry.step_index,
                                incarnation: entry.incarnation,
                                rule: entry.rule_name.clone(),
                                changed_dims: step_changed,
                                event_count: entry.events.len(),
                            });
                        }
                    }
                }
                TraceSource::ItfMemory { states, .. } => {
                    for s in scan_start..=scan_end {
                        let idx = usize::try_from(s).map_err(|_| TraceEngineError::StepOutOfRange {
                            step: s,
                            total_steps: self.total_steps,
                        })?;
                        let Some(cur_obj) = states[idx].as_object() else {
                            continue;
                        };
                        let rule = cur_obj
                            .get(RULE_VAR)
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let incarnation = cur_obj
                            .get(INCARNATION_VAR)
                            .map_or(0, parse_incarnation_value);
                        if need_rules {
                            *rule_histogram.entry(rule.to_owned()).or_insert(0) += 1;
                        }
                        let mut step_changed = Vec::new();
                        if need_diffs
                            && idx > 0
                            && let Some(prev_obj) = states[idx - 1].as_object()
                        {
                            diff_itf_state_keys(prev_obj, cur_obj, |k| {
                                changed_dims.insert(k.to_owned());
                                if is_window {
                                    step_changed.push(k.to_owned());
                                }
                            });
                        }
                        if need_phases {
                            let phase_label = cur_obj
                                .get(STATE_VAR)
                                .and_then(|v| v.get("tag").and_then(Value::as_str))
                                .unwrap_or("stateless");
                            match phases.last_mut() {
                                Some(last)
                                    if last.incarnation == incarnation
                                        && last.state_tag == phase_label =>
                                {
                                    last.end_step = s;
                                    last.step_count += 1;
                                }
                                _ => {
                                    phases.push(PhaseSummary {
                                        incarnation,
                                        state_tag: phase_label.to_owned(),
                                        start_step: s,
                                        end_step: s,
                                        step_count: 1,
                                    });
                                }
                            }
                        }
                        if let Some(ref mut w) = collected_window {
                            let event_count = cur_obj
                                .get(EVENTS_VAR)
                                .and_then(Value::as_array)
                                .map_or(0, Vec::len);
                            w.push(StepDigest {
                                step: s,
                                incarnation,
                                rule: rule.to_owned(),
                                changed_dims: step_changed,
                                event_count,
                            });
                        }
                    }
                }
                TraceSource::ItfIndexed(indexed) => {
                    let mut prev_state: Option<Value> = if need_diffs && scan_start > 0 {
                        let prev_idx = usize::try_from(scan_start - 1).map_err(|_| {
                            TraceEngineError::StepOutOfRange {
                                step: scan_start - 1,
                                total_steps: self.total_steps,
                            }
                        })?;
                        Some(indexed.read_state(prev_idx)?)
                    } else {
                        None
                    };
                    for s in scan_start..=scan_end {
                        let idx = usize::try_from(s).map_err(|_| TraceEngineError::StepOutOfRange {
                            step: s,
                            total_steps: self.total_steps,
                        })?;
                        let cur_val = indexed.read_state(idx)?;
                        if let Some(cur_obj) = cur_val.as_object() {
                            let rule = cur_obj
                                .get(RULE_VAR)
                                .and_then(Value::as_str)
                                .unwrap_or("");
                            let incarnation = cur_obj
                                .get(INCARNATION_VAR)
                                .map_or(0, parse_incarnation_value);
                            if need_rules {
                                *rule_histogram.entry(rule.to_owned()).or_insert(0) += 1;
                            }
                            let mut step_changed = Vec::new();
                            if need_diffs
                                && let Some(prev_obj) =
                                    prev_state.as_ref().and_then(Value::as_object)
                            {
                                diff_itf_state_keys(prev_obj, cur_obj, |k| {
                                    changed_dims.insert(k.to_owned());
                                    if is_window {
                                        step_changed.push(k.to_owned());
                                    }
                                });
                            }
                            if need_phases {
                                let phase_label = cur_obj
                                    .get(STATE_VAR)
                                    .and_then(|v| v.get("tag").and_then(Value::as_str))
                                    .unwrap_or("stateless");
                                match phases.last_mut() {
                                    Some(last)
                                        if last.incarnation == incarnation
                                            && last.state_tag == phase_label =>
                                    {
                                        last.end_step = s;
                                        last.step_count += 1;
                                    }
                                    _ => {
                                        phases.push(PhaseSummary {
                                            incarnation,
                                            state_tag: phase_label.to_owned(),
                                            start_step: s,
                                            end_step: s,
                                            step_count: 1,
                                        });
                                    }
                                }
                            }
                            if let Some(ref mut w) = collected_window {
                                let event_count = cur_obj
                                    .get(EVENTS_VAR)
                                    .and_then(Value::as_array)
                                    .map_or(0, Vec::len);
                                w.push(StepDigest {
                                    step: s,
                                    incarnation,
                                    rule: rule.to_owned(),
                                    changed_dims: step_changed,
                                    event_count,
                                });
                            }
                        }
                        if need_diffs {
                            prev_state = Some(cur_val);
                        }
                    }
                }
            }
            window_steps = collected_window;
        }

        let include_incarnations =
            matches!(mode, SummaryMode::Overview | SummaryMode::Incarnations);

        Ok(TraceSummary {
            mode,
            source_kind: self.source_kind().to_owned(),
            machine: self.recorded_machine(),
            total_steps: self.total_steps,
            vars: self.vars(),
            end: self.end_summary(),
            crash_meta: self.crash_meta.clone(),
            rule_histogram: if need_rules {
                rule_histogram
            } else {
                BTreeMap::new()
            },
            incarnations: if include_incarnations {
                self.incarnations.clone()
            } else {
                Vec::new()
            },
            phases: if need_phases { phases } else { Vec::new() },
            changed_dims: changed_dims.into_iter().collect(),
            window_steps,
        })
    }

    // ========================================================================
    // inspect_step
    // ========================================================================

    /// Inspects `step`, optionally returning only a compact diff against `step - 1` and the
    /// list of unchanged variable keys.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError::StepOutOfRange`] if `step >= total_steps`.
    pub fn inspect_step(
        &mut self,
        step: u64,
        diff_only: bool,
        include_unchanged_keys: bool,
    ) -> Result<StepInspection, TraceEngineError> {
        let cur = self.read_step(step)?;
        if !diff_only {
            return Ok(StepInspection {
                step: cur.step,
                incarnation: cur.incarnation,
                rule: cur.rule,
                inputs: cur.inputs,
                events: cur.events,
                state: Some(cur.state_vars),
                diff: None,
                unchanged_keys: None,
            });
        }

        let prev_vars = if step > 0 {
            self.read_step(step - 1)?.state_vars
        } else {
            BTreeMap::new()
        };
        let diff = compute_state_diff(&prev_vars, &cur.state_vars);
        let unchanged_keys = if include_unchanged_keys {
            let mut unchanged = Vec::new();
            for (k, v) in &cur.state_vars {
                if prev_vars.get(k) == Some(v) {
                    unchanged.push(k.clone());
                }
            }
            Some(unchanged)
        } else {
            None
        };

        Ok(StepInspection {
            step: cur.step,
            incarnation: cur.incarnation,
            rule: cur.rule,
            inputs: cur.inputs,
            events: cur.events,
            state: None,
            diff: Some(diff),
            unchanged_keys,
        })
    }

    // ========================================================================
    // watch(dim_path, from_step, direction)
    // ========================================================================

    /// Finds the nearest previous (`Backward`) or next (`Forward`) mutation of `dim_path`
    /// starting from `from_step`.
    ///
    /// On `.ktrc` traces, uses the 2-level [`super::kayotrc::DimIndex`] in O(log n) to jump
    /// directly to mutation steps (for nested paths like `"a.b"`, jumps via root dim `"a"`).
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] if `from_step >= total_steps` or `dim_path` is empty.
    #[expect(clippy::too_many_lines, reason = "DimIndex fast path plus streaming fallback scan")]
    pub fn watch(
        &mut self,
        dim_path: &str,
        from_step: u64,
        direction: WatchDirection,
    ) -> Result<WatchResult, TraceEngineError> {
        if dim_path.is_empty() {
            return Err(TraceEngineError::InvalidPredicate(
                "watch dim_path must be non-empty".to_owned(),
            ));
        }
        if self.total_steps == 0 || from_step >= self.total_steps {
            return Err(TraceEngineError::StepOutOfRange {
                step: from_step,
                total_steps: self.total_steps,
            });
        }

        // Fast path on KAYOTRC using 2-level DimIndex, decoding ONLY the target root_dim.
        let root_dim = if dim_path == STATE_VAR || dim_path.starts_with("kayo::state.") {
            STATE_VAR
        } else {
            dim_path.split('.').next().unwrap_or(dim_path)
        };
        let ktrc_dim_id = match &self.source {
            TraceSource::Kayotrc(reader) => reader.dim_id(root_dim),
            _ => None,
        };

        if let Some(dim_id) = ktrc_dim_id {
            let mut cursor = from_step;
            let mut first_iter = true;
            loop {
                let candidate = match (&self.source, direction) {
                    (TraceSource::Kayotrc(r), WatchDirection::Backward) => {
                        if first_iter {
                            r.index().dim_index.last_change(dim_id, cursor)
                        } else {
                            r.index().dim_index.prev_change(dim_id, cursor)
                        }
                    }
                    (TraceSource::Kayotrc(r), WatchDirection::Forward) => {
                        r.index().dim_index.next_change(dim_id, cursor)
                    }
                    _ => None,
                };
                first_iter = false;
                let Some(cand_step) = candidate else {
                    return Ok(WatchResult::not_found(dim_path, from_step, direction));
                };
                if cand_step == 0 {
                    return Ok(WatchResult::not_found(dim_path, from_step, direction));
                }
                let TraceSource::Kayotrc(reader) = &mut self.source else {
                    return Ok(WatchResult::not_found(dim_path, from_step, direction));
                };
                let before_val = {
                    let prev_entry = reader.read_step_ref(cand_step - 1)?;
                    decode_ktrc_dim_path(prev_entry, root_dim, dim_path)?
                };
                let (after_val, rule, incarnation) = {
                    let cur_entry = reader.read_step_ref(cand_step)?;
                    let after = decode_ktrc_dim_path(cur_entry, root_dim, dim_path)?;
                    (after, cur_entry.rule_name.clone(), cur_entry.incarnation)
                };
                if before_val != after_val {
                    return Ok(WatchResult {
                        dim_path: dim_path.to_owned(),
                        from_step,
                        direction,
                        found: true,
                        match_step: Some(cand_step),
                        rule: Some(rule),
                        incarnation: Some(incarnation),
                        before_value: before_val,
                        after_value: after_val,
                    });
                }
                cursor = cand_step;
            }
        }

        // General scan for .itf.json (or non-indexed paths).
        match direction {
            WatchDirection::Backward => {
                if from_step == 0 {
                    return Ok(WatchResult::not_found(dim_path, from_step, direction));
                }
                let mut cur_step = self.read_step(from_step)?;
                let mut cur_val = resolve_itf_state_path(&cur_step.state_vars, dim_path).cloned();
                for s in (1..=from_step).rev() {
                    let prev_step = self.read_step(s - 1)?;
                    let prev_val = resolve_itf_state_path(&prev_step.state_vars, dim_path).cloned();
                    if prev_val != cur_val {
                        return Ok(WatchResult {
                            dim_path: dim_path.to_owned(),
                            from_step,
                            direction,
                            found: true,
                            match_step: Some(s),
                            rule: Some(cur_step.rule),
                            incarnation: Some(cur_step.incarnation),
                            before_value: prev_val,
                            after_value: cur_val,
                        });
                    }
                    cur_step = prev_step;
                    cur_val = prev_val;
                }
                Ok(WatchResult::not_found(dim_path, from_step, direction))
            }
            WatchDirection::Forward => {
                if from_step + 1 >= self.total_steps {
                    return Ok(WatchResult::not_found(dim_path, from_step, direction));
                }
                let mut prev_val =
                    resolve_itf_state_path(&self.read_step(from_step)?.state_vars, dim_path)
                        .cloned();
                for s in (from_step + 1)..self.total_steps {
                    let cur_step = self.read_step(s)?;
                    let cur_val = resolve_itf_state_path(&cur_step.state_vars, dim_path).cloned();
                    if cur_val != prev_val {
                        return Ok(WatchResult {
                            dim_path: dim_path.to_owned(),
                            from_step,
                            direction,
                            found: true,
                            match_step: Some(s),
                            rule: Some(cur_step.rule),
                            incarnation: Some(cur_step.incarnation),
                            before_value: prev_val,
                            after_value: cur_val,
                        });
                    }
                    prev_val = cur_val;
                }
                Ok(WatchResult::not_found(dim_path, from_step, direction))
            }
        }
    }

    // ========================================================================
    // bisect(mode, predicate, range)
    // ========================================================================

    /// Locates a predicate transition in `range` (default `0..total_steps`) using `mode`.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError::InvalidPredicate`] if `predicate` exceeds
    /// [`MAX_PREDICATE_NODES`] or [`MAX_PREDICATE_DEPTH`], or if step evaluation fails.
    pub fn bisect(
        &mut self,
        mode: BisectMode,
        predicate: &TracePredicate,
        range: Option<(u64, u64)>,
    ) -> Result<BisectResult, TraceEngineError> {
        self.bisect_with_program(mode, predicate, range, None)
    }

    /// Same as [`Self::bisect`], supplying an optional [`CoreProgram`] to enable fuel-capped
    /// [`TracePredicate::KayoQuery`] evaluation.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] on invalid predicate, invalid range, or query failure.
    #[expect(clippy::too_many_lines, reason = "three bisection modes plus diff construction")]
    pub fn bisect_with_program(
        &mut self,
        mode: BisectMode,
        predicate: &TracePredicate,
        range: Option<(u64, u64)>,
        core: Option<&CoreProgram>,
    ) -> Result<BisectResult, TraceEngineError> {
        predicate.validate()?;
        if self.total_steps == 0 {
            return Ok(BisectResult {
                mode,
                found: false,
                range_start: 0,
                range_end: 0,
                steps_evaluated: 0,
                before_step: None,
                match_step: None,
                match_rule: None,
                match_incarnation: None,
                diff: None,
            });
        }
        let max_idx = self.total_steps - 1;
        let (start, end) = match range {
            Some((s, e)) => {
                if s > e || s > max_idx {
                    return Err(TraceEngineError::Malformed(format!(
                        "invalid bisect range [{s}, {e}] for total_steps={}",
                        self.total_steps
                    )));
                }
                (s, e.min(max_idx))
            }
            None => (0, max_idx),
        };

        let mut query_ctx = QueryEvalContext::prepare(core, self.recorded_machine().as_deref());
        let mut steps_evaluated = 0_u64;

        let match_step = match mode {
            BisectMode::MonotoneBisect => {
                steps_evaluated += 1;
                if self.eval_predicate_at(end, predicate, &mut query_ctx)? {
                    steps_evaluated += 1;
                    if self.eval_predicate_at(start, predicate, &mut query_ctx)? {
                        Some(start)
                    } else {
                        let mut lo = start;
                        let mut hi = end;
                        while lo + 1 < hi {
                            let mid = lo + (hi - lo) / 2;
                            steps_evaluated += 1;
                            if self.eval_predicate_at(mid, predicate, &mut query_ctx)? {
                                hi = mid;
                            } else {
                                lo = mid;
                            }
                        }
                        Some(hi)
                    }
                } else {
                    None
                }
            }
            BisectMode::FirstMatch => {
                let mut found = None;
                for s in start..=end {
                    steps_evaluated += 1;
                    if self.eval_predicate_at(s, predicate, &mut query_ctx)? {
                        found = Some(s);
                        break;
                    }
                }
                found
            }
            BisectMode::LastMatch => {
                let mut found = None;
                for s in (start..=end).rev() {
                    steps_evaluated += 1;
                    if self.eval_predicate_at(s, predicate, &mut query_ctx)? {
                        found = Some(s);
                        break;
                    }
                }
                found
            }
        };

        let Some(matched) = match_step else {
            return Ok(BisectResult {
                mode,
                found: false,
                range_start: start,
                range_end: end,
                steps_evaluated,
                before_step: None,
                match_step: None,
                match_rule: None,
                match_incarnation: None,
                diff: None,
            });
        };

        let before_step = matched.checked_sub(1);
        let cur = self.read_step(matched)?;
        let prev_vars = match before_step {
            Some(prev) => self.read_step(prev)?.state_vars,
            None => BTreeMap::new(),
        };
        let diff = compute_state_diff(&prev_vars, &cur.state_vars);

        Ok(BisectResult {
            mode,
            found: true,
            range_start: start,
            range_end: end,
            steps_evaluated,
            before_step,
            match_step: Some(matched),
            match_rule: Some(cur.rule),
            match_incarnation: Some(cur.incarnation),
            diff: Some(diff),
        })
    }

    fn eval_predicate_at(
        &mut self,
        step: u64,
        predicate: &TracePredicate,
        query_ctx: &mut QueryEvalContext<'_>,
    ) -> Result<bool, TraceEngineError> {
        let cur = self.read_step(step)?;
        let prev = if predicate.uses_changed() && step > 0 {
            Some(self.read_step(step - 1)?)
        } else {
            None
        };
        eval_predicate_on_step(predicate, &cur, prev.as_ref(), query_ctx)
    }

    // ========================================================================
    // replay_probe (counterfactual --fork-at / --override / --guided-by)
    // ========================================================================

    /// Resolves the target machine name for `core` using the precedence:
    /// 1. explicit `machine_override`,
    /// 2. `#meta.kayo.replay.machine` (or `KAYOTRC` header `machine`),
    /// 3. `#meta.kayo.crash.refinement` or `#meta.kayo.refinement.name` -> `CoreRefinement.impl_ty`.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError::UnknownMachine`] if no matching machine can be resolved.
    pub fn resolve_target_machine<'a>(
        &self,
        core: &'a CoreProgram,
        machine_override: Option<&str>,
    ) -> Result<&'a CoreMachine, TraceEngineError> {
        let refinement_name_opt = self
            .crash_meta
            .as_ref()
            .and_then(|c| c.refinement.as_deref())
            .or_else(|| {
                self.refinement_meta
                    .as_ref()
                    .filter(|r| !r.name.is_empty())
                    .map(|r| r.name.as_str())
            });
        let candidate_name = if let Some(explicit) = machine_override {
            explicit.to_owned()
        } else if let Some(recorded) = self.recorded_machine() {
            recorded
        } else if let Some(refinement_name) = refinement_name_opt {
            let refinement = core
                .refinements
                .iter()
                .find(|r| r.name == refinement_name)
                .ok_or_else(|| {
                    TraceEngineError::UnknownMachine(format!(
                        "trace references unknown refinement `{refinement_name}`"
                    ))
                })?;
            match &refinement.impl_ty {
                TypeExpr::Named(name, _) => name.clone(),
                other => {
                    return Err(TraceEngineError::UnknownMachine(format!(
                        "refinement `{refinement_name}` impl_ty `{other:?}` is not a named machine"
                    )));
                }
            }
        } else {
            return Err(TraceEngineError::UnknownMachine(
                "no machine override, `#meta.kayo.replay.machine`, or `#meta.kayo.crash.refinement` found"
                    .to_owned(),
            ));
        };

        if let Some(exact) = core.machines.iter().find(|m| m.name == candidate_name) {
            return Ok(exact);
        }
        let mut instances = core
            .machines
            .iter()
            .filter(|m| m.source_name() == candidate_name);
        if let (Some(only), None) = (instances.next(), instances.next()) {
            return Ok(only);
        }
        Err(TraceEngineError::UnknownMachine(format!(
            "machine `{candidate_name}` not found in target specification"
        )))
    }

    /// Same as [`Self::resolve_target_machine`], optionally falling back to the sole machine in
    /// `core` when `allow_single_machine_fallback` is `true`, `machine_override` is `None`, and
    /// `core.machines.len() == 1`.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError::UnknownMachine`] if no machine can be resolved.
    pub fn resolve_target_machine_with_fallback<'a>(
        &self,
        core: &'a CoreProgram,
        machine_override: Option<&str>,
        allow_single_machine_fallback: bool,
    ) -> Result<&'a CoreMachine, TraceEngineError> {
        match self.resolve_target_machine(core, machine_override) {
            Ok(m) => Ok(m),
            Err(_)
                if allow_single_machine_fallback
                    && machine_override.is_none()
                    && core.machines.len() == 1 =>
            {
                Ok(&core.machines[0])
            }
            Err(e) => Err(e),
        }
    }

    /// Runs a counterfactual replay probe starting at `opts.fork_at`, applying optional
    /// tape/state overrides, executing explicit or trace-guided actions under normative limits and
    /// a host [`Budget`], checking invariants, and optionally switching specs from CAS v1 -> v2.
    ///
    /// Fails closed with [`TraceEngineError::SchemaIncompatible`] if the reconstructed state
    /// does not match the target machine's tape or typestate schema.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError`] on out-of-range `fork_at`, unknown machine, schema
    /// incompatibility, invalid predicate, or CAS snapshot failure.
    #[expect(clippy::too_many_lines, reason = "counterfactual fork/override/guided replay loop")]
    pub fn replay_probe(
        &mut self,
        core: &CoreProgram,
        opts: &ReplayProbeOptions,
        wasm_hooks: Option<&WasmHooks>,
    ) -> Result<ReplayProbeResult, TraceEngineError> {
        for inv in &opts.check_invariants {
            inv.validate()?;
        }
        if opts.fork_at >= self.total_steps {
            return Err(TraceEngineError::StepOutOfRange {
                step: opts.fork_at,
                total_steps: self.total_steps,
            });
        }

        // Optional CAS v1 -> v2 spec switching & structural diff.
        let (cas_v1_core, spec_diff) = load_cas_v1_snapshot(
            opts.cas_store_path.as_deref(),
            self.spec_snapshot_digest().as_deref(),
            core,
            opts.patched_core.as_ref(),
        )?;

        let target_core = opts
            .patched_core
            .as_ref()
            .or(cas_v1_core.as_deref())
            .unwrap_or(core);

        let machine = self.resolve_target_machine(target_core, opts.machine.as_deref())?;
        let base_step = self.read_step(opts.fork_at)?;

        // Fail-closed schema validation & reconstruction of tapes + typestate.
        let known_tapes: BTreeSet<&str> = machine.tapes.iter().map(|t| t.name.as_str()).collect();
        for key in opts.tape_overrides.keys() {
            if !known_tapes.contains(key.as_str()) {
                return Err(TraceEngineError::SchemaIncompatible(format!(
                    "override references unknown tape `{key}` on machine `{}`",
                    machine.name
                )));
            }
        }
        for key in base_step.state_vars.keys() {
            if key == STATE_VAR {
                continue;
            }
            if !known_tapes.contains(key.as_str()) {
                return Err(TraceEngineError::SchemaIncompatible(format!(
                    "trace state contains tape `{key}` absent from machine `{}`",
                    machine.name
                )));
            }
        }

        let mut init_tapes: BTreeMap<String, Val> = BTreeMap::new();
        for tape in &machine.tapes {
            let raw_val = opts
                .tape_overrides
                .get(&tape.name)
                .or_else(|| base_step.state_vars.get(&tape.name))
                .ok_or_else(|| {
                    TraceEngineError::SchemaIncompatible(format!(
                        "missing required tape `{}` for machine `{}`",
                        tape.name, machine.name
                    ))
                })?;
            if raw_val.get("#unserializable").and_then(Value::as_str) == Some(ABSENT_MARKER) {
                return Err(TraceEngineError::SchemaIncompatible(format!(
                    "tape `{}` is marked `kayo::absent` at step {}",
                    tape.name, opts.fork_at
                )));
            }
            let decoded = decode_itf_value(target_core, &tape.ty, raw_val).map_err(|detail| {
                TraceEngineError::SchemaIncompatible(format!(
                    "tape `{}` value incompatible with type `{:?}`: {detail}",
                    tape.name, tape.ty
                ))
            })?;
            init_tapes.insert(tape.name.clone(), decoded);
        }

        let init_state = if machine.states.is_empty() {
            if let Some(ov) = &opts.state_override
                && *ov != json!({ "#tup": [] })
            {
                return Err(TraceEngineError::SchemaIncompatible(format!(
                    "machine `{}` is stateless, cannot apply state override {ov}",
                    machine.name
                )));
            }
            if let Some(rec_state) = base_step.state_vars.get(STATE_VAR)
                && *rec_state != json!({ "#tup": [] })
                && rec_state.get("#unserializable").and_then(Value::as_str) != Some(ABSENT_MARKER)
            {
                return Err(TraceEngineError::SchemaIncompatible(format!(
                    "machine `{}` is stateless, but trace has `kayo::state` = {rec_state}",
                    machine.name
                )));
            }
            Val::Unit
        } else {
            let raw_state = opts
                .state_override
                .as_ref()
                .or_else(|| base_step.state_vars.get(STATE_VAR))
                .ok_or_else(|| {
                    TraceEngineError::SchemaIncompatible(format!(
                        "stateful machine `{}` requires `kayo::state` at step {}",
                        machine.name, opts.fork_at
                    ))
                })?;
            decode_itf_variant(
                target_core,
                &machine.name,
                &machine.states,
                (&[], &[]),
                raw_state,
            )
            .map_err(|detail| {
                TraceEngineError::SchemaIncompatible(format!(
                    "typestate value incompatible with machine `{}`: {detail}",
                    machine.name
                ))
            })?
        };

        let max_steps = if opts.max_steps == 0 {
            DEFAULT_PROBE_MAX_STEPS
        } else {
            opts.max_steps
        };
        let limits = NormativeLimits {
            machine_steps: max_steps,
            call_depth: NormativeLimits::DEFAULT_CALL_DEPTH,
            call_fuel: if opts.max_call_fuel == 0 {
                NormativeLimits::DEFAULT_CALL_FUEL
            } else {
                opts.max_call_fuel
            },
        };

        let prepared = Box::new(PreparedProgram::new(target_core));
        let base_hooks = wasm_hooks.cloned().unwrap_or_default();
        let hooks = self.prepare_probe_hooks(
            target_core,
            &prepared,
            machine,
            opts,
            &base_hooks,
            limits,
        )?;
        let mut session = Box::new(
            MachineSession::from_state_with_hooks(
                &prepared,
                &machine.name,
                init_tapes,
                init_state,
                hooks,
                limits,
            )
            .map_err(|outcome| {
                TraceEngineError::SchemaIncompatible(format!(
                    "MachineSession rejected reconstructed state: {outcome:?}"
                ))
            })?,
        );

        if let Some(budget_limits) = opts.host_budget {
            *session = session.with_budget(Arc::new(Budget::new(budget_limits)));
        }

        // Build action queue (explicit actions, or trace-guided actions, or automatic steps).
        let planned_actions: Vec<ProbeAction> = if !opts.actions.is_empty() {
            opts.actions.clone()
        } else if opts.guided_by_remaining_trace {
            self.extract_guided_actions(machine, opts.fork_at, max_steps)?
        } else {
            vec![ProbeAction::ResumeSteps { max_steps }]
        };

        self.execute_probe_actions(
            target_core,
            machine,
            &mut session,
            opts,
            &base_step,
            planned_actions,
            max_steps,
            spec_diff,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "bounded counterfactual step execution loop separated to keep stack frames small"
    )]
    fn execute_probe_actions(
        &mut self,
        target_core: &CoreProgram,
        machine: &CoreMachine,
        session: &mut MachineSession<'_>,
        opts: &ReplayProbeOptions,
        base_step: &NormalizedStep,
        planned_actions: Vec<ProbeAction>,
        max_steps: u64,
        spec_diff: Option<DeclDigestDiff>,
    ) -> Result<ReplayProbeResult, TraceEngineError> {
        let mut steps_out: Vec<ProbeStep> = Vec::new();
        let mut invariant_violations: Vec<InvariantViolation> = Vec::new();
        let mut diverged_from_trace_at: Option<u64> = None;
        let mut budget_exhausted = false;
        let mut end_kind: &'static str = "ok";
        let mut end_reason: Option<String> = None;
        let mut query_ctx = QueryEvalContext::prepare(Some(target_core), Some(&machine.name));

        // Record step 0 of the probe (the forked/overridden starting state).
        let mut prev_norm = session_to_normalized(
            opts.fork_at,
            base_step.incarnation,
            "kayo::fork".to_owned(),
            Vec::new(),
            Vec::new(),
            session.tapes(),
            session.state(),
        );
        check_invariants_on_step(
            &opts.check_invariants,
            &prev_norm,
            None,
            &mut query_ctx,
            &mut invariant_violations,
        )?;
        steps_out.push(ProbeStep::from_normalized(&prev_norm));

        let mut taken_steps = 0_u64;
        'actions: for action in planned_actions {
            if taken_steps >= max_steps {
                end_kind = "step-cap";
                end_reason = Some(format!("reached probe max_steps ({max_steps})"));
                break;
            }
            match action {
                ProbeAction::Invoke { rule, args } => {
                    let rule_decl = machine
                        .rules
                        .iter()
                        .find(|r| r.name == rule && is_input_rule(r))
                        .ok_or_else(|| {
                            TraceEngineError::ReplayProbe(format!(
                                "unknown input rule `{rule}` on machine `{}`",
                                machine.name
                            ))
                        })?;
                    let params = rule_params(rule_decl);
                    if params.len() != args.len() {
                        return Err(TraceEngineError::ReplayProbe(format!(
                            "rule `{rule}` expects {} args, got {}",
                            params.len(),
                            args.len()
                        )));
                    }
                    let mut decoded_args = Vec::with_capacity(args.len());
                    for ((pname, pty), raw_arg) in params.into_iter().zip(&args) {
                        let val = decode_itf_value(target_core, pty, raw_arg).map_err(|d| {
                            TraceEngineError::SchemaIncompatible(format!(
                                "rule `{rule}` arg `{pname}` decode failed: {d}"
                            ))
                        })?;
                        decoded_args.push(val);
                    }
                    match session.fire(&rule, decoded_args) {
                        Ok(fired) => {
                            taken_steps += 1;
                            let global_step = opts.fork_at + taken_steps;
                            let events: Vec<Value> =
                                fired.events.iter().map(itf_value).collect();
                            let norm = session_to_normalized(
                                global_step,
                                base_step.incarnation,
                                fired.fired_rule_name.unwrap_or(rule),
                                args,
                                events,
                                session.tapes(),
                                session.state(),
                            );
                            if diverged_from_trace_at.is_none()
                                && global_step < self.total_steps
                                && self.read_step(global_step)?.state_vars != norm.state_vars
                            {
                                diverged_from_trace_at = Some(global_step);
                            }
                            check_invariants_on_step(
                                &opts.check_invariants,
                                &norm,
                                Some(&prev_norm),
                                &mut query_ctx,
                                &mut invariant_violations,
                            )?;
                            steps_out.push(ProbeStep::from_normalized(&norm));
                            prev_norm = norm;
                        }
                        Err(outcome) => {
                            classify_probe_outcome(
                                &outcome,
                                &mut end_kind,
                                &mut end_reason,
                                &mut budget_exhausted,
                            );
                            break 'actions;
                        }
                    }
                }
                ProbeAction::Resume | ProbeAction::ResumeSteps { .. } => {
                    let seg_cap = match action {
                        ProbeAction::ResumeSteps { max_steps: m } => m,
                        _ => max_steps.saturating_sub(taken_steps),
                    };
                    let mut seg_taken = 0_u64;
                    while seg_taken < seg_cap && taken_steps < max_steps {
                        match session.step() {
                            SessionStep::Stepped(step_val) => {
                                taken_steps += 1;
                                seg_taken += 1;
                                let global_step = opts.fork_at + taken_steps;
                                let rule_name = session
                                    .last_fired_rule_name()
                                    .unwrap_or("kayo::auto")
                                    .to_owned();
                                let events = extract_step_events(&step_val);
                                let norm = session_to_normalized(
                                    global_step,
                                    base_step.incarnation,
                                    rule_name,
                                    Vec::new(),
                                    events,
                                    session.tapes(),
                                    session.state(),
                                );
                                if diverged_from_trace_at.is_none()
                                    && global_step < self.total_steps
                                    && self.read_step(global_step)?.state_vars != norm.state_vars
                                {
                                    diverged_from_trace_at = Some(global_step);
                                }
                                check_invariants_on_step(
                                    &opts.check_invariants,
                                    &norm,
                                    Some(&prev_norm),
                                    &mut query_ctx,
                                    &mut invariant_violations,
                                )?;
                                steps_out.push(ProbeStep::from_normalized(&norm));
                                prev_norm = norm;
                            }
                            SessionStep::Quiescent => break,
                            SessionStep::Stopped(outcome) => {
                                classify_probe_outcome(
                                    &outcome,
                                    &mut end_kind,
                                    &mut end_reason,
                                    &mut budget_exhausted,
                                );
                                break 'actions;
                            }
                        }
                    }
                }
            }
        }

        Ok(ReplayProbeResult {
            machine: machine.name.clone(),
            fork_at: opts.fork_at,
            steps: steps_out,
            end_kind: end_kind.to_owned(),
            end_reason,
            budget_exhausted,
            invariant_violations,
            diverged_from_trace_at,
            spec_diff,
        })
    }

    fn prepare_probe_hooks(
        &mut self,
        target_core: &CoreProgram,
        prepared: &PreparedProgram<'_>,
        machine: &CoreMachine,
        opts: &ReplayProbeOptions,
        base_hooks: &WasmHooks,
        limits: NormativeLimits,
    ) -> Result<WasmHooks, TraceEngineError> {
        let cassettes = if opts.hook_cassettes.is_empty() {
            self.extract_recorded_hook_cassettes(opts.cas_store_path.as_deref())?
        } else {
            opts.hook_cassettes.clone()
        };
        if cassettes.is_empty() {
            return Ok(base_hooks.clone());
        }

        let cursors = if !opts.hook_cursors.is_empty() {
            opts.hook_cursors.clone()
        } else if opts.fork_at == 0 {
            BTreeMap::new()
        } else {
            self.resolve_hook_cursors_at(
                target_core,
                prepared,
                machine,
                opts.fork_at,
                base_hooks,
                &cassettes,
                limits,
            )?
        };
        Ok(build_replaying_hooks_at(base_hooks, &cassettes, &cursors)?)
    }

    fn extract_recorded_hook_cassettes(
        &self,
        cas_store_path: Option<&Path>,
    ) -> Result<BTreeMap<String, HookCassette>, TraceEngineError> {
        match &self.source {
            TraceSource::ItfMemory { meta, .. } => decode_itf_meta_cassettes(meta),
            TraceSource::ItfIndexed(idx) => decode_itf_meta_cassettes(&idx.meta),
            TraceSource::Kayotrc(reader) => {
                load_header_hook_cassettes(reader.header(), cas_store_path).map_err(|e| match e {
                    KayotrcError::Cas(msg) => TraceEngineError::CasSnapshot(msg),
                    other => TraceEngineError::Kayotrc(other),
                })
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "explicit cursor seek parameters")]
    fn resolve_hook_cursors_at(
        &mut self,
        target_core: &CoreProgram,
        prepared: &PreparedProgram<'_>,
        machine: &CoreMachine,
        fork_at: u64,
        base_hooks: &WasmHooks,
        cassettes: &BTreeMap<String, HookCassette>,
        limits: NormativeLimits,
    ) -> Result<BTreeMap<String, usize>, TraceEngineError> {
        let (decoded, embedded_cp) = match &mut self.source {
            TraceSource::Kayotrc(reader) => {
                let mut embedded_cp = None;
                if let Some(cp_idx) = reader.nearest_checkpoint_index(fork_at) {
                    let (entry, saved) =
                        reader.read_checkpoint(cp_idx, Some(target_core.consts.len()))?;
                    if entry.step == fork_at {
                        return Ok(saved.hook_cursors().clone());
                    }
                    let action_idx = usize::try_from(entry.action_index).unwrap_or(0);
                    embedded_cp = Some((entry.step, action_idx, entry.action_steps_consumed, saved));
                }
                let mut init_tapes = BTreeMap::new();
                for (k, wv) in reader.header().init_tapes.clone() {
                    init_tapes.insert(k, wv.into_val()?);
                }
                let init_state = reader.header().init_state.clone();
                let actions = reader.read_all_actions()?;
                (
                    DecodedItfReplayInputs {
                        init_tapes,
                        init_state,
                        actions,
                    },
                    embedded_cp,
                )
            }
            TraceSource::ItfMemory { meta, .. } => {
                (decode_itf_replay_inputs(target_core, machine, meta)?, None)
            }
            TraceSource::ItfIndexed(idx) => (
                decode_itf_replay_inputs(target_core, machine, &idx.meta)?,
                None,
            ),
        };

        let effective_core =
            prepare_core_for_init_state(target_core, machine, decoded.init_state.as_deref())
                .map_err(|e| TraceEngineError::ReplayProbe(e.to_string()))?;

        let cache_key = (
            effective_core.semantic_digest.clone(),
            machine.name.clone(),
            limits,
        );
        if self.checkpoint_cache_key.as_ref() != Some(&cache_key) {
            self.checkpoint_cache.clear();
            self.checkpoint_cache_key = Some(cache_key);
        }
        if let Some((cp_step, action_idx, action_steps_consumed, saved)) = embedded_cp
            && !self.checkpoint_cache.contains_step(cp_step)
        {
            self.checkpoint_cache.insert_with_action(
                cp_step,
                action_idx,
                action_steps_consumed,
                saved,
            );
        }

        seek_hook_cursors_for_core(
            effective_core,
            prepared,
            &machine.name,
            &decoded.init_tapes,
            &decoded.actions,
            base_hooks,
            cassettes,
            limits,
            &mut self.checkpoint_cache,
            fork_at,
        )
    }

    fn extract_guided_actions(
        &mut self,
        machine: &CoreMachine,
        fork_at: u64,
        max_steps: u64,
    ) -> Result<Vec<ProbeAction>, TraceEngineError> {
        let mut actions = Vec::new();
        let mut pending_auto = 0_u64;
        let mut queued_steps = 0_u64;
        for s in (fork_at + 1)..self.total_steps {
            if queued_steps >= max_steps {
                break;
            }
            let st = self.read_step(s)?;
            if st.rule == "kayo::init" || st.rule == "kayo::crash" {
                continue;
            }
            let is_input = machine
                .rules
                .iter()
                .any(|r| r.name == st.rule && is_input_rule(r));
            if is_input {
                if pending_auto > 0 {
                    actions.push(ProbeAction::ResumeSteps {
                        max_steps: pending_auto,
                    });
                    pending_auto = 0;
                }
                actions.push(ProbeAction::Invoke {
                    rule: st.rule,
                    args: st.inputs,
                });
                queued_steps += 1;
            } else {
                pending_auto += 1;
                queued_steps += 1;
            }
        }
        if pending_auto > 0 {
            actions.push(ProbeAction::ResumeSteps {
                max_steps: pending_auto,
            });
        }
        Ok(actions)
    }
}

fn decode_hex_bytes_strict(digits: &str) -> Result<Vec<u8>, String> {
    if !digits.bytes().all(|b| b.is_ascii_hexdigit()) || !digits.len().is_multiple_of(2) {
        return Err(format!("invalid hex string `{digits}`"));
    }
    (0..digits.len())
        .step_by(2)
        .map(|i| {
            u8::from_str_radix(&digits[i..i + 2], 16)
                .map_err(|_| format!("invalid hex byte `{}`", &digits[i..i + 2]))
        })
        .collect()
}

fn decode_itf_meta_cassettes(
    meta: &Value,
) -> Result<BTreeMap<String, HookCassette>, TraceEngineError> {
    let Some(raw) = meta["kayo"]["replay"].get("hooks_cassette") else {
        return Ok(BTreeMap::new());
    };
    if raw.is_null() {
        return Ok(BTreeMap::new());
    }
    let obj = raw.as_object().ok_or_else(|| {
        TraceEngineError::Malformed("`#meta.kayo.replay.hooks_cassette` must be an object".to_owned())
    })?;
    let mut out = BTreeMap::new();
    for (hook, val) in obj {
        let hex_str = val.as_str().ok_or_else(|| {
            TraceEngineError::Malformed(format!("cassette for hook `{hook}` must be a hex string"))
        })?;
        let bytes = decode_hex_bytes_strict(hex_str).map_err(|d| {
            TraceEngineError::Malformed(format!("cassette hex decode for `{hook}` failed: {d}"))
        })?;
        let cassette = HookCassette::decode(&bytes).map_err(|e| {
            TraceEngineError::Malformed(format!("cassette decode for `{hook}` failed: {e}"))
        })?;
        out.insert(hook.clone(), cassette);
    }
    Ok(out)
}

struct DecodedItfReplayInputs {
    init_tapes: BTreeMap<String, Val>,
    init_state: Option<String>,
    actions: Vec<ReplayAction>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "isolated helper keeps resolve_hook_cursors_at stack frame small"
)]
fn seek_hook_cursors_for_core(
    effective_core: Cow<'_, CoreProgram>,
    prepared: &PreparedProgram<'_>,
    machine_name: &str,
    init_tapes: &BTreeMap<String, Val>,
    actions: &[ReplayAction],
    base_hooks: &WasmHooks,
    cassettes: &BTreeMap<String, HookCassette>,
    limits: NormativeLimits,
    cache: &mut CheckpointCache,
    fork_at: u64,
) -> Result<BTreeMap<String, usize>, TraceEngineError> {
    match effective_core {
        Cow::Borrowed(_) => {
            let (_, active_hooks) = seek_session_with_hooks_at(
                prepared,
                machine_name,
                init_tapes,
                actions,
                base_hooks,
                cassettes,
                limits,
                cache,
                fork_at,
            )?;
            Ok(capture_hook_cursors(&active_hooks))
        }
        Cow::Owned(resealed) => {
            let resealed_prepared = Box::new(PreparedProgram::new(&resealed));
            let (_, active_hooks) = seek_session_with_hooks_at(
                &resealed_prepared,
                machine_name,
                init_tapes,
                actions,
                base_hooks,
                cassettes,
                limits,
                cache,
                fork_at,
            )?;
            Ok(capture_hook_cursors(&active_hooks))
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "decodes init_state, init_tapes, and actions from #meta.kayo.replay"
)]
fn decode_itf_replay_inputs(
    core: &CoreProgram,
    machine: &CoreMachine,
    meta: &Value,
) -> Result<DecodedItfReplayInputs, TraceEngineError> {
    let replay = meta["kayo"]["replay"].as_object().ok_or_else(|| {
        TraceEngineError::ReplayProbe(
            "cannot resolve hook cursors at fork_at > 0 without `#meta.kayo.replay` or explicit `hook_cursors`".to_owned(),
        )
    })?;
    let init_state = match replay.get("init_state") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if s.is_empty() => None,
        Some(Value::String(s)) => Some(s.clone()),
        Some(_) => {
            return Err(TraceEngineError::Malformed(
                "`#meta.kayo.replay.init_state` must be a string".to_owned(),
            ));
        }
    };
    let raw_tapes = replay
        .get("init_tapes")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            TraceEngineError::Malformed("missing `#meta.kayo.replay.init_tapes`".to_owned())
        })?;
    let mut init_tapes = BTreeMap::new();
    for tape in &machine.tapes {
        let raw_v = raw_tapes.get(&tape.name).ok_or_else(|| {
            TraceEngineError::SchemaIncompatible(format!(
                "missing init tape `{}` in `#meta.kayo.replay.init_tapes`",
                tape.name
            ))
        })?;
        let val = decode_itf_value(core, &tape.ty, raw_v).map_err(|d| {
            TraceEngineError::SchemaIncompatible(format!(
                "failed to decode init tape `{}`: {d}",
                tape.name
            ))
        })?;
        init_tapes.insert(tape.name.clone(), val);
    }

    let raw_actions = replay
        .get("actions")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            TraceEngineError::Malformed("missing `#meta.kayo.replay.actions`".to_owned())
        })?;
    let mut actions = Vec::with_capacity(raw_actions.len());
    for item in raw_actions {
        let obj = item
            .as_object()
            .ok_or_else(|| TraceEngineError::Malformed("replay action must be an object".to_owned()))?;
        let kind = match obj.get("kind").and_then(Value::as_str) {
            Some(k) => k,
            None if obj.contains_key("rule") => "invoke",
            None => {
                return Err(TraceEngineError::Malformed(
                    "replay action missing `kind`".to_owned(),
                ));
            }
        };
        match kind {
            "resume" => match obj.get("max_steps").and_then(Value::as_u64) {
                Some(max_steps) => actions.push(ReplayAction::ResumeSteps { max_steps }),
                None => actions.push(ReplayAction::Resume),
            },
            "invoke" => {
                let rule_name = obj.get("rule").and_then(Value::as_str).ok_or_else(|| {
                    TraceEngineError::Malformed("invoke action missing `rule`".to_owned())
                })?;
                let raw_args = obj.get("args").and_then(Value::as_array).ok_or_else(|| {
                    TraceEngineError::Malformed("invoke action missing `args`".to_owned())
                })?;
                let rule_decl = machine
                    .rules
                    .iter()
                    .find(|r| r.name == rule_name && is_input_rule(r))
                    .ok_or_else(|| {
                        TraceEngineError::SchemaIncompatible(format!(
                            "unknown input rule `{rule_name}` on machine `{}`",
                            machine.name
                        ))
                    })?;
                let params = rule_params(rule_decl);
                if params.len() != raw_args.len() {
                    return Err(TraceEngineError::SchemaIncompatible(format!(
                        "input rule `{rule_name}` expects {} args, got {}",
                        params.len(),
                        raw_args.len()
                    )));
                }
                let mut decoded_args = Vec::with_capacity(params.len());
                for ((pname, pty), raw_arg) in params.into_iter().zip(raw_args) {
                    let val = decode_itf_value(core, pty, raw_arg).map_err(|d| {
                        TraceEngineError::SchemaIncompatible(format!(
                            "rule `{rule_name}` arg `{pname}` decode failed: {d}"
                        ))
                    })?;
                    decoded_args.push(val);
                }
                actions.push(ReplayAction::Invoke {
                    rule: rule_name.to_owned(),
                    args: decoded_args,
                });
            }
            other => {
                return Err(TraceEngineError::Malformed(format!(
                    "unknown replay action kind `{other}`"
                )));
            }
        }
    }
    Ok(DecodedItfReplayInputs {
        init_tapes,
        init_state,
        actions,
    })
}

fn load_cas_v1_snapshot(
    cas_store_path: Option<&Path>,
    snapshot_digest_hex: Option<&str>,
    base_core: &CoreProgram,
    patched_core: Option<&CoreProgram>,
) -> Result<(Option<Box<CoreProgram>>, Option<DeclDigestDiff>), TraceEngineError> {
    let (Some(cas_path), Some(snap_hex)) = (cas_store_path, snapshot_digest_hex) else {
        return Ok((None, None));
    };
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (cas_path, snap_hex, base_core, patched_core);
        Err(TraceEngineError::CasSnapshot(
            "CAS store is unavailable on wasm32".to_owned(),
        ))
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let digest = parse_digest_hex(snap_hex)
            .map_err(|e| TraceEngineError::CasSnapshot(e.to_string()))?;
        let store =
            CasStore::open(cas_path).map_err(|e| TraceEngineError::CasSnapshot(e.to_string()))?;
        let snap = ReplaySpecSnapshot::load_from_cas(&store, &digest)
            .map_err(TraceEngineError::CasSnapshot)?
            .ok_or_else(|| {
                TraceEngineError::CasSnapshot(format!("snapshot {digest} missing from CAS store"))
            })?;
        let target_for_diff = patched_core.unwrap_or(base_core);
        let diff = Some(snap.diff_against(target_for_diff));
        let v1_core = if patched_core.is_none() {
            Some(Box::new(
                elaborate_from_snapshot(&snap).map_err(TraceEngineError::CasSnapshot)?,
            ))
        } else {
            None
        };
        Ok((v1_core, diff))
    }
}

fn is_input_rule(rule: &RuleDecl) -> bool {
    rule.has_input_parens || rule.input.is_some()
}

fn rule_params(rule: &RuleDecl) -> Vec<(&str, &TypeExpr)> {
    rule.input
        .iter()
        .chain(&rule.extra_inputs)
        .map(|(name, ty)| (name.as_str(), ty))
        .collect()
}

fn extract_step_events(step_val: &Val) -> Vec<Value> {
    if let Val::Step(step) = step_val
        && let Val::Some(ev) = &step.event
    {
        return vec![itf_value(ev)];
    }
    Vec::new()
}

fn session_to_normalized(
    step: u64,
    incarnation: u64,
    rule: String,
    inputs: Vec<Value>,
    events: Vec<Value>,
    tapes: &BTreeMap<String, Val>,
    state: &Val,
) -> NormalizedStep {
    let mut state_vars = BTreeMap::new();
    for (k, v) in tapes {
        state_vars.insert(k.clone(), itf_value(v));
    }
    if *state != Val::Unit {
        state_vars.insert(STATE_VAR.to_owned(), itf_value(state));
    }
    NormalizedStep {
        step,
        incarnation,
        rule,
        inputs,
        events,
        state_vars,
    }
}

fn classify_probe_outcome(
    outcome: &EvalOutcome,
    end_kind: &mut &'static str,
    end_reason: &mut Option<String>,
    budget_exhausted: &mut bool,
) {
    match outcome {
        EvalOutcome::Finished(_) => {
            *end_kind = "ok";
            *end_reason = None;
        }
        EvalOutcome::Refused(reason) => {
            *end_kind = "refused";
            *end_reason = Some(reason.clone());
        }
        EvalOutcome::Incomplete { reason } => {
            *end_kind = "incomplete";
            *end_reason = Some(reason.clone());
            if reason.starts_with("budget:") || reason.contains("fuel-exhausted") {
                *budget_exhausted = true;
            }
        }
        EvalOutcome::SoundnessFault { reason } => {
            *end_kind = "soundness-fault";
            *end_reason = Some(reason.clone());
        }
    }
}

fn check_invariants_on_step(
    invariants: &[TracePredicate],
    cur: &NormalizedStep,
    prev: Option<&NormalizedStep>,
    query_ctx: &mut QueryEvalContext<'_>,
    violations: &mut Vec<InvariantViolation>,
) -> Result<(), TraceEngineError> {
    for (idx, pred) in invariants.iter().enumerate() {
        if !eval_predicate_on_step(pred, cur, prev, query_ctx)? {
            violations.push(InvariantViolation {
                step: cur.step,
                invariant_index: idx,
                rule: cur.rule.clone(),
            });
        }
    }
    Ok(())
}

// ============================================================================
// Summary, Inspection, Diff, Watch, Bisect, and Probe DTOs
// ============================================================================

/// Summary mode for [`TraceEngine::summarize`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum SummaryMode {
    /// High-level overview (steps, rules, incarnations, phases, changed dims, end verdict).
    Overview,
    /// Incarnation/crash epoch boundaries and hardware faults.
    Incarnations,
    /// Contiguous machine typestate phases across the trace.
    Phases,
    /// Rule firing frequency histogram.
    Rules,
    /// Step-by-step compact digest within an inclusive `[start, end]` window.
    Window {
        /// Inclusive start step.
        start: u64,
        /// Inclusive end step.
        end: u64,
    },
}

/// Contiguous phase of steps sharing the same `(incarnation, kayo::state tag)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PhaseSummary {
    /// Incarnation epoch.
    pub incarnation: u64,
    /// Typestate variant tag (or `"stateless"`).
    pub state_tag: String,
    /// First step in this phase (inclusive).
    pub start_step: u64,
    /// Last step in this phase (inclusive).
    pub end_step: u64,
    /// Number of steps in this phase.
    pub step_count: u64,
}

/// Compact per-step digest returned inside [`SummaryMode::Window`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepDigest {
    /// Zero-based step index.
    pub step: u64,
    /// Incarnation epoch.
    pub incarnation: u64,
    /// Fired rule name.
    pub rule: String,
    /// Dimensions that changed at this step.
    pub changed_dims: Vec<String>,
    /// Number of events emitted at this step.
    pub event_count: usize,
}

/// Structured trace summary returned by [`TraceEngine::summarize`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceSummary {
    /// Requested summary mode.
    pub mode: SummaryMode,
    /// Backing trace format (`"itf"` or `"ktrc"`).
    pub source_kind: String,
    /// Recorded machine name, if known.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub machine: Option<String>,
    /// Total number of steps in the trace.
    pub total_steps: u64,
    /// Declared variable / dimension names.
    pub vars: Vec<String>,
    /// Trace termination summary (`#meta.kayo.end`).
    pub end: Value,
    /// Crash counterexample metadata (`#meta.kayo.crash`), if present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crash_meta: Option<CrashMetaInfo>,
    /// Rule name -> firing count histogram.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rule_histogram: BTreeMap<String, u64>,
    /// Incarnation/crash epochs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub incarnations: Vec<IncarnationEpoch>,
    /// Contiguous typestate phases.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub phases: Vec<PhaseSummary>,
    /// Dimensions that mutated in the trace (or requested window).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub changed_dims: Vec<String>,
    /// Compact per-step digests for [`SummaryMode::Window`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub window_steps: Option<Vec<StepDigest>>,
}

/// Before/after pair for one changed state variable.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValueChange {
    /// Value at the previous step.
    pub before: Value,
    /// Value at the current step.
    pub after: Value,
}

/// Compact state diff between two consecutive steps.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct StepDiff {
    /// Variables present in `after` that were absent in `before`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub added: BTreeMap<String, Value>,
    /// Variables present in `before` that were removed in `after`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub removed: BTreeMap<String, Value>,
    /// Variables whose value changed from `before` to `after`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub changed: BTreeMap<String, ValueChange>,
}

/// Result of [`TraceEngine::inspect_step`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepInspection {
    /// Zero-based global step index.
    pub step: u64,
    /// Incarnation epoch.
    pub incarnation: u64,
    /// Fired rule name.
    pub rule: String,
    /// Rule input arguments.
    pub inputs: Vec<Value>,
    /// Events emitted during this step.
    pub events: Vec<Value>,
    /// Full state variables when `diff_only == false`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state: Option<BTreeMap<String, Value>>,
    /// Compact state diff vs `step - 1` when `diff_only == true`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diff: Option<StepDiff>,
    /// Keys unchanged relative to `step - 1` when `diff_only && include_unchanged_keys`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unchanged_keys: Option<Vec<String>>,
}

/// Search direction for [`TraceEngine::watch`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WatchDirection {
    /// Search backward (`<= from_step`, finding the most recent mutation before/at `from_step`).
    Backward,
    /// Search forward (`> from_step`, finding the next mutation after `from_step`).
    Forward,
}

/// Result of [`TraceEngine::watch`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WatchResult {
    /// Watched dimension path.
    pub dim_path: String,
    /// Starting step.
    pub from_step: u64,
    /// Search direction.
    pub direction: WatchDirection,
    /// Whether a mutation was found.
    pub found: bool,
    /// Step where the mutation occurred.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub match_step: Option<u64>,
    /// Rule that caused the mutation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule: Option<String>,
    /// Incarnation epoch of the mutation step.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub incarnation: Option<u64>,
    /// Value immediately before the mutation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub before_value: Option<Value>,
    /// Value immediately after the mutation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub after_value: Option<Value>,
}

impl WatchResult {
    fn not_found(dim_path: &str, from_step: u64, direction: WatchDirection) -> Self {
        Self {
            dim_path: dim_path.to_owned(),
            from_step,
            direction,
            found: false,
            match_step: None,
            rule: None,
            incarnation: None,
            before_value: None,
            after_value: None,
        }
    }
}

/// Search strategy for [`TraceEngine::bisect`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BisectMode {
    /// O(log N) binary search assuming predicate is monotone (`false* true+`).
    MonotoneBisect,
    /// Linear scan returning the earliest matching step in range.
    FirstMatch,
    /// Reverse linear scan returning the latest matching step in range.
    LastMatch,
}

/// Result of [`TraceEngine::bisect`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BisectResult {
    /// Strategy used.
    pub mode: BisectMode,
    /// Whether any matching step was found.
    pub found: bool,
    /// Inclusive start of searched range.
    pub range_start: u64,
    /// Inclusive end of searched range.
    pub range_end: u64,
    /// Number of predicate evaluations performed.
    pub steps_evaluated: u64,
    /// Step immediately preceding `match_step` (`None` if `match_step == 0` or not found).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub before_step: Option<u64>,
    /// Matching transition step.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub match_step: Option<u64>,
    /// Rule that fired at `match_step`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub match_rule: Option<String>,
    /// Incarnation epoch at `match_step`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub match_incarnation: Option<u64>,
    /// State diff between `before_step` and `match_step`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diff: Option<StepDiff>,
}

/// Action executed inside [`TraceEngine::replay_probe`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ProbeAction {
    /// Invokes input rule `rule` with ITF-encoded `args`.
    Invoke {
        /// Input rule name.
        rule: String,
        /// ITF-encoded arguments.
        args: Vec<Value>,
    },
    /// Runs automatic rules to quiescence (capped by `ReplayProbeOptions::max_steps`).
    Resume,
    /// Runs at most `max_steps` automatic rule steps.
    ResumeSteps {
        /// Maximum automatic steps.
        max_steps: u64,
    },
}

/// Configuration for counterfactual [`TraceEngine::replay_probe`].
#[derive(Debug, Clone, Default)]
pub struct ReplayProbeOptions {
    /// Step index in the trace to fork from (`--fork-at`).
    pub fork_at: u64,
    /// Optional explicit machine name override (takes precedence over trace metadata/refinement).
    pub machine: Option<String>,
    /// Optional ITF-encoded tape overrides (`--override tape=val`).
    pub tape_overrides: BTreeMap<String, Value>,
    /// Optional ITF-encoded typestate override.
    pub state_override: Option<Value>,
    /// Explicit counterfactual actions to run after forking.
    pub actions: Vec<ProbeAction>,
    /// When `true` and `actions` is empty, replays remaining trace inputs from `fork_at + 1..`
    /// (`--guided-by`).
    pub guided_by_remaining_trace: bool,
    /// Maximum counterfactual steps to execute (`0` -> [`DEFAULT_PROBE_MAX_STEPS`]).
    pub max_steps: u64,
    /// Normative call fuel cap (`0` -> `NormativeLimits::DEFAULT_CALL_FUEL`).
    pub max_call_fuel: u64,
    /// Optional host resource [`HostBudgetLimits`] attached via `MachineSession::with_budget`.
    pub host_budget: Option<HostBudgetLimits>,
    /// Invariant predicates checked at every counterfactual step (violations reported if `false`).
    pub check_invariants: Vec<TracePredicate>,
    /// Optional patched v2 [`CoreProgram`] for CAS v1 -> v2 counterfactual spec switching.
    pub patched_core: Option<CoreProgram>,
    /// Optional CAS store root directory for loading the original v1 [`ReplaySpecSnapshot`] or
    /// recorded hook tapes.
    pub cas_store_path: Option<PathBuf>,
    /// Optional explicit Wasm hook cassettes (auto-extracted from trace metadata/CAS when empty).
    pub hook_cassettes: BTreeMap<String, HookCassette>,
    /// Optional explicit per-hook replay cursors at `fork_at` (auto-resolved when empty).
    pub hook_cursors: BTreeMap<String, usize>,
}

/// One step produced by [`TraceEngine::replay_probe`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProbeStep {
    /// Counterfactual step index (`fork_at + offset`).
    pub step: u64,
    /// Fired rule name (or `"kayo::fork"` for the forked initial state).
    pub rule: String,
    /// Rule input arguments.
    pub inputs: Vec<Value>,
    /// Emitted events.
    pub events: Vec<Value>,
    /// Resulting state variables in canonical ADR-015 JSON form.
    pub state: BTreeMap<String, Value>,
}

impl ProbeStep {
    fn from_normalized(n: &NormalizedStep) -> Self {
        Self {
            step: n.step,
            rule: n.rule.clone(),
            inputs: n.inputs.clone(),
            events: n.events.clone(),
            state: n.state_vars.clone(),
        }
    }
}

/// Record of an invariant predicate evaluating to `false` during [`TraceEngine::replay_probe`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InvariantViolation {
    /// Counterfactual step index where the invariant failed.
    pub step: u64,
    /// Index into `ReplayProbeOptions::check_invariants`.
    pub invariant_index: usize,
    /// Rule that produced this state.
    pub rule: String,
}

/// Result of counterfactual [`TraceEngine::replay_probe`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayProbeResult {
    /// Resolved target machine name.
    pub machine: String,
    /// Fork step index.
    pub fork_at: u64,
    /// Bounded counterfactual states starting with the forked state.
    pub steps: Vec<ProbeStep>,
    /// Outcome classification (`"ok"`, `"refused"`, `"incomplete"`, `"step-cap"`,
    /// `"soundness-fault"`).
    pub end_kind: String,
    /// Optional diagnostic detail for non-`"ok"` outcomes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub end_reason: Option<String>,
    /// `true` when host [`Budget`] or fuel was exhausted.
    pub budget_exhausted: bool,
    /// Any invariant violations observed across counterfactual steps.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariant_violations: Vec<InvariantViolation>,
    /// First step index where counterfactual state diverged from the original trace.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diverged_from_trace_at: Option<u64>,
    /// Optional O(|decls|) structural diff when switching specs from a CAS v1 snapshot to v2.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec_diff: Option<DeclDigestDiff>,
}

// ============================================================================
// Typed structured TracePredicate JSON AST (zero ad-hoc string parser!)
// ============================================================================

/// Typed, structured, bounded JSON predicate AST for [`TraceEngine::bisect`] and invariant checks.
///
/// Validated against [`MAX_PREDICATE_NODES`] (64) and [`MAX_PREDICATE_DEPTH`] (8) before
/// evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum TracePredicate {
    /// True iff value at dotted `path` equals `value`.
    Eq {
        /// Dotted state path (e.g. `"x"` or `"kayo::state.tag"`).
        path: String,
        /// Target value (JSON literal or canonical ITF encoding).
        value: Value,
    },
    /// True iff value at dotted `path` does not equal `value`.
    Ne {
        /// Dotted state path.
        path: String,
        /// Comparison value.
        value: Value,
    },
    /// True iff numeric/ordered value at `path` is `< value`.
    Lt {
        /// Dotted state path.
        path: String,
        /// Upper bound.
        value: Value,
    },
    /// True iff numeric/ordered value at `path` is `<= value`.
    Le {
        /// Dotted state path.
        path: String,
        /// Upper bound.
        value: Value,
    },
    /// True iff numeric/ordered value at `path` is `> value`.
    Gt {
        /// Dotted state path.
        path: String,
        /// Lower bound.
        value: Value,
    },
    /// True iff numeric/ordered value at `path` is `>= value`.
    Ge {
        /// Dotted state path.
        path: String,
        /// Lower bound.
        value: Value,
    },
    /// True iff collection/string/map at `path` contains `value`.
    Contains {
        /// Dotted state path.
        path: String,
        /// Element, substring, or map key to search for.
        value: Value,
    },
    /// True iff value at `path` changed relative to `step - 1` (`false` at step 0).
    Changed {
        /// Dotted state path.
        path: String,
    },
    /// True iff the rule fired at this step equals `name`.
    RuleIs {
        /// Rule name.
        name: String,
    },
    /// True iff the step's incarnation epoch equals `id`.
    IncarnationIs {
        /// Zero-based incarnation epoch.
        id: u64,
    },
    /// Logical conjunction of child predicates.
    And {
        /// Child predicates.
        preds: Vec<TracePredicate>,
    },
    /// Logical disjunction of child predicates.
    Or {
        /// Child predicates.
        preds: Vec<TracePredicate>,
    },
    /// Logical negation of child predicate.
    Not {
        /// Negated predicate.
        pred: Box<TracePredicate>,
    },
    /// Fuel-capped Kayo query/function/expression predicate evaluated against a [`CoreProgram`].
    KayoQuery {
        /// Named `query` / `fn` in the specification, or inline boolean expression over tapes.
        expr: String,
        /// Optional call-fuel cap (clamped to [`MAX_QUERY_FUEL`]).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        max_fuel: Option<u64>,
    },
}

impl TracePredicate {
    /// Validates AST size (`<= MAX_PREDICATE_NODES`), nesting depth (`<= MAX_PREDICATE_DEPTH`),
    /// and non-empty fields.
    ///
    /// # Errors
    ///
    /// Returns [`TraceEngineError::InvalidPredicate`] if any bound or structural rule is violated.
    pub fn validate(&self) -> Result<(), TraceEngineError> {
        let mut nodes = 0_usize;
        self.validate_rec(1, &mut nodes)
    }

    fn validate_rec(&self, depth: usize, nodes: &mut usize) -> Result<(), TraceEngineError> {
        if depth > MAX_PREDICATE_DEPTH {
            return Err(TraceEngineError::InvalidPredicate(format!(
                "predicate depth exceeds MAX_PREDICATE_DEPTH ({MAX_PREDICATE_DEPTH})"
            )));
        }
        *nodes += 1;
        if *nodes > MAX_PREDICATE_NODES {
            return Err(TraceEngineError::InvalidPredicate(format!(
                "predicate node count exceeds MAX_PREDICATE_NODES ({MAX_PREDICATE_NODES})"
            )));
        }
        match self {
            Self::Eq { path, .. }
            | Self::Ne { path, .. }
            | Self::Lt { path, .. }
            | Self::Le { path, .. }
            | Self::Gt { path, .. }
            | Self::Ge { path, .. }
            | Self::Contains { path, .. }
            | Self::Changed { path } => {
                if path.is_empty() {
                    return Err(TraceEngineError::InvalidPredicate(
                        "predicate `path` must be non-empty".to_owned(),
                    ));
                }
            }
            Self::RuleIs { name } => {
                if name.is_empty() {
                    return Err(TraceEngineError::InvalidPredicate(
                        "`rule_is.name` must be non-empty".to_owned(),
                    ));
                }
            }
            Self::IncarnationIs { .. } => {}
            Self::And { preds } | Self::Or { preds } => {
                for p in preds {
                    p.validate_rec(depth + 1, nodes)?;
                }
            }
            Self::Not { pred } => {
                pred.validate_rec(depth + 1, nodes)?;
            }
            Self::KayoQuery { expr, .. } => {
                if expr.trim().is_empty() {
                    return Err(TraceEngineError::InvalidPredicate(
                        "`kayo_query.expr` must be non-empty".to_owned(),
                    ));
                }
            }
        }
        Ok(())
    }

    fn uses_changed(&self) -> bool {
        match self {
            Self::Changed { .. } => true,
            Self::And { preds } | Self::Or { preds } => preds.iter().any(Self::uses_changed),
            Self::Not { pred } => pred.uses_changed(),
            _ => false,
        }
    }
}

// ============================================================================
// Predicate & fuel-capped KayoQuery evaluation
// ============================================================================

struct QueryEvalContext<'a> {
    core: Option<&'a CoreProgram>,
    prepared: Option<PreparedProgram<'a>>,
    machine_name: Option<String>,
    compiled_inline: BTreeMap<String, (CoreProgram, Vec<(String, TypeExpr)>)>,
}

impl<'a> QueryEvalContext<'a> {
    fn prepare(core: Option<&'a CoreProgram>, machine_name: Option<&str>) -> Self {
        let prepared = core.map(PreparedProgram::new);
        Self {
            core,
            prepared,
            machine_name: machine_name.map(ToOwned::to_owned),
            compiled_inline: BTreeMap::new(),
        }
    }

    fn eval_query(
        &mut self,
        expr: &str,
        max_fuel: Option<u64>,
        step: &NormalizedStep,
    ) -> Result<bool, TraceEngineError> {
        let core = self.core.ok_or_else(|| {
            TraceEngineError::QueryError(
                "KayoQuery predicate requires a loaded CoreProgram".to_owned(),
            )
        })?;
        let fuel = max_fuel.unwrap_or(DEFAULT_QUERY_FUEL).min(MAX_QUERY_FUEL);
        let limits = NormativeLimits {
            machine_steps: 256,
            call_depth: 64,
            call_fuel: fuel,
        };
        let trimmed = expr.trim();

        // 1. Check declared `query` by exact name.
        if let Some(q) = core.queries.iter().find(|q| q.name == trimmed)
            && let Some(prepared) = &self.prepared
        {
            let params: Vec<(String, TypeExpr)> = q
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect();
            let args = decode_params_from_step(core, &params, step)?;
            let (outcome, _) = prepared.eval_query(&q.name, args, limits);
            return interpret_bool_outcome(&q.name, outcome);
        }

        // 2. Check declared `fn` by exact name.
        if let Some(f) = core.fns.iter().find(|f| f.name == trimmed)
            && let Some(prepared) = &self.prepared
        {
            let params: Vec<(String, TypeExpr)> = f
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect();
            let args = decode_params_from_step(core, &params, step)?;
            let outcome = prepared.eval_fn(&f.name, args, limits);
            return interpret_bool_outcome(&f.name, outcome);
        }

        // 3. Compile inline boolean expression over the target machine's primitive tapes (cached).
        if trimmed.len() > MAX_INLINE_QUERY_EXPR_BYTES {
            return Err(TraceEngineError::QueryError(format!(
                "inline KayoQuery expression length {} exceeds MAX_INLINE_QUERY_EXPR_BYTES ({MAX_INLINE_QUERY_EXPR_BYTES})",
                trimmed.len()
            )));
        }
        if !self.compiled_inline.contains_key(trimmed) {
            let machine = self
                .machine_name
                .as_deref()
                .and_then(|name| {
                    core.machines
                        .iter()
                        .find(|m| m.name == name || m.source_name() == name)
                })
                .or_else(|| (core.machines.len() == 1).then(|| &core.machines[0]))
                .ok_or_else(|| {
                    TraceEngineError::QueryError(format!(
                        "cannot resolve machine tapes for inline KayoQuery `{trimmed}`"
                    ))
                })?;

            let mut params = Vec::new();
            let mut param_src = Vec::new();
            for tape in &machine.tapes {
                if let Some(ty_str) = primitive_type_name(&tape.ty) {
                    params.push((tape.name.clone(), tape.ty.clone()));
                    param_src.push(format!("{}: {ty_str}", tape.name));
                }
            }
            let synth_src = format!(
                "fn __kayo_trace_query({}) -> Bool {{ {trimmed} }}",
                param_src.join(", ")
            );
            let synth_core = super::elaborate_spec(&synth_src).map_err(|e| {
                TraceEngineError::QueryError(format!(
                    "failed to compile inline KayoQuery `{trimmed}`: {e}"
                ))
            })?;
            if synth_core.fns.len() != 1
                || synth_core.fns[0].name != "__kayo_trace_query"
                || !synth_core.machines.is_empty()
                || !synth_core.tests.is_empty()
                || !synth_core.queries.is_empty()
                || !synth_core.structs.is_empty()
                || !synth_core.enums.is_empty()
                || !synth_core.consts.is_empty()
            {
                return Err(TraceEngineError::QueryError(
                    "inline KayoQuery expression attempted top-level declaration injection"
                        .to_owned(),
                ));
            }
            self.compiled_inline
                .insert(trimmed.to_owned(), (synth_core, params));
        }

        let (synth_core, params) = self.compiled_inline.get(trimmed).ok_or_else(|| {
            TraceEngineError::QueryError("compiled inline query missing from cache".to_owned())
        })?;
        let args = decode_params_from_step(synth_core, params, step)?;
        let synth_prepared = PreparedProgram::new(synth_core);
        let outcome = synth_prepared.eval_fn("__kayo_trace_query", args, limits);
        interpret_bool_outcome(trimmed, outcome)
    }
}

fn primitive_type_name(ty: &TypeExpr) -> Option<&'static str> {
    match ty {
        TypeExpr::Bool => Some("Bool"),
        TypeExpr::U8 => Some("U8"),
        TypeExpr::U16 => Some("U16"),
        TypeExpr::U32 => Some("U32"),
        TypeExpr::U64 => Some("U64"),
        TypeExpr::I64 => Some("I64"),
        TypeExpr::Int => Some("Int"),
        TypeExpr::U256 => Some("U256"),
        TypeExpr::F32 => Some("F32"),
        TypeExpr::F64 => Some("F64"),
        TypeExpr::Str => Some("Str"),
        TypeExpr::Bytes => Some("Bytes"),
        _ => None,
    }
}

fn decode_params_from_step(
    core: &CoreProgram,
    params: &[(String, TypeExpr)],
    step: &NormalizedStep,
) -> Result<Vec<Val>, TraceEngineError> {
    let mut args = Vec::with_capacity(params.len());
    for (pname, pty) in params {
        let raw = step.state_vars.get(pname).ok_or_else(|| {
            TraceEngineError::QueryError(format!(
                "query parameter `{pname}` not present in trace step {}",
                step.step
            ))
        })?;
        let val = decode_itf_value(core, pty, raw).map_err(|d| {
            TraceEngineError::QueryError(format!("failed to decode parameter `{pname}`: {d}"))
        })?;
        args.push(val);
    }
    Ok(args)
}

fn interpret_bool_outcome(name: &str, outcome: EvalOutcome) -> Result<bool, TraceEngineError> {
    match outcome {
        EvalOutcome::Finished(Val::Bool(b)) => Ok(b),
        EvalOutcome::Finished(other) => Err(TraceEngineError::QueryError(format!(
            "KayoQuery `{name}` returned non-Bool value {other:?}"
        ))),
        EvalOutcome::Refused(r) => Err(TraceEngineError::QueryError(format!(
            "KayoQuery `{name}` refused: {r}"
        ))),
        EvalOutcome::Incomplete { reason } => Err(TraceEngineError::QueryError(format!(
            "KayoQuery `{name}` exhausted fuel/limits: {reason}"
        ))),
        EvalOutcome::SoundnessFault { reason } => Err(TraceEngineError::QueryError(format!(
            "KayoQuery `{name}` soundness fault: {reason}"
        ))),
    }
}

fn eval_predicate_on_step(
    pred: &TracePredicate,
    cur: &NormalizedStep,
    prior_step: Option<&NormalizedStep>,
    query_ctx: &mut QueryEvalContext<'_>,
) -> Result<bool, TraceEngineError> {
    Ok(match pred {
        TracePredicate::Eq { path, value } => resolve_itf_state_path(&cur.state_vars, path)
            .is_some_and(|v| values_equal(v, value)),
        TracePredicate::Ne { path, value } => resolve_itf_state_path(&cur.state_vars, path)
            .is_none_or(|v| !values_equal(v, value)),
        TracePredicate::Lt { path, value } => resolve_itf_state_path(&cur.state_vars, path)
            .and_then(|v| compare_values(v, value))
            .is_some_and(std::cmp::Ordering::is_lt),
        TracePredicate::Le { path, value } => resolve_itf_state_path(&cur.state_vars, path)
            .and_then(|v| compare_values(v, value))
            .is_some_and(std::cmp::Ordering::is_le),
        TracePredicate::Gt { path, value } => resolve_itf_state_path(&cur.state_vars, path)
            .and_then(|v| compare_values(v, value))
            .is_some_and(std::cmp::Ordering::is_gt),
        TracePredicate::Ge { path, value } => resolve_itf_state_path(&cur.state_vars, path)
            .and_then(|v| compare_values(v, value))
            .is_some_and(std::cmp::Ordering::is_ge),
        TracePredicate::Contains { path, value } => resolve_itf_state_path(&cur.state_vars, path)
            .is_some_and(|container| value_contains(container, value)),
        TracePredicate::Changed { path } => match prior_step {
            None => false,
            Some(p) => {
                resolve_itf_state_path(&p.state_vars, path)
                    != resolve_itf_state_path(&cur.state_vars, path)
            }
        },
        TracePredicate::RuleIs { name } => cur.rule == *name,
        TracePredicate::IncarnationIs { id } => cur.incarnation == *id,
        TracePredicate::And { preds } => {
            for p in preds {
                if !eval_predicate_on_step(p, cur, prior_step, query_ctx)? {
                    return Ok(false);
                }
            }
            true
        }
        TracePredicate::Or { preds } => {
            for p in preds {
                if eval_predicate_on_step(p, cur, prior_step, query_ctx)? {
                    return Ok(true);
                }
            }
            false
        }
        TracePredicate::Not { pred } => {
            !eval_predicate_on_step(pred, cur, prior_step, query_ctx)?
        }
        TracePredicate::KayoQuery { expr, max_fuel } => {
            query_ctx.eval_query(expr, *max_fuel, cur)?
        }
    })
}

fn step_itf_segment<'a>(current: &'a Value, seg: &str) -> Option<&'a Value> {
    match current {
        Value::Object(map) => {
            if let Some(v) = map.get(seg) {
                return Some(v);
            }
            if let Some(Value::Array(pairs)) = map.get("#map") {
                for pair in pairs {
                    if let Some([k, v]) = pair.as_array().map(Vec::as_slice) {
                        let matched = match k {
                            Value::String(s) => s == seg,
                            Value::Bool(b) => seg == if *b { "true" } else { "false" },
                            Value::Number(n) => {
                                n.as_i64()
                                    .is_some_and(|i| seg.parse::<i64>().ok() == Some(i))
                                    || n.as_u64()
                                        .is_some_and(|u| seg.parse::<u64>().ok() == Some(u))
                            }
                            Value::Object(obj) => {
                                obj.get("#bigint").and_then(Value::as_str) == Some(seg)
                            }
                            _ => false,
                        };
                        if matched {
                            return Some(v);
                        }
                    }
                }
            }
            if let Some(inner) = map.get("value") {
                return step_itf_segment(inner, seg);
            }
            None
        }
        Value::Array(arr) => {
            let idx: usize = seg.parse().ok()?;
            arr.get(idx)
        }
        _ => None,
    }
}

/// Resolves a dimension path against a normalized ITF state-variable map.
///
/// Supports exact keys (such as `"kayo::state"`), dotted field paths, ADR-015 `#map` key lookup,
/// array indices, and tagged enum `"value"` unwrapping.
#[must_use]
pub fn resolve_itf_state_path<'a>(
    state_vars: &'a BTreeMap<String, Value>,
    path: &str,
) -> Option<&'a Value> {
    if let Some(exact) = state_vars.get(path) {
        return Some(exact);
    }
    let (root, rest) = if let Some(after) = path.strip_prefix("kayo::state.") {
        (STATE_VAR, after)
    } else {
        path.split_once('.')?
    };
    let mut current = state_vars.get(root)?;
    for seg in rest.split('.') {
        current = step_itf_segment(current, seg)?;
    }
    Some(current)
}

fn extract_itf_incarnation_step(raw: &Value) -> (u64, Vec<Value>) {
    raw.as_object()
        .map_or((0_u64, Vec::new()), |obj| {
            let inc = obj
                .get(INCARNATION_VAR)
                .map_or(0, parse_incarnation_value);
            let rule = obj.get(RULE_VAR).and_then(Value::as_str).unwrap_or("");
            let faults = if rule == "kayo::crash" {
                obj.get(INPUTS_VAR)
                    .and_then(Value::as_array)
                    .cloned()
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            (inc, faults)
        })
}

fn push_incarnation_step(
    epochs: &mut Vec<IncarnationEpoch>,
    step: u64,
    incarnation: u64,
    crash_faults: Vec<Value>,
) {
    match epochs.last_mut() {
        Some(last) if last.incarnation == incarnation => {
            last.end_step = step;
            last.step_count += 1;
        }
        _ => {
            epochs.push(IncarnationEpoch {
                incarnation,
                start_step: step,
                end_step: step,
                step_count: 1,
                crash_faults,
            });
        }
    }
}

fn wire_state_tag(state: &WireVal) -> &str {
    match state {
        WireVal::Ctor { variant, .. } | WireVal::CtorStruct { variant, .. } => variant.as_str(),
        _ => "stateless",
    }
}

fn is_itf_meta_var(k: &str) -> bool {
    matches!(
        k,
        "#meta" | RULE_VAR | INPUTS_VAR | EVENTS_VAR | INCARNATION_VAR
    )
}

fn diff_itf_state_keys(
    prev: &Map<String, Value>,
    cur: &Map<String, Value>,
    mut on_changed: impl FnMut(&str),
) {
    for (k, v_prev) in prev {
        if is_itf_meta_var(k) {
            continue;
        }
        if cur.get(k) != Some(v_prev) {
            on_changed(k);
        }
    }
    for k in cur.keys() {
        if is_itf_meta_var(k) {
            continue;
        }
        if !prev.contains_key(k) {
            on_changed(k);
        }
    }
}

fn decode_ktrc_dim_path(
    entry: &WireStepEntry,
    root_dim: &str,
    dim_path: &str,
) -> Result<Option<Value>, TraceEngineError> {
    let root_val = if root_dim == STATE_VAR {
        if entry.state == WireVal::Unit {
            None
        } else {
            Some(itf_value(&entry.state.clone().into_val()?))
        }
    } else {
        match entry.tapes.get(root_dim) {
            Some(wv) => Some(itf_value(&wv.clone().into_val()?)),
            None => None,
        }
    };
    let Some(root_json) = root_val else {
        return Ok(None);
    };
    if dim_path == root_dim {
        return Ok(Some(root_json));
    }
    let Some(rest) = dim_path
        .strip_prefix(root_dim)
        .and_then(|s| s.strip_prefix('.'))
    else {
        return Ok(None);
    };
    let mut cur = &root_json;
    for seg in rest.split('.') {
        let Some(next) = step_itf_segment(cur, seg) else {
            return Ok(None);
        };
        cur = next;
    }
    Ok(Some(cur.clone()))
}

fn as_kayo_int(v: &Value) -> Option<KayoInt> {
    match v {
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Some(KayoInt::from(i))
            } else {
                n.as_u64().map(KayoInt::from)
            }
        }
        Value::Object(map) if map.len() == 1 => {
            map.get("#bigint")
                .and_then(Value::as_str)
                .and_then(KayoInt::from_signed_decimal)
        }
        _ => None,
    }
}

fn values_equal(a: &Value, b: &Value) -> bool {
    if a == b {
        return true;
    }
    if let (Some(ia), Some(ib)) = (as_kayo_int(a), as_kayo_int(b)) {
        return ia == ib;
    }
    false
}

fn compare_values(a: &Value, b: &Value) -> Option<std::cmp::Ordering> {
    if let (Some(ia), Some(ib)) = (as_kayo_int(a), as_kayo_int(b)) {
        return Some(ia.cmp(&ib));
    }
    match (a, b) {
        (Value::String(sa), Value::String(sb)) => Some(sa.cmp(sb)),
        (Value::Bool(ba), Value::Bool(bb)) => Some(ba.cmp(bb)),
        _ => None,
    }
}

fn value_contains(container: &Value, needle: &Value) -> bool {
    match container {
        Value::String(hay) => needle.as_str().is_some_and(|n| hay.contains(n)),
        Value::Array(items) => items.iter().any(|item| values_equal(item, needle)),
        Value::Object(map) => {
            if let Some(Value::Array(set_items)) = map.get("#set") {
                return set_items.iter().any(|item| values_equal(item, needle));
            }
            if let Some(Value::Array(pairs)) = map.get("#map") {
                return pairs.iter().any(|pair| {
                    pair.as_array()
                        .and_then(|p| p.first())
                        .is_some_and(|k| values_equal(k, needle))
                });
            }
            needle.as_str().is_some_and(|k| map.contains_key(k))
        }
        _ => false,
    }
}

fn compute_state_diff(
    before: &BTreeMap<String, Value>,
    after: &BTreeMap<String, Value>,
) -> StepDiff {
    let mut added = BTreeMap::new();
    let mut removed = BTreeMap::new();
    let mut changed = BTreeMap::new();

    for (k, v_before) in before {
        match after.get(k) {
            None => {
                removed.insert(k.clone(), v_before.clone());
            }
            Some(v_after) if v_after != v_before => {
                changed.insert(
                    k.clone(),
                    ValueChange {
                        before: v_before.clone(),
                        after: v_after.clone(),
                    },
                );
            }
            Some(_) => {}
        }
    }
    for (k, v_after) in after {
        if !before.contains_key(k) {
            added.insert(k.clone(), v_after.clone());
        }
    }
    StepDiff {
        added,
        removed,
        changed,
    }
}

fn extract_crash_meta(meta: &Value) -> Option<CrashMetaInfo> {
    let crash = meta.get("kayo")?.get("crash")?.as_object()?;
    Some(CrashMetaInfo {
        entry: crash.get("entry").and_then(Value::as_str).map(ToOwned::to_owned),
        spec_world1_digest: crash
            .get("spec_world1_digest")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
        refinement: crash
            .get("refinement")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
        depth: crash.get("depth").and_then(Value::as_u64),
        diagnosis: crash
            .get("diagnosis")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
        mismatch: crash
            .get("mismatch")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
    })
}

fn extract_refinement_meta(meta: &Value) -> Option<WireRefinementMeta> {
    let ref_obj = meta.get("kayo")?.get("refinement")?.as_object()?;
    let name = ref_obj
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_owned();
    let verdict = ref_obj
        .get("verdict")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_owned();
    let step = ref_obj.get("step").and_then(Value::as_u64).unwrap_or(0);
    let mismatched_field = ref_obj
        .get("mismatched_field")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_owned();
    let resume_steps: Vec<Option<u64>> = ref_obj
        .get("resume_steps")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().map(Value::as_u64).collect())
        .unwrap_or_default();
    let spec_machine = ref_obj
        .get("spec_machine")
        .and_then(Value::as_str)
        .map(ToOwned::to_owned);
    let map_fn = ref_obj
        .get("map_fn")
        .and_then(Value::as_str)
        .map(ToOwned::to_owned);
    let lockstep: Vec<LockstepEntry> = ref_obj
        .get("lockstep")
        .cloned()
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    let last_good_spec_states: Vec<SpecStateSnapshot> = ref_obj
        .get("last_good_spec_states")
        .cloned()
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    let dead_spec_candidates_json: Vec<Value> = ref_obj
        .get("dead_spec_candidates")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    Some(WireRefinementMeta {
        name,
        verdict,
        step,
        mismatched_field,
        resume_steps,
        spec_machine,
        map_fn,
        lockstep,
        last_good_spec_states,
        dead_spec_candidates_json,
    })
}

fn parse_incarnation_value(val: &Value) -> u64 {
    if let Some(n) = val.as_u64() {
        return n;
    }
    if let Some(s) = val.get("#bigint").and_then(Value::as_str)
        && let Ok(n) = s.parse::<u64>()
    {
        return n;
    }
    0
}

fn normalize_itf_state(step: u64, raw: &Value) -> NormalizedStep {
    let Some(obj) = raw.as_object() else {
        return NormalizedStep {
            step,
            incarnation: 0,
            rule: String::new(),
            inputs: Vec::new(),
            events: Vec::new(),
            state_vars: BTreeMap::new(),
        };
    };

    let rule = obj
        .get(RULE_VAR)
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_owned();
    let incarnation = obj
        .get(INCARNATION_VAR)
        .map_or(0, parse_incarnation_value);
    let inputs = obj
        .get(INPUTS_VAR)
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let events = obj
        .get(EVENTS_VAR)
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();

    let mut state_vars = BTreeMap::new();
    for (k, v) in obj {
        if matches!(
            k.as_str(),
            "#meta" | RULE_VAR | INPUTS_VAR | EVENTS_VAR | INCARNATION_VAR
        ) {
            continue;
        }
        state_vars.insert(k.clone(), v.clone());
    }
    NormalizedStep {
        step,
        incarnation,
        rule,
        inputs,
        events,
        state_vars,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::{MachineTraceRecorder, TraceAction};
    use crate::lang::core_ir::IntWidth;
    use crate::lang::elaborate_spec;
    use crate::lang::itf_export::{
        CrashIncarnationInput, CrashItfMeta, export_crash_trace_to_itf_json,
    };
    use crate::lang::itf_replay::{ReplayAction, ReplayItfMeta, export_replay_itf_json};
    use crate::lang::kayotrc::{KayotrcWriteInput, write_kayotrc_bytes};

    const SPEC_COUNTER: &str = "
        machine Counter {
            tapes { x: U64, flag: Bool, }
            states { Idle, Active, }
            rule start(): Idle -> Active { x: v => v + 1, flag: _ => false, }
            rule bump(k: U64): Active -> Active {
                x: v => v + k,
                flag: f => if v + k >= 10 { true } else { f },
            }
            rule stop(): Active -> Idle { x: v => v, flag: f => f, }
        }
    ";

    fn u64v(n: i128) -> Val {
        Val::Int(IntWidth::U64, n)
    }

    fn build_counter_trace() -> (CoreProgram, MachineTraceRecorder, ReplayItfMeta, Value) {
        let core = elaborate_spec(SPEC_COUNTER).expect("spec");
        let init_tapes = BTreeMap::from([
            ("x".to_owned(), u64v(0)),
            ("flag".to_owned(), Val::Bool(false)),
        ]);
        let actions = vec![
            ReplayAction::invoke("start", vec![]),
            ReplayAction::invoke("bump", vec![u64v(4)]),
            ReplayAction::invoke("bump", vec![u64v(6)]),
            ReplayAction::invoke("bump", vec![u64v(5)]),
            ReplayAction::invoke("stop", vec![]),
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorder = MachineTraceRecorder::record(
            &core,
            "Counter",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Counter",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorder, &meta);
        (core, recorder, meta, itf)
    }

    #[test]
    fn utf8_safe_truncation_never_splits_multibyte_chars() {
        let text = "a🦀b🚀c"; // 1 + 4 + 1 + 4 + 1 = 11 bytes
        for cap in 0..=12 {
            let (out, truncated) = truncate_utf8_bytes(text, cap);
            assert!(out.len() <= cap);
            assert!(std::str::from_utf8(out.as_bytes()).is_ok());
            assert_eq!(truncated, cap < text.len());
        }
        assert_eq!(truncate_utf8_bytes(text, 4).0, "a");
        assert_eq!(truncate_utf8_bytes(text, 5).0, "a🦀");

        let rendered = render_bounded_json(&json!({ "msg": text }), 12).expect("bounded json");
        assert!(rendered.truncated);
        assert!(rendered.data.len() <= 12);
    }

    #[test]
    fn summarize_inspect_watch_and_bisect_across_itf_indexed_itf_and_ktrc() {
        let (core, recorder, meta, itf) = build_counter_trace();

        // Write both a .itf.json (forced through streaming byte-offset indexer!) and a .ktrc file.
        let tmp = tempfile::tempdir().expect("temp");
        let itf_path = tmp.path().join("trace.itf.json");
        std::fs::write(&itf_path, serde_json::to_string(&itf).expect("json")).expect("write itf");
        let ktrc_bytes =
            write_kayotrc_bytes(&KayotrcWriteInput::from_recorder_and_meta(&recorder, &meta))
                .expect("write ktrc");

        let mut engines = vec![
            TraceEngine::from_itf_json(itf).expect("itf mem"),
            TraceEngine::open_with_itf_threshold(&itf_path, 1).expect("itf indexed"),
            TraceEngine::from_ktrc_bytes(ktrc_bytes).expect("ktrc"),
        ];
        assert!(engines[1].is_stream_indexed_itf());

        for engine in &mut engines {
            assert_eq!(engine.total_steps(), 6);

            // Summarize: all 5 modes.
            let overview = engine.summarize(SummaryMode::Overview).expect("overview");
            assert_eq!(overview.total_steps, 6);
            assert_eq!(overview.rule_histogram.get("bump"), Some(&3));
            assert_eq!(overview.phases.len(), 3); // Idle -> Active -> Idle

            let rules = engine.summarize(SummaryMode::Rules).expect("rules");
            assert_eq!(rules.rule_histogram.get("start"), Some(&1));

            let phases = engine.summarize(SummaryMode::Phases).expect("phases");
            assert_eq!(phases.phases[0].state_tag, "Idle");
            assert_eq!(phases.phases[1].state_tag, "Active");
            assert_eq!(phases.phases[2].state_tag, "Idle");

            let inc = engine.summarize(SummaryMode::Incarnations).expect("inc");
            assert_eq!(inc.incarnations.len(), 1);

            let win = engine
                .summarize(SummaryMode::Window { start: 1, end: 3 })
                .expect("window");
            assert_eq!(win.window_steps.as_ref().map(Vec::len), Some(3));

            // inspect_step: full vs diff_only + unchanged_keys.
            let full = engine.inspect_step(2, false, false).expect("full");
            assert!(full.state.is_some());
            assert!(full.diff.is_none());

            let diff = engine.inspect_step(2, true, true).expect("diff");
            let d = diff.diff.as_ref().expect("diff present");
            assert!(d.changed.contains_key("x"));
            assert!(!d.changed.contains_key("flag"));
            let unchanged = diff.unchanged_keys.as_ref().expect("unchanged");
            assert!(unchanged.contains(&"flag".to_owned()));
            assert!(unchanged.contains(&"kayo::state".to_owned()));

            // watch: Backward (both strictly after and AT the exact mutation step!) and Forward.
            let wb = engine
                .watch("flag", 5, WatchDirection::Backward)
                .expect("watch back");
            assert!(wb.found);
            assert_eq!(wb.match_step, Some(3)); // x reached 11 at step 3!
            assert_eq!(wb.before_value, Some(json!(false)));
            assert_eq!(wb.after_value, Some(json!(true)));

            let wb_exact = engine
                .watch("flag", 3, WatchDirection::Backward)
                .expect("watch back at exact step");
            assert!(wb_exact.found);
            assert_eq!(wb_exact.match_step, Some(3));
            assert_eq!(wb_exact.before_value, Some(json!(false)));
            assert_eq!(wb_exact.after_value, Some(json!(true)));

            let wf = engine
                .watch("flag", 0, WatchDirection::Forward)
                .expect("watch fwd");
            assert!(wf.found);
            assert_eq!(wf.match_step, Some(3));

            // bisect: MonotoneBisect, FirstMatch, LastMatch.
            let pred_flag = TracePredicate::Eq {
                path: "flag".to_owned(),
                value: json!(true),
            };
            let mono = engine
                .bisect(BisectMode::MonotoneBisect, &pred_flag, None)
                .expect("monotone bisect");
            assert!(mono.found);
            assert_eq!(mono.before_step, Some(2));
            assert_eq!(mono.match_step, Some(3));
            assert!(mono.diff.as_ref().expect("diff").changed.contains_key("flag"));

            let pred_bump = TracePredicate::RuleIs {
                name: "bump".to_owned(),
            };
            let first = engine
                .bisect(BisectMode::FirstMatch, &pred_bump, None)
                .expect("first match");
            assert_eq!(first.match_step, Some(2));

            let last = engine
                .bisect(BisectMode::LastMatch, &pred_bump, None)
                .expect("last match");
            assert_eq!(last.match_step, Some(4));

            // Fuel-capped KayoQuery predicate!
            let kq = TracePredicate::KayoQuery {
                expr: "x >= 10 && flag".to_owned(),
                max_fuel: Some(500),
            };
            let q_res = engine
                .bisect_with_program(BisectMode::MonotoneBisect, &kq, None, Some(&core))
                .expect("kayo query bisect");
            assert_eq!(q_res.match_step, Some(3));
        }
    }

    #[test]
    fn predicate_ast_rejects_excessive_nodes_and_depth_and_deserializes_json() {
        // Valid tagged JSON AST roundtrip.
        let raw_json = json!({
            "op": "and",
            "preds": [
                { "op": "ge", "path": "x", "value": 10 },
                { "op": "not", "pred": { "op": "rule_is", "name": "kayo::init" } }
            ]
        });
        let parsed: TracePredicate = serde_json::from_value(raw_json).expect("deserialize");
        parsed.validate().expect("valid ast");

        // Reject > MAX_PREDICATE_DEPTH (8).
        let mut deep = TracePredicate::RuleIs {
            name: "a".to_owned(),
        };
        for _ in 0..MAX_PREDICATE_DEPTH {
            deep = TracePredicate::Not {
                pred: Box::new(deep),
            };
        }
        assert!(matches!(
            deep.validate(),
            Err(TraceEngineError::InvalidPredicate(_))
        ));

        // Reject > MAX_PREDICATE_NODES (64).
        let wide = TracePredicate::And {
            preds: (0..MAX_PREDICATE_NODES)
                .map(|_| TracePredicate::RuleIs {
                    name: "a".to_owned(),
                })
                .collect(),
        };
        assert!(matches!(
            wide.validate(),
            Err(TraceEngineError::InvalidPredicate(_))
        ));
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end replay_probe integration test")]
    fn replay_probe_supports_fork_override_guided_schema_fail_closed_and_budget() {
        let (core, _, _, itf) = build_counter_trace();
        let mut engine = TraceEngine::from_itf_json(itf).expect("engine");

        // Fork at step 1 (x=1, Active), override x=8, and run guided by remaining trace!
        // Original trace bumped x by 4 at step 2 -> x=5 (flag=false).
        // With override x=8 -> step 2 becomes x=12 (flag=true)!
        let probe = engine
            .replay_probe(
                &core,
                &ReplayProbeOptions {
                    fork_at: 1,
                    tape_overrides: BTreeMap::from([("x".to_owned(), json!({ "#bigint": "8" }))]),
                    guided_by_remaining_trace: true,
                    check_invariants: vec![TracePredicate::Lt {
                        path: "x".to_owned(),
                        value: json!(15),
                    }],
                    ..ReplayProbeOptions::default()
                },
                None,
            )
            .expect("replay probe");
        assert_eq!(probe.machine, "Counter");
        assert_eq!(probe.end_kind, "ok");
        assert_eq!(probe.diverged_from_trace_at, Some(2));
        // Step index 2 in probe is x = 8 + 4 = 12, flag = true.
        assert_eq!(probe.steps[1].state["x"], json!({ "#bigint": "12" }));
        assert_eq!(probe.steps[1].state["flag"], json!(true));
        // Step index 3 is x = 12 + 6 = 18 >= 15 -> invariant violation!
        assert!(!probe.invariant_violations.is_empty());
        assert_eq!(probe.invariant_violations[0].step, 3);

        // Fail closed on SchemaIncompatible (unknown override tape).
        let bad_ov = engine
            .replay_probe(
                &core,
                &ReplayProbeOptions {
                    fork_at: 1,
                    tape_overrides: BTreeMap::from([("nope".to_owned(), json!(1))]),
                    ..ReplayProbeOptions::default()
                },
                None,
            )
            .expect_err("unknown tape rejected");
        assert!(
            matches!(bad_ov, TraceEngineError::SchemaIncompatible(_)),
            "{bad_ov:?}"
        );

        // Fail closed on SchemaIncompatible when switching to a patched spec with a renamed tape.
        let incompatible_spec = "
            machine Counter {
                tapes { renamed_x: U64, flag: Bool, }
                states { Idle, Active, }
                rule start(): Idle -> Active { renamed_x: v => v + 1, flag: _ => false, }
            }
        ";
        let incompatible_core = elaborate_spec(incompatible_spec).expect("incompat spec");
        let bad_schema = engine
            .replay_probe(
                &core,
                &ReplayProbeOptions {
                    fork_at: 1,
                    patched_core: Some(incompatible_core),
                    ..ReplayProbeOptions::default()
                },
                None,
            )
            .expect_err("incompatible schema rejected");
        assert!(
            matches!(bad_schema, TraceEngineError::SchemaIncompatible(_)),
            "{bad_schema:?}"
        );

        // Enforce host Budget cap during replay_probe.
        let spin_spec = "
            partial fn burn(n: Int) -> Int {
                if n <= 0 { 0 } else { burn(n - 1) }
            }
            machine Spinner {
                tapes { n: Int, }
                rule spin(k: Int) { n: _ => burn(k), }
            }
        ";
        let spin_core = elaborate_spec(spin_spec).expect("spin spec");
        let spin_rec = MachineTraceRecorder::record(
            &spin_core,
            "Spinner",
            BTreeMap::from([("n".to_owned(), Val::Z(0.into()))]),
            &[],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let spin_meta = ReplayItfMeta::from_run(
            &spin_core,
            "Spinner",
            BTreeMap::from([("n".to_owned(), Val::Z(0.into()))]),
            None,
            NormativeLimits::DEFAULT,
            Vec::new(),
            BTreeMap::new(),
        )
        .expect("spin meta");
        let mut spin_engine =
            TraceEngine::from_itf_json(export_replay_itf_json(&spin_rec, &spin_meta))
                .expect("spin engine");
        let budgeted = spin_engine
            .replay_probe(
                &spin_core,
                &ReplayProbeOptions {
                    fork_at: 0,
                    actions: vec![ProbeAction::Invoke {
                        rule: "spin".to_owned(),
                        args: vec![json!({ "#bigint": "1000" })],
                    }],
                    host_budget: Some(HostBudgetLimits {
                        work_steps: 5,
                        ..HostBudgetLimits::default()
                    }),
                    ..ReplayProbeOptions::default()
                },
                None,
            )
            .expect("budgeted probe");
        assert_eq!(budgeted.end_kind, "incomplete");
        assert!(budgeted.budget_exhausted);
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "crash refinement resolution and CAS v1->v2 switch test")]
    fn replay_probe_resolves_machine_from_crash_itf_refinement_and_cas_v1_v2_switch() {
        let spec = "
            abi DiskApi { rule write(v: U8); }
            machine ImplDisk : DiskApi {
                tapes { disk: U8, }
                rule write(v: U8) { disk: _ => v, }
            }
            machine SpecDisk : DiskApi {
                tapes { disk: U8, }
                rule write(v: U8) { disk: _ => v, }
            }
            refinement DiskRefinesSpec : ImplDisk => SpecDisk {
                observes = { write };
            }
        ";
        let core = elaborate_spec(spec).expect("crash spec");
        let inc0 = MachineTraceRecorder::record(
            &core,
            "ImplDisk",
            BTreeMap::from([("disk".to_owned(), Val::Int(IntWidth::U8, 0))]),
            &[TraceAction::Invoke {
                rule: "write",
                args: vec![Val::Int(IntWidth::U8, 7)],
            }],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let inc1 = MachineTraceRecorder::record(
            &core,
            "ImplDisk",
            BTreeMap::from([("disk".to_owned(), Val::Int(IntWidth::U8, 0))]),
            &[TraceAction::Invoke {
                rule: "write",
                args: vec![Val::Int(IntWidth::U8, 9)],
            }],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let faults = [("disk".to_owned(), Val::Int(IntWidth::U8, 0))];
        let crash_itf = export_crash_trace_to_itf_json(
            &[
                CrashIncarnationInput {
                    incarnation: 0,
                    crash_faults: &[],
                    trace: &inc0,
                },
                CrashIncarnationInput {
                    incarnation: 1,
                    crash_faults: &faults,
                    trace: &inc1,
                },
            ],
            &CrashItfMeta {
                entry: "disk.kayo",
                spec_world1_digest: &core.semantic_digest,
                refinement: "DiskRefinesSpec",
                depth: 1,
                diagnosis: "lost-write",
                observed_mismatch: "disk reverted to 0",
            },
        );

        let mut engine = TraceEngine::from_itf_json(crash_itf).expect("crash engine");
        assert_eq!(engine.incarnations().len(), 2);
        assert_eq!(
            engine.crash_meta().and_then(|c| c.refinement.as_deref()),
            Some("DiskRefinesSpec")
        );

        // No `#meta.kayo.replay.machine` and no explicit `opts.machine`: must resolve via
        // `#meta.kayo.crash.refinement` -> `DiskRefinesSpec.impl_ty` = `ImplDisk`!
        let probe = engine
            .replay_probe(
                &core,
                &ReplayProbeOptions {
                    fork_at: 2, // crash boundary state
                    actions: vec![ProbeAction::Invoke {
                        rule: "write".to_owned(),
                        args: vec![json!({ "#bigint": "42" })],
                    }],
                    ..ReplayProbeOptions::default()
                },
                None,
            )
            .expect("probe crash itf");
        assert_eq!(probe.machine, "ImplDisk");
        assert_eq!(probe.steps[1].state["disk"], json!({ "#bigint": "42" }));

        // Also verify CAS v1 -> v2 spec switching with structural diff.
        let v1_src = "machine D { tapes { x: U8, } rule step() { x: v => v + 1, } }";
        let v2_src = "machine D { tapes { x: U8, } rule step() { x: v => v + 5, } }";
        let v1_core = elaborate_spec(v1_src).expect("v1");
        let v2_core = elaborate_spec(v2_src).expect("v2");
        let cas_dir = tempfile::tempdir().expect("cas");
        let store = CasStore::open(cas_dir.path()).expect("cas open");
        let snap = ReplaySpecSnapshot::from_source("d.kayo", v1_src, &v1_core, "D").expect("snap");
        let snap_digest = snap.store_in_cas(&store).expect("store");
        let v1_rec = MachineTraceRecorder::record(
            &v1_core,
            "D",
            BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 0))]),
            &[TraceAction::Invoke {
                rule: "step",
                args: vec![],
            }],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let v1_meta = ReplayItfMeta::from_run(
            &v1_core,
            "D",
            BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 0))]),
            None,
            NormativeLimits::DEFAULT,
            vec![ReplayAction::invoke("step", vec![])],
            BTreeMap::new(),
        )
        .expect("v1 meta")
        .with_spec_snapshot_digest(snap_digest.to_string());
        let mut v1_engine =
            TraceEngine::from_itf_json(export_replay_itf_json(&v1_rec, &v1_meta)).expect("eng");
        let switched = v1_engine
            .replay_probe(
                &v1_core,
                &ReplayProbeOptions {
                    fork_at: 0,
                    guided_by_remaining_trace: true,
                    patched_core: Some(v2_core),
                    cas_store_path: Some(cas_dir.path().to_path_buf()),
                    ..ReplayProbeOptions::default()
                },
                None,
            )
            .expect("v1->v2 switch");
        assert_eq!(switched.steps[1].state["x"], json!({ "#bigint": "5" }));
        assert_eq!(switched.diverged_from_trace_at, Some(1));
        assert!(
            switched
                .spec_diff
                .as_ref()
                .is_some_and(|d| d.changed.contains(&"machine::D".to_owned()))
        );
    }

    #[test]
    fn indexed_itf_rejects_missing_states_and_inline_query_rejects_breakout_and_oversize() {
        // [MEDIUM-2] IndexedItfFile must reject missing `"states"` key.
        let tmp = tempfile::tempdir().expect("temp");
        let missing_states_path = tmp.path().join("no_states.itf.json");
        std::fs::write(
            &missing_states_path,
            r##"{"#meta":{"format":"ITF"},"vars":["x"]}"##,
        )
        .expect("write");
        let err = TraceEngine::open_with_itf_threshold(&missing_states_path, 1)
            .expect_err("must reject missing states");
        assert!(matches!(err, TraceEngineError::Malformed(_)), "{err:?}");

        // [MEDIUM-3] Inline KayoQuery rejects syntactic breakout and >4096-byte expr.
        let (core, _, _, itf) = build_counter_trace();
        let mut engine = TraceEngine::from_itf_json(itf).expect("engine");
        let breakout = TracePredicate::KayoQuery {
            expr: "true } fn evil() -> Bool { true".to_owned(),
            max_fuel: Some(500),
        };
        let err_breakout = engine
            .bisect_with_program(BisectMode::FirstMatch, &breakout, None, Some(&core))
            .expect_err("must reject top-level declaration injection");
        assert!(
            matches!(err_breakout, TraceEngineError::QueryError(_)),
            "{err_breakout:?}"
        );

        let oversized = TracePredicate::KayoQuery {
            expr: "true && ".repeat(600) + "true",
            max_fuel: Some(500),
        };
        let err_big = engine
            .bisect_with_program(BisectMode::FirstMatch, &oversized, None, Some(&core))
            .expect_err("must reject oversized expr");
        assert!(
            matches!(err_big, TraceEngineError::QueryError(_)),
            "{err_big:?}"
        );
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn replay_probe_restores_wasm_hook_cassette_at_exact_fork_cursor() {
        use kayo_hooks::tape::CallOutcome;
        use kayo_hooks::{ComponentVal, GuestPoolConfig, TapeMode, WasmHookRuntime};

        let spec = "
            effect Sensor {
                fn read(n: Int) -> Int;
                law idempotent: forall n: Int. Sensor::read(n) == Sensor::read(n);
            }
            machine Reader [Sensor] {
                tapes { last: Int, }
                rule sample(k: Int) { last: _ => Sensor::read(k), }
            }
        ";
        let custom = [1_u8, b'v', b'1'];
        let sections: [(u8, &[u8]); 8] = [
            (1, &[2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7e]),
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
                    2, 15, 1, 1, 0x7f, 0x23, 0, 0x22, 1, 0x20, 0, 0x6a, 0x24, 0, 0x20, 1, 0x0b,
                    31, 0, 0x20, 0, 0x41, 1, 0x46, 0x04, 0x40, 0x00, 0x0b, 0x20, 0, 0x41, 2,
                    0x46, 0x04, 0x40, 0x03, 0x40, 0x0c, 0, 0x0b, 0x0b, 0x42, 0x89, 0x80, 0x80,
                    0x80, 0x80, 0x08, 0x0b,
                ],
            ),
            (11, &[1, 0, 0x41, 0xc0, 0, 0x0b, 9, 1, 1, 1, 2, 0, 0, 0, b'4', b'2']),
            (0, &custom),
        ];
        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        for (id, body) in sections {
            wasm.push(id);
            wasm.push(u8::try_from(body.len()).expect("short section"));
            wasm.extend(body);
        }

        let core = elaborate_spec(spec).expect("spec");
        let rt = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("wasm runtime")
            .with_tape_mode(TapeMode::FullCassette);
        let hooks: WasmHooks = BTreeMap::from([("Sensor".to_owned(), Arc::new(rt))]);
        let init_tapes = BTreeMap::from([("last".to_owned(), Val::Z(0.into()))]);
        let actions = vec![
            ReplayAction::invoke("sample", vec![Val::Z(1.into())]),
            ReplayAction::invoke("sample", vec![Val::Z(2.into())]),
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &core,
            "Reader",
            init_tapes.clone(),
            &trace_actions,
            &hooks,
            NormativeLimits::DEFAULT,
        );
        let mut cassettes = ReplayItfMeta::extract_hook_cassettes(&hooks);
        assert_eq!(cassettes["Sensor"].calls.len(), 2);
        // Customize call #1's recorded cassette outcome from "42" -> "99" so we prove
        // replay_probe at fork_at=1 resumes at cursor 1 (not cursor 0)!
        if let CallOutcome::Ok(ComponentVal::Bytes(ref mut payload)) =
            cassettes.get_mut("Sensor").expect("sensor").calls[1].outcome
        {
            let len = payload.len();
            payload[len - 2] = b'9';
            payload[len - 1] = b'9';
        }
        let meta = ReplayItfMeta::from_run(
            &core,
            "Reader",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            cassettes,
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorded, &meta);

        let mut engine = TraceEngine::from_itf_json(itf).expect("engine");
        let base_rt = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("base runtime");
        let base_hooks: WasmHooks = BTreeMap::from([("Sensor".to_owned(), Arc::new(base_rt))]);

        let probe = engine
            .replay_probe(
                &core,
                &ReplayProbeOptions {
                    fork_at: 1,
                    guided_by_remaining_trace: true,
                    ..ReplayProbeOptions::default()
                },
                Some(&base_hooks),
            )
            .expect("replay_probe with auto hook cursor restoration");
        assert_eq!(probe.end_kind, "ok");
        assert_eq!(probe.steps.len(), 2);
        assert_eq!(probe.steps[1].state["last"], json!({ "#bigint": "99" }));
    }

    #[test]
    fn ktrc_v2_populates_crash_and_refinement_meta_and_resolve_itf_state_path_supports_maps() {
        use crate::lang::kayotrc::{KayotrcExtensions, WireCrashMeta, WireRefinementMeta};

        // 1. resolve_itf_state_path handles exact keys, dotted paths, #map, arrays, and enum value.
        let state_vars = BTreeMap::from([
            (
                "kayo::state".to_owned(),
                json!({ "tag": "Active", "value": { "count": { "#bigint": "7" } } }),
            ),
            (
                "balances".to_owned(),
                json!({
                    "#map": [
                        ["alice", { "#bigint": "100" }],
                        [{ "#bigint": "42" }, { "items": ["x", "y"] }]
                    ]
                }),
            ),
        ]);
        assert_eq!(
            resolve_itf_state_path(&state_vars, "kayo::state.tag"),
            Some(&json!("Active"))
        );
        assert_eq!(
            resolve_itf_state_path(&state_vars, "kayo::state.count"),
            Some(&json!({ "#bigint": "7" }))
        );
        assert_eq!(
            resolve_itf_state_path(&state_vars, "balances.alice"),
            Some(&json!({ "#bigint": "100" }))
        );
        assert_eq!(
            resolve_itf_state_path(&state_vars, "balances.42.items.1"),
            Some(&json!("y"))
        );

        // 2. TraceEngine::from_ktrc_bytes populates BOTH crash_meta and refinement_meta, and
        //    TraceEngine::from_itf_json populates refinement_meta from `#meta.kayo.refinement`.
        let (core, recorder, meta, mut itf) = build_counter_trace();
        let crash_meta = WireCrashMeta {
            entry: "counter.kayo".to_owned(),
            spec_world1_digest: core.semantic_digest.clone(),
            refinement: "CounterRef".to_owned(),
            depth: 1,
            diagnosis: "mismatch".to_owned(),
            observed_mismatch: "x diverged".to_owned(),
        };
        let ref_meta = WireRefinementMeta {
            name: "CounterRef".to_owned(),
            verdict: "Diverged".to_owned(),
            step: 3,
            mismatched_field: "x".to_owned(),
            resume_steps: Vec::new(),
            spec_machine: Some("SpecCounter".to_owned()),
            map_fn: Some("agree".to_owned()),
            lockstep: Vec::new(),
            last_good_spec_states: Vec::new(),
            dead_spec_candidates_json: vec![json!({ "reason": "dead" })],
        };
        let mut write_in = KayotrcWriteInput::from_recorder_and_meta(&recorder, &meta);
        write_in.extensions = Some(KayotrcExtensions {
            crash: Some(crash_meta),
            refinement: Some(ref_meta.clone()),
        });
        let ktrc_bytes = write_kayotrc_bytes(&write_in).expect("write ktrc v2");
        let ktrc_engine = TraceEngine::from_ktrc_bytes(ktrc_bytes).expect("open ktrc v2");
        assert_eq!(
            ktrc_engine.crash_meta().and_then(|c| c.refinement.as_deref()),
            Some("CounterRef")
        );
        assert_eq!(ktrc_engine.refinement_meta(), Some(&ref_meta));

        itf["#meta"]["kayo"]["refinement"] = json!({
            "name": "CounterRef",
            "verdict": "Diverged",
            "step": 3,
            "mismatched_field": "x",
            "spec_machine": "SpecCounter",
            "map_fn": "agree",
            "dead_spec_candidates": [{ "reason": "dead" }]
        });
        let itf_engine = TraceEngine::from_itf_json(itf).expect("open itf with refinement");
        assert_eq!(itf_engine.refinement_meta(), Some(&ref_meta));

        // 3. resolve_target_machine_with_fallback falls back to sole machine when enabled.
        let bare_itf = json!({
            "#meta": { "format": "ITF" },
            "vars": ["x"],
            "states": [{ "x": { "#bigint": "0" }, "kayo::rule": "kayo::init", "kayo::inputs": [] }]
        });
        let bare_engine = TraceEngine::from_itf_json(bare_itf).expect("bare engine");
        assert!(bare_engine.resolve_target_machine(&core, None).is_err());
        let resolved = bare_engine
            .resolve_target_machine_with_fallback(&core, None, true)
            .expect("single-machine fallback");
        assert_eq!(resolved.name, "Counter");
    }
}
