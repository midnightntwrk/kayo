//! Persistent warm JSONL workspace daemon keeping compiled workspaces in memory
//! for sub-50 ms incremental rule patching and locked CAS garbage collection.

use std::collections::BTreeSet;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use kayo_bundle::NullTelemetrySink;
use kayo_check::{ActiveKeySource, CasStore, CheckError, GcOptions, GcReport, parse_digest_hex};
use kayo_frontend::{
    CompileOptions, CompiledWorkspace, FrontendError, PatchFallbackReason, PatchOutcome, RulePatch,
};
use kayo_kore::{
    Attributes, FreeVariables, KastBridgeError, KastDifference, KastTerm, KoreError,
    SentenceSelector, decode_kore_label, free_variables, kast_first_difference,
    kore_sentences_equal_str_modulo, parse_definition, parse_definition_to_kast, parse_pattern,
    parse_pattern_to_kast, replace_kore_attributes,
};
use kayo_kore_corpus::{
    KompileBoundaryReport, StatedFactAxiom, end_shape_violation, end_shape_violation_kore,
    kompile_boundary, stated_fact_axioms,
};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Wire protocol identifier emitted in every JSONL daemon response.
pub const DAEMON_PROTOCOL_VERSION: &str = "kayo-daemon/1";

/// Errors produced by [`WorkspaceDaemon`] operations or JSONL stream transport.
#[derive(Debug, Error)]
pub enum DaemonError {
    /// Underlying stream or filesystem I/O error.
    #[error("daemon I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// JSON serialization or deserialization error.
    #[error("daemon JSON error: {0}")]
    Json(#[from] serde_json::Error),
    /// Frontend compilation or incremental patching error.
    #[error("frontend error: {0}")]
    Frontend(Box<FrontendError>),
    /// Content-addressed store or garbage-collection error.
    #[error("check store error: {0}")]
    Check(Box<CheckError>),
    /// Requested workspace identifier is not currently loaded in memory.
    #[error("unknown workspace `{0}`")]
    UnknownWorkspace(String),
    /// Garbage collection was requested without a cache directory configured or specified.
    #[error("no cache directory configured for garbage collection")]
    MissingCacheDir,
    /// Active digest provided in a GC request was not valid 64-character hex.
    #[error("invalid active digest `{0}`")]
    InvalidDigest(String),
    /// KORE parsing, validation, or tool error.
    #[error("KORE error: {0}")]
    Kore(Box<KoreError>),
    /// KORE-to-KAST bridge error.
    #[error("KAST bridge error: {0}")]
    KastBridge(Box<KastBridgeError>),
}

impl From<KoreError> for DaemonError {
    fn from(err: KoreError) -> Self {
        Self::Kore(Box::new(err))
    }
}

impl From<KastBridgeError> for DaemonError {
    fn from(err: KastBridgeError) -> Self {
        Self::KastBridge(Box::new(err))
    }
}

impl From<FrontendError> for DaemonError {
    fn from(err: FrontendError) -> Self {
        Self::Frontend(Box::new(err))
    }
}

impl From<CheckError> for DaemonError {
    fn from(err: CheckError) -> Self {
        Self::Check(Box::new(err))
    }
}

/// Serializable active-key source specification for [`DaemonRequest::Gc`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DaemonActiveKeySource {
    /// Explicit list of 64-character hexadecimal `BLAKE3` digests to retain.
    Digests {
        /// Hex-encoded content digests.
        digests: Vec<String>,
    },
    /// Path to a JSON file containing an array of hex-encoded `BLAKE3` digests.
    DigestListFile {
        /// Path to the JSON digest list file.
        path: PathBuf,
    },
    /// Path to a `kayo.lock` file whose referenced artifact digests must be retained.
    Lockfile {
        /// Path to `kayo.lock`.
        path: PathBuf,
    },
}

impl DaemonActiveKeySource {
    fn to_check_source(&self) -> Result<ActiveKeySource, DaemonError> {
        match self {
            Self::Digests { digests } => {
                let mut set = BTreeSet::new();
                for hex in digests {
                    let parsed = parse_digest_hex(hex)
                        .map_err(|_| DaemonError::InvalidDigest(hex.clone()))?;
                    set.insert(parsed);
                }
                Ok(ActiveKeySource::Digests(set))
            }
            Self::DigestListFile { path } => Ok(ActiveKeySource::DigestListFile(path.clone())),
            Self::Lockfile { path } => Ok(ActiveKeySource::Lockfile(path.clone())),
        }
    }
}

/// Single JSONL request accepted by [`WorkspaceDaemon`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "command", rename_all = "snake_case")]
pub enum DaemonRequest {
    /// Compiles a `.k` definition from disk and caches the warm workspace in memory.
    Compile {
        /// Caller-chosen workspace key (for example `main.k#MAIN`).
        workspace_id: String,
        /// Frontend compilation options.
        options: CompileOptions,
    },
    /// Applies one or more incremental rule patches against a cached workspace in memory.
    Patch {
        /// Identifier of a loaded workspace.
        workspace_id: String,
        /// Targeted rule patches to apply.
        patches: Vec<RulePatch>,
    },
    /// Lists loaded warm workspaces and their canonical definition digests.
    Status,
    /// Invokes locked, fail-closed garbage collection on a CAS directory.
    Gc {
        /// Optional CAS directory override (defaults to the daemon's configured store).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cache_dir: Option<PathBuf>,
        /// Active-key sources retaining reachable CAS entries.
        #[serde(default)]
        active_sources: Vec<DaemonActiveKeySource>,
        /// Report reclaimable entries without deleting files or modifying the store.
        #[serde(default)]
        dry_run: bool,
        /// Explicitly allow sweeping when no active roots, ref tables, or GC roots exist.
        #[serde(default)]
        allow_empty_roots: bool,
    },
    /// Gracefully exits the JSONL request loop.
    Shutdown,
    /// Compares two KORE sentences modulo generated variable renumbering and dropped attributes.
    #[serde(rename = "kore.sentences_equal")]
    KoreSentencesEqual {
        /// First KORE sentence text.
        a: String,
        /// Second KORE sentence text.
        b: String,
        /// Optional attribute head symbols ignored during comparison.
        #[serde(default)]
        drop_attributes: Vec<String>,
    },
    /// Byte-preserving KORE attribute replacement on a definition, module, or sentence.
    #[serde(rename = "kore.replace_attributes")]
    KoreReplaceAttributes {
        /// Full textual KORE definition.
        source: String,
        /// Optional target module name (`None` targets top-level definition attributes).
        #[serde(default)]
        module: Option<String>,
        /// Optional target sentence selector inside `module`.
        #[serde(default)]
        selector: Option<SentenceSelector>,
        /// Replacement KORE attribute list text (for example `[label{}("x")]` or `[]`).
        attributes: String,
    },
    /// Decodes a K 7.1.337 KORE symbol name (with optional `Lbl` prefix) to its K label.
    #[serde(rename = "kore.decode_label")]
    KoreDecodeLabel {
        /// Encoded KORE symbol identifier.
        symbol: String,
    },
    /// Collects free element and set variables of a KORE pattern.
    #[serde(rename = "kore.free_vars")]
    KoreFreeVars {
        /// KORE pattern text.
        pattern: String,
    },
    /// Finds the first pre-order structural difference between two KAST/KORE inputs.
    #[serde(rename = "kore.kast_diff")]
    KoreKastDiff {
        /// First KORE text or KAST JSON string.
        a: String,
        /// Second KORE text or KAST JSON string.
        b: String,
        /// Parse KORE inputs as single patterns instead of full definitions.
        #[serde(default)]
        is_pattern: bool,
        /// Interpret `a` and `b` directly as serialized `KastTerm` JSON.
        #[serde(default)]
        is_kast_json: bool,
    },
    /// Validates an `<answer>` cell term against `SCHEMA.md` 2.3 end shape rules.
    #[serde(rename = "kore.end_shape")]
    KoreEndShape {
        /// KORE pattern text or serialized `KastTerm` JSON representing `<answer>`.
        answer: String,
        /// Interpret `answer` directly as serialized `KastTerm` JSON.
        #[serde(default)]
        is_kast_json: bool,
    },
    /// Extracts stated-fact axioms from a textual KORE definition.
    #[serde(rename = "kore.stated_facts")]
    KoreStatedFacts {
        /// Full textual KORE definition.
        definition: String,
        /// Optional main module name override.
        #[serde(default)]
        main_module: Option<String>,
    },
    /// Classifies a textual KORE definition against the kompile boundary ledger rules.
    #[serde(rename = "kore.boundary")]
    KoreBoundary {
        /// Full textual KORE definition.
        definition: String,
        /// Optional main module name override.
        #[serde(default)]
        main_module: Option<String>,
    },
}

/// Serializable summary of an incremental [`PatchOutcome`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum DaemonPatchOutcome {
    /// Patch applied incrementally without full recompilation.
    Applied {
        /// Number of sentences re-emitted (including sibling `[owise]` rules).
        reemitted_sentences: usize,
    },
    /// Patch required full recompilation for a documented soundness reason.
    FallbackRequired {
        /// Soundness reason explaining why incremental patching could not proceed.
        reason: PatchFallbackReason,
    },
}

impl From<PatchOutcome> for DaemonPatchOutcome {
    fn from(outcome: PatchOutcome) -> Self {
        match outcome {
            PatchOutcome::Applied {
                reemitted_sentences,
            } => Self::Applied {
                reemitted_sentences,
            },
            PatchOutcome::FallbackRequired(reason) => Self::FallbackRequired { reason },
        }
    }
}

/// Summary of one warm workspace currently cached in [`WorkspaceDaemon`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkspaceSummary {
    /// Workspace identifier key.
    pub workspace_id: String,
    /// Main semantic module name.
    pub main_module: String,
    /// Hex-encoded canonical `BLAKE3` digest of the compiled KORE definition.
    pub definition_digest: String,
    /// Total number of sentences across all modules.
    pub sentence_count: u32,
}

/// Structured response payload emitted inside [`DaemonResponse`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DaemonResponsePayload {
    /// Response to [`DaemonRequest::Compile`].
    Compiled {
        /// Cached workspace identifier.
        workspace_id: String,
        /// Hex-encoded canonical `BLAKE3` digest of the compiled KORE definition.
        definition_digest: String,
        /// Total number of sentences in the compiled definition.
        sentence_count: u32,
        /// Compilation wall time in microseconds.
        elapsed_micros: u64,
    },
    /// Response to [`DaemonRequest::Patch`].
    Patched {
        /// Target workspace identifier.
        workspace_id: String,
        /// Incremental patch outcome or soundness fallback reason.
        outcome: DaemonPatchOutcome,
        /// Hex-encoded canonical `BLAKE3` digest of the workspace after applying the patch.
        definition_digest: String,
        /// Incremental patch wall time in microseconds.
        elapsed_micros: u64,
    },
    /// Response to [`DaemonRequest::Status`].
    Status {
        /// Loaded workspaces ordered deterministically by `workspace_id`.
        workspaces: Vec<WorkspaceSummary>,
        /// Optional configured default CAS directory.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cache_dir: Option<PathBuf>,
    },
    /// Response to [`DaemonRequest::Gc`].
    Gc {
        /// Garbage-collection report produced by [`CasStore::gc_with_options`].
        report: GcReport,
    },
    /// Response to [`DaemonRequest::Shutdown`].
    Shutdown {
        /// Number of warm workspaces cleared upon shutdown.
        cleared_workspaces: usize,
    },
    /// Response to [`DaemonRequest::KoreSentencesEqual`].
    #[serde(rename = "kore.sentences_equal")]
    KoreSentencesEqual {
        /// `true` when the two sentences are structurally equal modulo renumbering and dropped attributes.
        equal: bool,
    },
    /// Response to [`DaemonRequest::KoreReplaceAttributes`].
    #[serde(rename = "kore.replace_attributes")]
    KoreReplaceAttributes {
        /// Byte-preserved KORE definition text with replaced attributes.
        source: String,
    },
    /// Response to [`DaemonRequest::KoreDecodeLabel`].
    #[serde(rename = "kore.decode_label")]
    KoreDecodeLabel {
        /// Original encoded KORE symbol name.
        symbol: String,
        /// Decoded K label.
        decoded: String,
    },
    /// Response to [`DaemonRequest::KoreFreeVars`].
    #[serde(rename = "kore.free_vars")]
    KoreFreeVars {
        /// Free element and set variables in deterministic sorted order.
        free_variables: FreeVariables,
    },
    /// Response to [`DaemonRequest::KoreKastDiff`].
    #[serde(rename = "kore.kast_diff")]
    KoreKastDiff {
        /// `true` when the two KAST trees are structurally identical.
        equal: bool,
        /// First pre-order structural difference, when present.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        difference: Option<KastDifference>,
    },
    /// Response to [`DaemonRequest::KoreEndShape`].
    #[serde(rename = "kore.end_shape")]
    KoreEndShape {
        /// `true` when the `<answer>` cell satisfies `SCHEMA.md` 2.3.
        valid: bool,
        /// Human-readable violation message when invalid.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        violation: Option<String>,
    },
    /// Response to [`DaemonRequest::KoreStatedFacts`].
    #[serde(rename = "kore.stated_facts")]
    KoreStatedFacts {
        /// Stated-fact axioms extracted from the definition.
        facts: Vec<StatedFactAxiom>,
    },
    /// Response to [`DaemonRequest::KoreBoundary`].
    #[serde(rename = "kore.boundary")]
    KoreBoundary {
        /// Kompile boundary classification report.
        report: KompileBoundaryReport,
    },
    /// Request-level error returned without aborting the JSONL session.
    Error {
        /// Human-readable error message.
        message: String,
    },
}

/// Single-line JSONL response envelope returned by [`WorkspaceDaemon`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DaemonResponse {
    /// Wire protocol version identifier ([`DAEMON_PROTOCOL_VERSION`]).
    pub protocol: String,
    /// Typed response payload.
    #[serde(flatten)]
    pub payload: DaemonResponsePayload,
}

impl DaemonResponse {
    fn new(payload: DaemonResponsePayload) -> Self {
        Self {
            protocol: DAEMON_PROTOCOL_VERSION.to_owned(),
            payload,
        }
    }

    fn error(message: impl Into<String>) -> Self {
        Self::new(DaemonResponsePayload::Error {
            message: message.into(),
        })
    }
}

/// Persistent in-memory workspace daemon holding warm [`CompiledWorkspace`] instances
/// and an optional unified [`CasStore`].
#[derive(Debug, Default)]
pub struct WorkspaceDaemon {
    workspaces: FxHashMap<String, CompiledWorkspace>,
    cas: Option<CasStore>,
}

impl WorkspaceDaemon {
    /// Creates a new workspace daemon with an optional pre-opened [`CasStore`].
    #[must_use]
    pub fn new(cas: Option<CasStore>) -> Self {
        Self {
            workspaces: FxHashMap::default(),
            cas,
        }
    }

    /// Creates a new workspace daemon, opening a [`CasStore`] if `cache_dir` is provided.
    ///
    /// # Errors
    /// Returns [`DaemonError::Check`] if `cache_dir` cannot be initialized.
    pub fn with_cache_dir(cache_dir: Option<PathBuf>) -> Result<Self, DaemonError> {
        let cas = cache_dir.map(CasStore::open).transpose()?;
        Ok(Self::new(cas))
    }

    /// Builds a canonical workspace key combining `main_file` and `main_module`.
    #[must_use]
    pub fn default_workspace_id(main_file: &Path, main_module: &str) -> String {
        format!("{}#{main_module}", main_file.display())
    }

    /// Returns a reference to a loaded warm workspace by `workspace_id`.
    #[must_use]
    pub fn workspace(&self, workspace_id: &str) -> Option<&CompiledWorkspace> {
        self.workspaces.get(workspace_id)
    }

    /// Returns the number of currently loaded warm workspaces.
    #[must_use]
    pub fn workspace_count(&self) -> usize {
        self.workspaces.len()
    }

    /// Executes one typed [`DaemonRequest`] against the in-memory daemon state.
    ///
    /// # Errors
    /// Returns [`DaemonError`] if compilation, patching, lookup, or garbage collection fails.
    pub fn handle_request(&mut self, request: DaemonRequest) -> Result<DaemonResponse, DaemonError> {
        match request {
            DaemonRequest::Compile {
                workspace_id,
                options,
            } => self.handle_compile(workspace_id, &options),
            DaemonRequest::Patch {
                workspace_id,
                patches,
            } => self.handle_patch(workspace_id, &patches),
            DaemonRequest::Status => Ok(self.handle_status()),
            DaemonRequest::Gc {
                cache_dir,
                active_sources,
                dry_run,
                allow_empty_roots,
            } => self.handle_gc(cache_dir, &active_sources, dry_run, allow_empty_roots),
            DaemonRequest::Shutdown => {
                let cleared_workspaces = self.workspaces.len();
                self.workspaces.clear();
                Ok(DaemonResponse::new(DaemonResponsePayload::Shutdown {
                    cleared_workspaces,
                }))
            }
            other => handle_kore_request(other),
        }
    }

    /// Serves newline-delimited JSON requests from `reader`, writing one JSON response per line
    /// to `writer` and flushing after every response until EOF or [`DaemonRequest::Shutdown`].
    ///
    /// Returns the total number of non-empty request lines processed.
    ///
    /// # Errors
    /// Returns [`DaemonError::Io`] or [`DaemonError::Json`] if stream I/O or response
    /// serialization fails. Request-level errors are encoded as [`DaemonResponsePayload::Error`]
    /// responses so the session remains alive.
    pub fn serve_jsonl<R: BufRead, W: Write>(
        &mut self,
        mut reader: R,
        mut writer: W,
    ) -> Result<usize, DaemonError> {
        let mut line = String::new();
        let mut handled = 0_usize;

        loop {
            line.clear();
            let bytes_read = reader.read_line(&mut line)?;
            if bytes_read == 0 {
                break;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }

            handled += 1;
            let (response, should_shutdown) = match serde_json::from_str::<DaemonRequest>(trimmed) {
                Ok(request) => {
                    let is_shutdown = matches!(request, DaemonRequest::Shutdown);
                    let resp = match self.handle_request(request) {
                        Ok(ok_resp) => ok_resp,
                        Err(err) => DaemonResponse::error(err.to_string()),
                    };
                    (resp, is_shutdown)
                }
                Err(err) => (
                    DaemonResponse::error(format!("invalid request JSON: {err}")),
                    false,
                ),
            };

            let encoded = serde_json::to_string(&response)?;
            writer.write_all(encoded.as_bytes())?;
            writer.write_all(b"\n")?;
            writer.flush()?;

            if should_shutdown {
                break;
            }
        }

        Ok(handled)
    }

    fn handle_compile(
        &mut self,
        workspace_id: String,
        options: &CompileOptions,
    ) -> Result<DaemonResponse, DaemonError> {
        let started = Instant::now();
        let workspace = CompiledWorkspace::compile_from_disk(options, &NullTelemetrySink)?;
        let definition_digest = workspace.definition_digest().to_string();
        let sentence_count = workspace.bundle().manifest.sentence_count;
        self.workspaces.insert(workspace_id.clone(), workspace);
        let elapsed_micros = elapsed_micros_since(started);

        Ok(DaemonResponse::new(DaemonResponsePayload::Compiled {
            workspace_id,
            definition_digest,
            sentence_count,
            elapsed_micros,
        }))
    }

    fn handle_patch(
        &mut self,
        workspace_id: String,
        patches: &[RulePatch],
    ) -> Result<DaemonResponse, DaemonError> {
        let started = Instant::now();
        let (outcome, updated_opt) = {
            let existing = self
                .workspaces
                .get(&workspace_id)
                .ok_or_else(|| DaemonError::UnknownWorkspace(workspace_id.clone()))?;
            existing.patch_rules_to_workspace(patches, &NullTelemetrySink)?
        };
        let definition_digest = if let Some(updated) = updated_opt {
            let digest = updated.definition_digest().to_string();
            self.workspaces.insert(workspace_id.clone(), updated);
            digest
        } else {
            self.workspaces
                .get(&workspace_id)
                .map(|ws| ws.definition_digest().to_string())
                .ok_or_else(|| DaemonError::UnknownWorkspace(workspace_id.clone()))?
        };
        let elapsed_micros = elapsed_micros_since(started);

        Ok(DaemonResponse::new(DaemonResponsePayload::Patched {
            workspace_id,
            outcome: outcome.into(),
            definition_digest,
            elapsed_micros,
        }))
    }

    fn handle_status(&self) -> DaemonResponse {
        let mut workspaces: Vec<WorkspaceSummary> = self
            .workspaces
            .iter()
            .map(|(workspace_id, ws)| WorkspaceSummary {
                workspace_id: workspace_id.clone(),
                main_module: ws.bundle().manifest.main_module.clone(),
                definition_digest: ws.definition_digest().to_string(),
                sentence_count: ws.bundle().manifest.sentence_count,
            })
            .collect();
        workspaces.sort_by(|a, b| a.workspace_id.cmp(&b.workspace_id));

        DaemonResponse::new(DaemonResponsePayload::Status {
            workspaces,
            cache_dir: self.cas.as_ref().map(|store| store.root().to_path_buf()),
        })
    }

    fn handle_gc(
        &self,
        cache_dir: Option<PathBuf>,
        active_sources: &[DaemonActiveKeySource],
        dry_run: bool,
        allow_empty_roots: bool,
    ) -> Result<DaemonResponse, DaemonError> {
        let converted: Vec<ActiveKeySource> = active_sources
            .iter()
            .map(DaemonActiveKeySource::to_check_source)
            .collect::<Result<_, _>>()?;
        let options = GcOptions {
            dry_run,
            allow_empty_roots,
            ..GcOptions::default()
        };
        let report = if let Some(dir) = cache_dir {
            let store = CasStore::open(dir)?;
            store.gc_with_config(&converted, options)?
        } else if let Some(store) = &self.cas {
            store.gc_with_config(&converted, options)?
        } else {
            return Err(DaemonError::MissingCacheDir);
        };
        Ok(DaemonResponse::new(DaemonResponsePayload::Gc { report }))
    }
}

fn handle_kore_request(request: DaemonRequest) -> Result<DaemonResponse, DaemonError> {
    match request {
        DaemonRequest::KoreSentencesEqual {
            a,
            b,
            drop_attributes,
        } => {
            let drop_refs: Vec<&str> = drop_attributes.iter().map(String::as_str).collect();
            let equal = kore_sentences_equal_str_modulo(&a, &b, &drop_refs)?;
            Ok(DaemonResponse::new(
                DaemonResponsePayload::KoreSentencesEqual { equal },
            ))
        }
        DaemonRequest::KoreReplaceAttributes {
            source,
            module,
            selector,
            attributes,
        } => {
            let parsed_attrs = parse_kore_attributes_str(&attributes)?;
            let updated =
                replace_kore_attributes(&source, module.as_deref(), selector, &parsed_attrs)?;
            Ok(DaemonResponse::new(
                DaemonResponsePayload::KoreReplaceAttributes { source: updated },
            ))
        }
        DaemonRequest::KoreDecodeLabel { symbol } => {
            let decoded = decode_kore_label(&symbol);
            Ok(DaemonResponse::new(
                DaemonResponsePayload::KoreDecodeLabel { symbol, decoded },
            ))
        }
        DaemonRequest::KoreFreeVars { pattern } => {
            let pat = parse_pattern(&pattern)?;
            let free_variables = free_variables(&pat);
            Ok(DaemonResponse::new(DaemonResponsePayload::KoreFreeVars {
                free_variables,
            }))
        }
        DaemonRequest::KoreKastDiff {
            a,
            b,
            is_pattern,
            is_kast_json,
        } => {
            let ka = parse_kast_input(&a, is_pattern, is_kast_json)?;
            let kb = parse_kast_input(&b, is_pattern, is_kast_json)?;
            let difference = kast_first_difference(&ka, &kb);
            Ok(DaemonResponse::new(DaemonResponsePayload::KoreKastDiff {
                equal: difference.is_none(),
                difference,
            }))
        }
        DaemonRequest::KoreEndShape {
            answer,
            is_kast_json,
        } => {
            let violation = if is_kast_json {
                let kast: KastTerm = serde_json::from_str(&answer)?;
                end_shape_violation(&kast)
            } else {
                let pat = parse_pattern(&answer)?;
                end_shape_violation_kore(&pat)
            };
            Ok(DaemonResponse::new(DaemonResponsePayload::KoreEndShape {
                valid: violation.is_none(),
                violation,
            }))
        }
        DaemonRequest::KoreStatedFacts {
            definition,
            main_module,
        } => {
            let def = parse_definition(&definition)?;
            let facts = stated_fact_axioms(&def, main_module.as_deref());
            Ok(DaemonResponse::new(
                DaemonResponsePayload::KoreStatedFacts { facts },
            ))
        }
        DaemonRequest::KoreBoundary {
            definition,
            main_module,
        } => {
            let def = parse_definition(&definition)?;
            let report = kompile_boundary(&def, main_module.as_deref());
            Ok(DaemonResponse::new(DaemonResponsePayload::KoreBoundary {
                report,
            }))
        }
        DaemonRequest::Compile { .. }
        | DaemonRequest::Patch { .. }
        | DaemonRequest::Status
        | DaemonRequest::Gc { .. }
        | DaemonRequest::Shutdown => unreachable!("non-kore requests handled in handle_request"),
    }
}

fn elapsed_micros_since(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX)
}

/// Parses a KORE attribute list literal (`[...]` or comma-separated attribute patterns) using the
/// canonical `kayo-kore` parser.
///
/// # Errors
/// Returns [`KoreError`] if the attribute text is syntactically invalid KORE.
pub(crate) fn parse_kore_attributes_str(raw: &str) -> Result<Attributes, KoreError> {
    let trimmed = raw.trim();
    let wrapped = if trimmed.starts_with('[') && trimmed.ends_with(']') {
        format!("{trimmed} module M endmodule []")
    } else {
        format!("[{trimmed}] module M endmodule []")
    };
    Ok(parse_definition(&wrapped)?.attributes)
}

fn parse_kast_input(
    raw: &str,
    is_pattern: bool,
    is_kast_json: bool,
) -> Result<KastTerm, DaemonError> {
    if is_kast_json {
        Ok(serde_json::from_str(raw)?)
    } else if is_pattern {
        Ok(parse_pattern_to_kast(raw)?)
    } else {
        Ok(parse_definition_to_kast(raw)?)
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::Cursor;

    use kayo_check::{ArtifactKind, CasStore};
    use kayo_frontend::{CompileOptions, PatchFallbackReason, RulePatch};
    use tempfile::tempdir;

    use super::{
        DAEMON_PROTOCOL_VERSION, DaemonActiveKeySource, DaemonPatchOutcome, DaemonRequest,
        DaemonResponse, DaemonResponsePayload, WorkspaceDaemon,
    };

    const SAMPLE_K: &str = r#"
        module DEMO
          syntax Bool ::= "true" [token] | "false" [token]
          syntax Bool [hook(BOOL.Bool)]
          syntax Int ::= r"[0-9]+" [token]
          syntax Int [hook(INT.Int)]
          syntax Int ::= Int "+Int" Int [function, total, hook(INT.add), klabel(addInt), left]
          syntax Exp ::= Int
                       | "eval" "(" Int ")" [function, klabel(eval)]
                       | "step" "(" Int ")" [klabel(step)]

          rule [eval-zero]: eval(0) => 1
          rule [eval-default]: eval(X:Int) => X [owise]
          rule [step-inc]: step(X:Int) => X +Int 1
        endmodule
    "#;

    fn encode_requests(requests: &[DaemonRequest]) -> Vec<u8> {
        let mut out = String::new();
        for req in requests {
            out.push_str(&serde_json::to_string(req).expect("serialize request"));
            out.push('\n');
        }
        out.into_bytes()
    }

    fn decode_responses(bytes: &[u8]) -> Vec<DaemonResponse> {
        let text = String::from_utf8(bytes.to_vec()).expect("valid UTF-8 responses");
        text.lines()
            .filter(|line| !line.trim().is_empty())
            .map(|line| serde_json::from_str::<DaemonResponse>(line).expect("decode response"))
            .collect()
    }

    fn write_demo_options(dir: &std::path::Path) -> (String, CompileOptions) {
        let main_file = dir.join("demo.k");
        fs::write(&main_file, SAMPLE_K).expect("write demo.k");
        let workspace_id = WorkspaceDaemon::default_workspace_id(&main_file, "DEMO");
        let options = CompileOptions {
            main_file,
            main_module: "DEMO".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        (workspace_id, options)
    }

    #[test]
    fn jsonl_session_compiles_patches_reports_status_and_shuts_down() {
        let dir = tempdir().expect("create tempdir");
        let (workspace_id, options) = write_demo_options(dir.path());

        let mut probe = WorkspaceDaemon::new(None);
        let _ = probe
            .handle_request(DaemonRequest::Compile {
                workspace_id: workspace_id.clone(),
                options: options.clone(),
            })
            .expect("probe compile succeeds");
        let step_index = probe
            .workspace(&workspace_id)
            .expect("workspace cached")
            .sentence_index_for_label("step-inc")
            .expect("step-inc sentence index");
        let expected_initial_digest = probe
            .workspace(&workspace_id)
            .expect("workspace cached")
            .definition_digest()
            .to_string();

        let requests = [
            DaemonRequest::Compile {
                workspace_id: workspace_id.clone(),
                options,
            },
            DaemonRequest::Patch {
                workspace_id: workspace_id.clone(),
                patches: vec![RulePatch {
                    sentence_index: step_index,
                    replacement_source: "rule [step-inc]: step(X:Int) => X +Int 2".to_owned(),
                }],
            },
            DaemonRequest::Status,
            DaemonRequest::Shutdown,
        ];

        let mut daemon = WorkspaceDaemon::new(None);
        let mut output = Vec::new();
        let count = daemon
            .serve_jsonl(Cursor::new(encode_requests(&requests)), &mut output)
            .expect("serve_jsonl succeeds");
        assert_eq!(count, 4);
        assert_eq!(daemon.workspace_count(), 0);

        let responses = decode_responses(&output);
        assert_eq!(responses.len(), 4);
        assert!(responses.iter().all(|r| r.protocol == DAEMON_PROTOCOL_VERSION));

        assert!(matches!(
            &responses[0].payload,
            DaemonResponsePayload::Compiled {
                workspace_id: wid,
                definition_digest,
                sentence_count,
                ..
            } if wid == &workspace_id
                && definition_digest == &expected_initial_digest
                && *sentence_count > 0
        ));

        let patched_digest = match &responses[1].payload {
            DaemonResponsePayload::Patched {
                workspace_id: wid,
                outcome: DaemonPatchOutcome::Applied { reemitted_sentences: 1 },
                definition_digest,
                ..
            } => {
                assert_eq!(wid, &workspace_id);
                assert_ne!(definition_digest, &expected_initial_digest);
                definition_digest.clone()
            }
            other => panic!("expected Applied Patched response, got {other:?}"),
        };

        assert!(matches!(
            &responses[2].payload,
            DaemonResponsePayload::Status { workspaces, .. }
                if workspaces.len() == 1
                    && workspaces[0].workspace_id == workspace_id
                    && workspaces[0].main_module == "DEMO"
                    && workspaces[0].definition_digest == patched_digest
        ));
        assert_eq!(
            responses[3].payload,
            DaemonResponsePayload::Shutdown {
                cleared_workspaces: 1,
            }
        );
    }

    #[test]
    fn jsonl_session_reports_soundness_fallback_gc_and_recoverable_errors() {
        let dir = tempdir().expect("create tempdir");
        let (_, options) = write_demo_options(dir.path());

        let cas_dir = dir.path().join("cas");
        let cas = CasStore::open(&cas_dir).expect("open cas");
        let kept = cas
            .put_blob(ArtifactKind::ProjectionValue, b"keep-me")
            .expect("put kept blob");
        let _swept = cas
            .put_blob(ArtifactKind::ProjectionValue, b"sweep-me")
            .expect("put swept blob");

        let mut daemon = WorkspaceDaemon::with_cache_dir(Some(cas_dir)).expect("daemon with cas");
        let _ = daemon
            .handle_request(DaemonRequest::Compile {
                workspace_id: "demo".to_owned(),
                options,
            })
            .expect("compile demo");
        let ws = daemon.workspace("demo").expect("demo loaded");
        let before_digest = ws.definition_digest().to_string();
        let eval_idx = ws
            .sentence_index_for_label("eval-zero")
            .expect("eval-zero idx");

        let keep_src = vec![DaemonActiveKeySource::Digests {
            digests: vec![kept.to_string()],
        }];
        let mut stream = String::from("{not-valid-json}\n");
        let batch = [
            DaemonRequest::Patch {
                workspace_id: "demo".to_owned(),
                patches: vec![RulePatch {
                    sentence_index: eval_idx,
                    replacement_source: "syntax Extra ::= \"extra\"".to_owned(),
                }],
            },
            DaemonRequest::Gc {
                cache_dir: None,
                active_sources: keep_src.clone(),
                dry_run: true,
                allow_empty_roots: false,
            },
            DaemonRequest::Gc {
                cache_dir: None,
                active_sources: keep_src,
                dry_run: false,
                allow_empty_roots: false,
            },
            DaemonRequest::Shutdown,
        ];
        stream.push_str(
            &String::from_utf8(encode_requests(&batch)).expect("UTF-8 encoded requests"),
        );

        let mut output = Vec::new();
        let handled = daemon
            .serve_jsonl(Cursor::new(stream.into_bytes()), &mut output)
            .expect("serve_jsonl handles errors without crashing");
        assert_eq!(handled, 5);

        let responses = decode_responses(&output);
        assert_eq!(responses.len(), 5);
        assert!(matches!(
            responses[0].payload,
            DaemonResponsePayload::Error { .. }
        ));
        assert!(matches!(
            &responses[1].payload,
            DaemonResponsePayload::Patched {
                outcome: DaemonPatchOutcome::FallbackRequired {
                    reason: PatchFallbackReason::DeclarationChanged,
                },
                definition_digest,
                ..
            } if definition_digest == &before_digest
        ));
        assert!(matches!(
            &responses[2].payload,
            DaemonResponsePayload::Gc { report }
                if report.dry_run && report.kept_entries == 1 && report.swept_entries == 1
        ));
        assert!(matches!(
            &responses[3].payload,
            DaemonResponsePayload::Gc { report }
                if !report.dry_run && report.kept_entries == 1 && report.swept_entries == 1
        ));
        assert_eq!(cas.entry_count().expect("entry count"), 1);
    }

    #[test]
    fn jsonl_session_serves_all_eight_kore_tool_rpcs() {
        let def = "[] module M sort S{} [] symbol a{}() : S{} [constructor{}()] endmodule []";
        let requests = [
            DaemonRequest::KoreSentencesEqual {
                a: r#"axiom{} \equals{S{}, S{}}(Var'Unds'Gen0:S{}, Var'Unds'Gen1:S{}) [label{}("a")]"#
                    .to_owned(),
                b: r#"axiom{} \equals{S{}, S{}}(Var'Unds'Gen9:S{}, Var'Unds'Gen4:S{}) [label{}("b")]"#
                    .to_owned(),
                drop_attributes: vec!["label".to_owned()],
            },
            DaemonRequest::KoreReplaceAttributes {
                source: def.to_owned(),
                module: Some("M".to_owned()),
                selector: None,
                attributes: "[main{}()]".to_owned(),
            },
            DaemonRequest::KoreDecodeLabel {
                symbol: "Lbl'-LT-'k'-GT-'".to_owned(),
            },
            DaemonRequest::KoreFreeVars {
                pattern: r"\exists{S{}}(X:S{}, f{}(X:S{}, Y:S{}))".to_owned(),
            },
            DaemonRequest::KoreKastDiff {
                a: "f{}(a{}())".to_owned(),
                b: "f{}(b{}())".to_owned(),
                is_pattern: true,
                is_kast_json: false,
            },
            DaemonRequest::KoreEndShape {
                answer: r#"Lblrefused{}(\dv{SortString{}}("example:ill-sorted"))"#.to_owned(),
                is_kast_json: false,
            },
            DaemonRequest::KoreStatedFacts {
                definition: def.to_owned(),
                main_module: Some("M".to_owned()),
            },
            DaemonRequest::KoreBoundary {
                definition: def.to_owned(),
                main_module: Some("M".to_owned()),
            },
            DaemonRequest::Shutdown,
        ];

        let mut daemon = WorkspaceDaemon::new(None);
        let mut output = Vec::new();
        let handled = daemon
            .serve_jsonl(Cursor::new(encode_requests(&requests)), &mut output)
            .expect("serve_jsonl kore rpcs");
        assert_eq!(handled, 9);

        let responses = decode_responses(&output);
        assert_eq!(responses.len(), 9);
        assert_eq!(
            responses[0].payload,
            DaemonResponsePayload::KoreSentencesEqual { equal: true }
        );
        assert!(matches!(
            &responses[1].payload,
            DaemonResponsePayload::KoreReplaceAttributes { source } if source.contains("endmodule [main{}()]")
        ));
        assert_eq!(
            responses[2].payload,
            DaemonResponsePayload::KoreDecodeLabel {
                symbol: "Lbl'-LT-'k'-GT-'".to_owned(),
                decoded: "<k>".to_owned(),
            }
        );
        assert!(matches!(
            &responses[3].payload,
            DaemonResponsePayload::KoreFreeVars { free_variables }
                if free_variables.element_vars.len() == 1
                    && free_variables.element_vars[0].name.as_str() == "Y"
        ));
        assert!(matches!(
            &responses[4].payload,
            DaemonResponsePayload::KoreKastDiff { equal: false, difference: Some(_) }
        ));
        assert_eq!(
            responses[5].payload,
            DaemonResponsePayload::KoreEndShape {
                valid: true,
                violation: None,
            }
        );
        assert!(matches!(
            &responses[6].payload,
            DaemonResponsePayload::KoreStatedFacts { .. }
        ));
        assert!(matches!(
            &responses[7].payload,
            DaemonResponsePayload::KoreBoundary { .. }
        ));
        assert_eq!(
            responses[8].payload,
            DaemonResponsePayload::Shutdown {
                cleared_workspaces: 0,
            }
        );
    }
}
