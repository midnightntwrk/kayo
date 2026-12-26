#![forbid(unsafe_code)]
//! Type-directed ADR-015 ITF value decoding, executable-only machine replay digests, and
//! deterministic `#meta.kayo.replay` export & replay.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Component, Path};
use std::sync::Arc;

use kayo_cas_core::fs::decode_bounded;
#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::store::CasStore;
use kayo_cas_core::v2::EdgeSet;
#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::{ArtifactKind, CAS_BLOB_SCHEMA_VERSION, ContentDigest};
use kayo_hooks::tape::{HookCassette, TapeMismatch};
use kayo_hooks::{SharedHookTape, WasmHookRuntime};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use thiserror::Error;

use super::builtin::BuiltinOp;
use super::core_eval::{
    MachineTraceRecorder, NormativeLimits, TraceAction, check_runtime_state_set,
};
use super::core_hash::CANON_CORE_VERSION;
use super::core_ir::{
    CoreMachine, CoreProgram, DeclKey, DeclNamespace, FloatWidth, IntWidth, RuleDecl, TypeExpr,
    VariantDecl, VariantKind,
};
use super::hash::{CanonEncode as _, CanonSink};
use super::itf_export::{export_trace_to_itf_json, itf_value, itf_values, lowercase_hex};
use super::project::{HookReplayError, WasmHooks, check_hook_replay};
use super::resolve::member_type;
use super::span::{LangError, Span};
use super::stdlib_pure::eval_float_qual;
use super::u256::KayoU256;
use super::val::{EvalFlow, Val};

/// Schema identifier embedded in `#meta.kayo.replay.schema` for unbounded-resume replays.
pub const REPLAY_SCHEMA_V1: &str = "kayo-replay/1";

/// Schema identifier embedded in `#meta.kayo.replay.schema` when any `resume` action carries
/// an explicit `max_steps` bound.
pub const REPLAY_SCHEMA_V2: &str = "kayo-replay/2";

const DOMAIN_MACHINE_EXEC_DIGEST: &[u8] = b"kayo-dsl:v1:machine-exec-digest\0";

/// One owned action replayed against a machine trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplayAction {
    /// Fires the input rule `rule` with typed `args`.
    Invoke {
        /// Input rule name.
        rule: String,
        /// Typed arguments passed to the rule.
        args: Vec<Val>,
    },
    /// Runs automatic rules to quiescence (`TraceAction::Resume { handle_arms: &[] }`).
    Resume,
    /// Runs at most `max_steps` automatic rules (`TraceAction::ResumeSteps`).
    ResumeSteps {
        /// Maximum number of automatic steps to take in this resume segment.
        max_steps: u64,
    },
}

impl ReplayAction {
    /// Constructs an input-rule invocation action.
    #[must_use]
    pub fn invoke(rule: impl Into<String>, args: Vec<Val>) -> Self {
        Self::Invoke {
            rule: rule.into(),
            args,
        }
    }

    /// Borrows this action as a [`TraceAction`] for [`MachineTraceRecorder::record`].
    #[must_use]
    pub fn to_trace_action(&self) -> TraceAction<'_> {
        match self {
            Self::Invoke { rule, args } => TraceAction::Invoke {
                rule: rule.as_str(),
                args: args.clone(),
            },
            Self::Resume => TraceAction::Resume { handle_arms: &[] },
            Self::ResumeSteps { max_steps } => TraceAction::ResumeSteps {
                handle_arms: &[],
                max_steps: *max_steps,
            },
        }
    }
}

/// Maximum serialized byte size of a [`ReplaySpecSnapshot`] accepted on CAS load or zstd decode.
pub const MAX_SPEC_SNAPSHOT_BYTES: usize = 32 * 1024 * 1024;

/// Maximum number of source files permitted inside a single [`ReplaySpecSnapshot`].
pub const MAX_SNAPSHOT_FILES: usize = 4_096;

/// Summary of one crash/reboot incarnation epoch recorded alongside replay metadata.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayCrashEpoch {
    /// Zero-based incarnation index (`0` = initial boot, `1` = after first crash, ...).
    pub incarnation: u64,
    /// Global trace step index at which this incarnation starts.
    pub start_step: u64,
    /// Hardware faults `(tape_name, fault_itf_json)` applied at reboot (empty for incarnation `0`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub faults: Vec<(String, Value)>,
}

/// Structural O(|decls|) declaration-level diff between a recorded specification snapshot
/// and the current [`CoreProgram`].
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct DeclDigestDiff {
    /// Declarations present in the current spec that were absent in the recorded snapshot.
    pub added: Vec<String>,
    /// Declarations present in the recorded snapshot that were removed in the current spec.
    pub removed: Vec<String>,
    /// Declarations present in both whose canonical digest changed.
    pub changed: Vec<String>,
}

impl DeclDigestDiff {
    /// Returns `true` if no declaration was added, removed, or changed.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.added.is_empty() && self.removed.is_empty() && self.changed.is_empty()
    }
}

impl fmt::Display for DeclDigestDiff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "added=[{}], removed=[{}], changed=[{}]",
            self.added.join(", "),
            self.removed.join(", "),
            self.changed.join(", "),
        )
    }
}

const fn decl_namespace_label(ns: DeclNamespace) -> &'static str {
    match ns {
        DeclNamespace::Constant => "const",
        DeclNamespace::Value => "fn",
        DeclNamespace::Type => "type",
        DeclNamespace::Effect => "effect",
        DeclNamespace::Abi => "abi",
        DeclNamespace::Mapping => "mapping",
        DeclNamespace::Grammar => "grammar",
        DeclNamespace::Machine => "machine",
        DeclNamespace::Law => "law",
        DeclNamespace::LawGroup => "law_group",
        DeclNamespace::Refinement => "refinement",
        DeclNamespace::Relation => "relation",
        DeclNamespace::Query => "query",
        DeclNamespace::Tapes => "tapes",
        DeclNamespace::Tokens => "tokens",
    }
}

/// Collects canonical per-declaration digests (`"<ns>::<name>"` -> BLAKE3 hex) for every
/// executable declaration in `core` in O(|decls|) time.
///
/// Matches [`machine_exec_digest`] semantics: `effect` and `abi` declarations use their
/// interface digest (ignoring laws), while functions, machines, types, constants, grammars,
/// and mappings use their semantic digest.
#[must_use]
pub fn collect_def_digests(core: &CoreProgram) -> BTreeMap<String, String> {
    let table = core.digest_table();
    let mut out = BTreeMap::new();
    for ((ns, name), def) in &table.defs {
        if is_non_exec_namespace(*ns) {
            continue;
        }
        let digest = if is_interface_only_namespace(*ns) {
            def.interface.to_string()
        } else {
            def.semantic.to_string()
        };
        out.insert(format!("{}::{name}", decl_namespace_label(*ns)), digest);
    }
    out
}

/// Computes an O(|decls|) structural diff between two declaration digest maps.
#[must_use]
pub fn diff_def_digests(
    recorded: &BTreeMap<String, String>,
    current: &BTreeMap<String, String>,
) -> DeclDigestDiff {
    let mut added = Vec::new();
    let mut removed = Vec::new();
    let mut changed = Vec::new();

    for (name, rec_digest) in recorded {
        match current.get(name) {
            None => removed.push(name.clone()),
            Some(cur_digest) if cur_digest != rec_digest => changed.push(name.clone()),
            Some(_) => {}
        }
    }
    for name in current.keys() {
        if !recorded.contains_key(name) {
            added.push(name.clone());
        }
    }
    DeclDigestDiff {
        added,
        removed,
        changed,
    }
}

/// Content-addressed snapshot of the specification sources and declaration digests used to
/// record a trace, stored in CAS under [`ArtifactKind::ElaboratedCore`] (tag 16) for
/// zero-checkout replay and O(|decls|) stale-digest diagnostics.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplaySpecSnapshot {
    /// Workspace-relative path of the entry `.kayo` file.
    pub entry_rel: String,
    /// Map from workspace-relative `.kayo` paths to their exact UTF-8 source text.
    pub files: BTreeMap<String, String>,
    /// Optional `kayo.toml` manifest text if the spec belongs to a manifest project.
    pub manifest_toml: Option<String>,
    /// Executable-only BLAKE3 hex digest from [`machine_exec_digest`].
    pub machine_exec_digest: String,
    /// Per-declaration digests (`"<ns>::<name>"` -> BLAKE3 hex) from [`collect_def_digests`].
    pub def_digests: BTreeMap<String, String>,
}

fn validate_safe_rel_path(rel: &str) -> Result<(), String> {
    if rel.is_empty() || rel.contains('\0') || rel.contains('\\') {
        return Err(format!("invalid snapshot relative path `{rel}`"));
    }
    let path = Path::new(rel);
    if path.is_absolute() {
        return Err(format!("snapshot path `{rel}` must be relative"));
    }
    let mut saw_normal = false;
    for comp in path.components() {
        match comp {
            Component::Normal(_) => saw_normal = true,
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "snapshot path `{rel}` escapes temporary snapshot root"
                ));
            }
        }
    }
    if !saw_normal {
        return Err(format!("snapshot path `{rel}` has no filename component"));
    }
    Ok(())
}

impl ReplaySpecSnapshot {
    /// Builds a [`ReplaySpecSnapshot`] from a single in-memory `.kayo` source string and its
    /// elaborated [`CoreProgram`].
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if `machine` is not declared in `core`.
    pub fn from_source(
        entry_rel: impl Into<String>,
        source: impl Into<String>,
        core: &CoreProgram,
        machine: &str,
    ) -> Result<Self, LangError> {
        let entry_rel = entry_rel.into();
        let exec_digest = machine_exec_digest(core, machine)?;
        let mut files = BTreeMap::new();
        files.insert(entry_rel.clone(), source.into());
        Ok(Self {
            entry_rel,
            files,
            manifest_toml: None,
            machine_exec_digest: exec_digest,
            def_digests: collect_def_digests(core),
        })
    }

    /// Builds a [`ReplaySpecSnapshot`] from a `.kayo` file, `kayo.toml` manifest, or project
    /// directory alongside its elaborated [`CoreProgram`].
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if `machine` is not declared in `core` or any source file cannot be
    /// read.
    pub fn from_path(
        input: &Path,
        core: &CoreProgram,
        machine: &str,
    ) -> Result<Self, LangError> {
        let exec_digest = machine_exec_digest(core, machine)?;
        let (root_dir, entry_path, manifest_toml) = if (input.is_dir()
            && input.join("kayo.toml").is_file())
            || input.file_name().is_some_and(|n| n == "kayo.toml")
        {
            let manifest = super::manifest::KayoManifest::load(input)?;
            let manifest_file = manifest.root_dir.join("kayo.toml");
            let manifest_text = std::fs::read_to_string(&manifest_file).map_err(|e| {
                LangError::Io {
                    context: manifest_file.display().to_string(),
                    detail: e.to_string(),
                }
            })?;
            let entry = manifest.entry_path();
            (manifest.root_dir, entry, Some(manifest_text))
        } else {
            let entry = if input.is_dir() {
                input.join("main.kayo")
            } else {
                input.to_path_buf()
            };
            let root = entry
                .parent()
                .map_or_else(|| Path::new(".").to_path_buf(), Path::to_path_buf);
            let maybe_manifest = root.join("kayo.toml");
            let manifest_text = if maybe_manifest.is_file() {
                Some(std::fs::read_to_string(&maybe_manifest).map_err(|e| {
                    LangError::Io {
                        context: maybe_manifest.display().to_string(),
                        detail: e.to_string(),
                    }
                })?)
            } else {
                None
            };
            (root, entry, manifest_text)
        };

        let entry_rel = entry_path
            .strip_prefix(&root_dir)
            .ok()
            .and_then(|p| p.to_str())
            .map(ToOwned::to_owned)
            .or_else(|| {
                entry_path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .map(ToOwned::to_owned)
            })
            .unwrap_or_else(|| "main.kayo".to_owned());

        let mut files = BTreeMap::new();
        let entry_text = std::fs::read_to_string(&entry_path).map_err(|e| LangError::Io {
            context: entry_path.display().to_string(),
            detail: e.to_string(),
        })?;
        files.insert(entry_rel.clone(), entry_text);

        let entry_dir = entry_path.parent().unwrap_or(&root_dir);
        for module in &core.modules {
            if module.rel_path.is_empty() || module.rel_path.starts_with('<') {
                continue;
            }
            let candidates = [
                root_dir.join(&module.rel_path),
                entry_dir.join(&module.rel_path),
            ];
            for cand in candidates {
                if cand.is_file()
                    && let Ok(rel_path) = cand.strip_prefix(&root_dir)
                    && let Some(rel_str) = rel_path.to_str()
                    && validate_safe_rel_path(rel_str).is_ok()
                {
                    let text = std::fs::read_to_string(&cand).map_err(|e| LangError::Io {
                        context: cand.display().to_string(),
                        detail: e.to_string(),
                    })?;
                    files.insert(rel_str.to_owned(), text);
                    break;
                }
            }
        }

        Ok(Self {
            entry_rel,
            files,
            manifest_toml,
            machine_exec_digest: exec_digest,
            def_digests: collect_def_digests(core),
        })
    }

    /// Computes an O(|decls|) structural diff between this recorded snapshot and `current`.
    #[must_use]
    pub fn diff_against(&self, current: &CoreProgram) -> DeclDigestDiff {
        diff_def_digests(&self.def_digests, &collect_def_digests(current))
    }

    /// Encodes this snapshot as a zstd-L3 compressed postcard blob.
    ///
    /// # Errors
    ///
    /// Returns an error if serialization fails, exceeds [`MAX_SPEC_SNAPSHOT_BYTES`], or
    /// compression fails.
    pub fn encode_zstd_bounded(&self) -> Result<Vec<u8>, String> {
        let raw = postcard::to_allocvec(self)
            .map_err(|e| format!("failed to serialize ReplaySpecSnapshot: {e}"))?;
        if raw.len() > MAX_SPEC_SNAPSHOT_BYTES {
            return Err(format!(
                "ReplaySpecSnapshot payload {} bytes exceeds {} byte cap",
                raw.len(),
                MAX_SPEC_SNAPSHOT_BYTES
            ));
        }
        zstd::encode_all(raw.as_slice(), 3)
            .map_err(|e| format!("failed to zstd-compress ReplaySpecSnapshot: {e}"))
    }

    /// Decodes a zstd-compressed [`ReplaySpecSnapshot`] strictly via [`decode_bounded`].
    ///
    /// # Errors
    ///
    /// Returns an error on corrupt zstd, decompression exceeding [`MAX_SPEC_SNAPSHOT_BYTES`],
    /// or malformed postcard encoding.
    pub fn decode_zstd_bounded(compressed: &[u8]) -> Result<Self, String> {
        let raw = decode_bounded(compressed, MAX_SPEC_SNAPSHOT_BYTES)
            .map_err(|e| format!("failed to bounded-decode ReplaySpecSnapshot: {e}"))?;
        postcard::from_bytes(&raw)
            .map_err(|e| format!("failed to deserialize ReplaySpecSnapshot: {e}"))
    }

    /// Durably stores this snapshot in `store` under [`ArtifactKind::ElaboratedCore`] (tag 16,
    /// `schema = 1`).
    ///
    /// # Errors
    ///
    /// Returns an error if serialization fails, exceeds [`MAX_SPEC_SNAPSHOT_BYTES`], or CAS
    /// persistence fails.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn store_in_cas(&self, store: &CasStore) -> Result<ContentDigest, String> {
        let payload = postcard::to_allocvec(self)
            .map_err(|e| format!("failed to serialize ReplaySpecSnapshot: {e}"))?;
        if payload.len() > MAX_SPEC_SNAPSHOT_BYTES {
            return Err(format!(
                "ReplaySpecSnapshot payload {} bytes exceeds {} byte cap",
                payload.len(),
                MAX_SPEC_SNAPSHOT_BYTES
            ));
        }
        store
            .put_blob_durable_with_refs(
                ArtifactKind::ElaboratedCore,
                CAS_BLOB_SCHEMA_VERSION,
                &[],
                &payload,
            )
            .map_err(|e| format!("failed to store ReplaySpecSnapshot in CAS: {e}"))
    }

    /// Loads and verifies a [`ReplaySpecSnapshot`] from `store` by `digest`.
    ///
    /// # Errors
    ///
    /// Returns an error on CAS I/O failure, unexpected [`ArtifactKind`], oversized payload, or
    /// postcard deserialization error.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn load_from_cas(
        store: &CasStore,
        digest: &ContentDigest,
    ) -> Result<Option<Self>, String> {
        let Some((kind, payload)) = store
            .get_blob(digest)
            .map_err(|e| format!("failed to load ReplaySpecSnapshot {digest} from CAS: {e}"))?
        else {
            return Ok(None);
        };
        if kind != ArtifactKind::ElaboratedCore {
            return Err(format!(
                "CAS blob {digest} has kind {kind:?}, expected ElaboratedCore"
            ));
        }
        if payload.len() > MAX_SPEC_SNAPSHOT_BYTES {
            return Err(format!(
                "CAS ReplaySpecSnapshot {digest} payload {} bytes exceeds {} byte cap",
                payload.len(),
                MAX_SPEC_SNAPSHOT_BYTES
            ));
        }
        let snapshot: Self = postcard::from_bytes(&payload)
            .map_err(|e| format!("failed to decode ReplaySpecSnapshot {digest}: {e}"))?;
        Ok(Some(snapshot))
    }
}

/// Re-elaborates a [`CoreProgram`] from `snapshot` in an isolated temporary directory without
/// requiring a repository checkout, verifying that `snapshot.machine_exec_digest` matches on
/// reload.
///
/// # Errors
///
/// Returns an error if any path is unsafe, writing or elaboration fails, or no machine in the
/// elaborated program reproduces `snapshot.machine_exec_digest`.
pub fn elaborate_from_snapshot(snapshot: &ReplaySpecSnapshot) -> Result<CoreProgram, String> {
    elaborate_from_snapshot_for_machine(snapshot, None)
}

fn is_root_manifest_rel_path(rel: &str) -> bool {
    let mut comps = Path::new(rel)
        .components()
        .filter(|c| !matches!(c, Component::CurDir));
    matches!(
        (comps.next(), comps.next()),
        (Some(Component::Normal(name)), None) if name == "kayo.toml"
    )
}

/// Same as [`elaborate_from_snapshot`], additionally pinning verification to a specific `machine`
/// name when provided.
///
/// # Errors
///
/// Returns an error on unsafe paths, too many files, `kayo.toml` collision, I/O/elaboration
/// failure, unknown machine, or digest mismatch.
pub fn elaborate_from_snapshot_for_machine(
    snapshot: &ReplaySpecSnapshot,
    machine: Option<&str>,
) -> Result<CoreProgram, String> {
    if snapshot.files.len() > MAX_SNAPSHOT_FILES {
        return Err(format!(
            "snapshot file count {} exceeds MAX_SNAPSHOT_FILES ({MAX_SNAPSHOT_FILES})",
            snapshot.files.len()
        ));
    }
    validate_safe_rel_path(&snapshot.entry_rel)?;
    for rel in snapshot.files.keys() {
        validate_safe_rel_path(rel)?;
        if snapshot.manifest_toml.is_some() && is_root_manifest_rel_path(rel) {
            return Err(format!(
                "snapshot files must not contain `{rel}` when `manifest_toml` is set"
            ));
        }
    }
    if !snapshot.files.contains_key(&snapshot.entry_rel) {
        return Err(format!(
            "snapshot entry `{}` not present in snapshot files",
            snapshot.entry_rel
        ));
    }

    let tmp = tempfile::tempdir()
        .map_err(|e| format!("failed to create temporary directory for snapshot: {e}"))?;
    let root = tmp.path();

    if let Some(manifest) = &snapshot.manifest_toml {
        std::fs::write(root.join("kayo.toml"), manifest)
            .map_err(|e| format!("failed to write snapshot kayo.toml: {e}"))?;
    }
    for (rel, contents) in &snapshot.files {
        let dest = root.join(rel);
        if let Some(parent) = dest.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create snapshot parent dir for `{rel}`: {e}"))?;
        }
        std::fs::write(&dest, contents)
            .map_err(|e| format!("failed to write snapshot file `{rel}`: {e}"))?;
    }

    let entry_path = root.join(&snapshot.entry_rel);
    let (_, core) = super::load_and_elaborate_with_overrides_confined(
        &entry_path,
        &BTreeMap::new(),
        Some(root),
    )
    .map_err(|e| format!("failed to elaborate snapshot `{}`: {e}", snapshot.entry_rel))?;

    if let Some(m) = machine {
        let reloaded = machine_exec_digest(&core, m)
            .map_err(|e| format!("failed to compute exec digest for machine `{m}`: {e}"))?;
        if reloaded != snapshot.machine_exec_digest {
            return Err(format!(
                "snapshot digest mismatch for machine `{m}`: expected `{}`, reloaded `{reloaded}`",
                snapshot.machine_exec_digest
            ));
        }
    } else {
        let mut matched = false;
        for m in &core.machines {
            if let Ok(d) = machine_exec_digest(&core, &m.name)
                && d == snapshot.machine_exec_digest
            {
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(format!(
                "snapshot digest mismatch: no machine in reloaded spec matches `{}`",
                snapshot.machine_exec_digest
            ));
        }
    }
    Ok(core)
}

/// Replay metadata embedded under `#meta.kayo.replay` in an ADR-015 ITF trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayItfMeta {
    /// Machine name (instance name or unique generic machine source name).
    pub machine: String,
    /// Executable-only BLAKE3 hex digest from [`machine_exec_digest`].
    pub machine_digest: String,
    /// Initial tape values passed to [`MachineTraceRecorder::record`].
    pub init_tapes: BTreeMap<String, Val>,
    /// Optional initial typestate variant name (`None` for stateless machines or default start).
    pub init_state: Option<String>,
    /// Normative execution limits governing the recorded run.
    pub limits: NormativeLimits,
    /// Ordered sequence of actions replayed against the machine.
    pub actions: Vec<ReplayAction>,
    /// Optional recorded Wasm hook cassettes keyed by hook name.
    pub hooks_cassette: BTreeMap<String, HookCassette>,
    /// Optional content digest of the source workspace that produced the trace.
    pub source_digest: Option<String>,
    /// Optional CAS digest of the [`ReplaySpecSnapshot`] blob (`ArtifactKind::ElaboratedCore`).
    pub spec_snapshot_digest: Option<String>,
    /// Optional crash-incarnation epoch boundaries recorded with this replay.
    pub crash_epochs: Vec<ReplayCrashEpoch>,
    /// Optional per-declaration digests embedded for offline O(|decls|) stale-digest diffs.
    pub def_digests: BTreeMap<String, String>,
}

impl ReplayItfMeta {
    /// Constructs [`ReplayItfMeta`] for a run of `machine`, computing [`machine_exec_digest`] and
    /// defaulting `init_state` to the machine's first typestate when `init_state` is `None`.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if `machine` is not declared in `core`.
    pub fn from_run(
        core: &CoreProgram,
        machine: &str,
        init_tapes: BTreeMap<String, Val>,
        init_state: Option<String>,
        limits: NormativeLimits,
        actions: Vec<ReplayAction>,
        hooks_cassette: BTreeMap<String, HookCassette>,
    ) -> Result<Self, LangError> {
        let m = resolve_machine(core, machine)?;
        let machine_digest = machine_exec_digest(core, &m.name)?;
        let init_state = init_state.or_else(|| m.states.first().map(|v| v.name.clone()));
        Ok(Self {
            machine: m.name.clone(),
            machine_digest,
            init_tapes,
            init_state,
            limits,
            actions,
            hooks_cassette,
            source_digest: None,
            spec_snapshot_digest: None,
            crash_epochs: Vec::new(),
            def_digests: BTreeMap::new(),
        })
    }

    /// Attaches a source workspace digest to this replay metadata.
    #[must_use]
    pub fn with_source_digest(mut self, digest: impl Into<String>) -> Self {
        self.source_digest = Some(digest.into());
        self
    }

    /// Attaches the CAS digest of a stored [`ReplaySpecSnapshot`] to this replay metadata.
    #[must_use]
    pub fn with_spec_snapshot_digest(mut self, digest: impl Into<String>) -> Self {
        self.spec_snapshot_digest = Some(digest.into());
        self
    }

    /// Attaches crash/reboot epoch boundaries to this replay metadata.
    #[must_use]
    pub fn with_crash_epochs(mut self, epochs: Vec<ReplayCrashEpoch>) -> Self {
        self.crash_epochs = epochs;
        self
    }

    /// Attaches per-declaration digests for O(|decls|) stale-digest diagnostics.
    #[must_use]
    pub fn with_def_digests(mut self, def_digests: BTreeMap<String, String>) -> Self {
        self.def_digests = def_digests;
        self
    }

    /// Extracts every recorded [`HookCassette`] from `hooks` (for hooks recorded under
    /// [`kayo_hooks::TapeMode::FullCassette`]).
    #[must_use]
    pub fn extract_hook_cassettes(hooks: &WasmHooks) -> BTreeMap<String, HookCassette> {
        let mut out = BTreeMap::new();
        for (name, runtime) in hooks {
            if let Some(cassette) = runtime
                .hook_tape()
                .and_then(SharedHookTape::cassette)
            {
                out.insert(name.clone(), cassette);
            }
        }
        out
    }
}

/// Failure while validating or replaying `#meta.kayo.replay` from an ITF trace.
#[derive(Debug, Error)]
pub enum ReplayError {
    /// The JSON document is not a valid ADR-015 ITF trace with `#meta.kayo.replay`.
    #[error("malformed replay ITF: {0}")]
    Malformed(String),
    /// `#meta.kayo.replay.schema` is not [`REPLAY_SCHEMA_V1`] or [`REPLAY_SCHEMA_V2`].
    #[error(
        "unsupported replay schema `{found}` (expected `{REPLAY_SCHEMA_V1}` or `{REPLAY_SCHEMA_V2}`)"
    )]
    UnsupportedSchema {
        /// Schema string found in the trace.
        found: String,
    },
    /// The recorded machine does not exist in the target specification.
    #[error("unknown machine `{machine}`")]
    UnknownMachine {
        /// Machine name recorded in `#meta.kayo.replay`.
        machine: String,
    },
    /// Executable-only machine digest differs from the current specification.
    #[error(
        "stale replay digest for machine `{machine}`: recorded `{recorded}`, current `{current}`{}",
        format_stale_diff(diff.as_deref())
    )]
    StaleDigest {
        /// Machine name.
        machine: String,
        /// Digest recorded in `#meta.kayo.replay.machine_digest`.
        recorded: String,
        /// Executable-only digest computed for the current specification.
        current: String,
        /// Optional O(|decls|) declaration-level diff when a snapshot or `def_digests` is
        /// available.
        diff: Option<Box<DeclDigestDiff>>,
    },
    /// Recorded `init_state` is invalid for the target machine.
    #[error("invalid init_state `{state}` for machine `{machine}`: {detail}")]
    InvalidInitState {
        /// Machine name.
        machine: String,
        /// State variant name recorded in `#meta.kayo.replay.init_state`.
        state: String,
        /// Explanation of why `state` cannot initialize `machine`.
        detail: String,
    },
    /// A recorded ITF value failed type-directed decoding.
    #[error("failed to decode `{context}`: {detail}")]
    DecodeValue {
        /// Tape name or rule argument location.
        context: String,
        /// Decoder error message.
        detail: String,
    },
    /// A recorded hook cassette could not be decoded.
    #[error("failed to decode cassette for hook `{hook}`: {detail}")]
    CassetteDecode {
        /// Hook name.
        hook: String,
        /// Decoding failure description.
        detail: String,
    },
    /// A hook named in `hooks_cassette` was not supplied via `wasm_hooks`.
    #[error("missing Wasm hook runtime for recorded cassette `{hook}`")]
    MissingHook {
        /// Hook name.
        hook: String,
    },
    /// Rebuilding a Wasm hook runtime to attach a replay cassette failed.
    #[error("failed to initialize replay runtime for hook `{hook}`: {detail}")]
    HookRuntime {
        /// Hook name.
        hook: String,
        /// Runtime error message.
        detail: String,
    },
    /// Replayed hook calls diverged from the recorded cassette.
    #[error("hook `{hook}` cassette replay mismatch: {mismatch}")]
    HookReplayMismatch {
        /// Hook name.
        hook: String,
        /// First recorded mismatch.
        #[source]
        mismatch: Box<TapeMismatch>,
    },
    /// Specification elaboration or resealing failed.
    #[error("language error: {0}")]
    Lang(#[source] Box<LangError>),
    /// Replayed trace produced a different number of states than recorded.
    #[error("state count mismatch: recorded {recorded} state(s), replayed {replayed} state(s)")]
    StateCountMismatch {
        /// Number of states in the recorded ITF file.
        recorded: usize,
        /// Number of states produced by replay.
        replayed: usize,
    },
    /// Replayed state at `step` differed from the recorded ITF state.
    #[error("state mismatch at step {step}")]
    StateMismatch {
        /// Zero-based step index of the first diverging state.
        step: usize,
        /// Recorded ITF state object.
        recorded: Box<Value>,
        /// Replayed ITF state object.
        replayed: Box<Value>,
    },
    /// Replayed trace termination reason differed from `#meta.kayo.end`.
    #[error("trace end mismatch: recorded {recorded}, replayed {replayed}")]
    EndMismatch {
        /// Recorded `#meta.kayo.end` object.
        recorded: Box<Value>,
        /// Replayed `#meta.kayo.end` object.
        replayed: Box<Value>,
    },
}

impl ReplayError {
    /// Stable kebab-case classification of this replay failure for JSON output.
    #[must_use]
    pub const fn kind(&self) -> &'static str {
        match self {
            Self::Malformed(_) => "malformed",
            Self::UnsupportedSchema { .. } => "unsupported-schema",
            Self::UnknownMachine { .. } => "unknown-machine",
            Self::StaleDigest { .. } => "stale-digest",
            Self::InvalidInitState { .. } => "invalid-init-state",
            Self::DecodeValue { .. } => "decode-value",
            Self::CassetteDecode { .. } => "cassette-decode",
            Self::MissingHook { .. } => "missing-hook",
            Self::HookRuntime { .. } => "hook-runtime",
            Self::HookReplayMismatch { .. } => "hook-replay-mismatch",
            Self::Lang(_) => "lang-error",
            Self::StateCountMismatch { .. } => "state-count-mismatch",
            Self::StateMismatch { .. } => "state-mismatch",
            Self::EndMismatch { .. } => "end-mismatch",
        }
    }
}

impl From<LangError> for ReplayError {
    fn from(err: LangError) -> Self {
        Self::Lang(Box::new(err))
    }
}

fn format_stale_diff(diff: Option<&DeclDigestDiff>) -> String {
    match diff {
        Some(d) if !d.is_empty() => format!(" ({d})"),
        _ => String::new(),
    }
}

fn float_from_bits(width: FloatWidth, bits: u64) -> Result<Val, String> {
    let args = [Val::Int(IntWidth::U64, bits.into())];
    match eval_float_qual(BuiltinOp::FloatFromBits(width), &args) {
        Some(EvalFlow::Ok(val)) => Ok(val),
        _ => Err(format!("{bits:#x} is not a float")),
    }
}

fn is_hex(text: &str) -> bool {
    text.bytes().all(|b| b.is_ascii_hexdigit())
}

fn decode_hex_bytes(digits: &str) -> Result<Vec<u8>, String> {
    if !is_hex(digits) || !digits.len().is_multiple_of(2) {
        return Err(format!("invalid hex byte string `{digits}`"));
    }
    (0..digits.len())
        .step_by(2)
        .map(|i| {
            u8::from_str_radix(&digits[i..i + 2], 16)
                .map_err(|_| format!("invalid hex byte `{}`", &digits[i..i + 2]))
        })
        .collect()
}

/// Decodes a value of type `ty` from the canonical ADR-015 ITF encoding produced by
/// [`itf_value`] / [`itf_values`].
///
/// # Errors
///
/// Returns a human-readable mismatch description if `value` does not conform to `ty`.
#[expect(clippy::too_many_lines, reason = "one arm per Core-IR TypeExpr")]
pub fn decode_itf_value(core: &CoreProgram, ty: &TypeExpr, value: &Value) -> Result<Val, String> {
    let mismatch = || format!("{value} is not a value of {ty:?}");
    let array = |v: &Value| v.as_array().cloned().ok_or_else(mismatch);
    let payload = || (value["tag"].as_str().unwrap_or(""), &value["value"]);
    let bits = |expected_tag: &str| {
        if value["tag"].as_str() != Some(expected_tag) {
            return Err(mismatch());
        }
        let digits = value["bits"].as_str().and_then(|b| b.strip_prefix("0x"));
        digits
            .filter(|b| is_hex(b))
            .and_then(|b| u64::from_str_radix(b, 16).ok())
            .ok_or_else(mismatch)
    };
    let decimal = || value["#bigint"].as_str().ok_or_else(mismatch);
    Ok(match ty {
        TypeExpr::MachineStates(machine, _) => {
            let val = decode_itf_value(core, machine, value)?;
            check_runtime_state_set(&val, ty, core)?;
            val
        }
        TypeExpr::Unit if *value == json!({ "#tup": [] }) => Val::Unit,
        TypeExpr::Bool => Val::Bool(value.as_bool().ok_or_else(mismatch)?),
        TypeExpr::Int => Val::Z(decimal()?.parse().map_err(|()| mismatch())?),
        TypeExpr::U256 => Val::U256(KayoU256::from_str_radix(decimal()?, 10).ok_or_else(mismatch)?),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            let n: i128 = decimal()?.parse().map_err(|_| mismatch())?;
            let in_range = match ty {
                TypeExpr::U8 => u8::try_from(n).is_ok(),
                TypeExpr::U16 => u16::try_from(n).is_ok(),
                TypeExpr::U32 => u32::try_from(n).is_ok(),
                TypeExpr::I64 => i64::try_from(n).is_ok(),
                _ => u64::try_from(n).is_ok(),
            };
            if !in_range {
                return Err(mismatch());
            }
            Val::Int(IntWidth::from_type(ty), n)
        }
        TypeExpr::F32 => {
            let bits = u32::try_from(bits("F32")?).map_err(|_| mismatch())?;
            float_from_bits(FloatWidth::F32, bits.into())?
        }
        TypeExpr::F64 => float_from_bits(FloatWidth::F64, bits("F64")?)?,
        TypeExpr::Str => Val::str(value.as_str().ok_or_else(mismatch)?.to_owned()),
        TypeExpr::Bytes => {
            if value["tag"].as_str() != Some("Bytes") {
                return Err(mismatch());
            }
            let digits = value["value"].as_str().ok_or_else(mismatch)?;
            let bytes = decode_hex_bytes(digits).map_err(|_| mismatch())?;
            Val::Bytes(bytes.into())
        }
        TypeExpr::Option(t) => match payload() {
            ("Some", v) => Val::Some(Box::new(decode_itf_value(core, t, v)?)),
            ("None", _) => Val::None,
            _ => return Err(mismatch()),
        },
        TypeExpr::Result(t, e) => match payload() {
            ("Ok", v) => Val::Ok(Box::new(decode_itf_value(core, t, v)?)),
            ("Err", v) => Val::Err(Box::new(decode_itf_value(core, e, v)?)),
            _ => return Err(mismatch()),
        },
        TypeExpr::Tuple(a, b, _) => match &array(&value["#tup"])?[..] {
            [x, y] => Val::Tuple(
                Box::new(decode_itf_value(core, a, x)?),
                Box::new(decode_itf_value(core, b, y)?),
            ),
            _ => return Err(mismatch()),
        },
        TypeExpr::List(t) => {
            let items = array(value)?;
            let items = items.iter().map(|v| decode_itf_value(core, t, v));
            Val::List(items.collect::<Result<Vec<_>, _>>()?.into())
        }
        TypeExpr::Set(t) => {
            let items = array(&value["#set"])?;
            Val::set(
                items
                    .iter()
                    .map(|v| decode_itf_value(core, t, v))
                    .collect::<Result<_, _>>()?,
            )
        }
        TypeExpr::Map(k, v) => {
            let entries = array(&value["#map"])?;
            let entry = |entry: &Value| match entry.as_array().map(Vec::as_slice) {
                Some([ek, ev]) => Ok((
                    decode_itf_value(core, k, ek)?,
                    decode_itf_value(core, v, ev)?,
                )),
                _ => Err(mismatch()),
            };
            let entries = entries.iter().map(entry);
            Val::Map(entries.collect::<Result<BTreeMap<_, _>, String>>()?.into())
        }
        TypeExpr::Named(name, args) => {
            if let Some(s) = core.structs.iter().find(|s| s.name == *name) {
                let params = s.generic_param_names();
                let field = |f: &str, ty: &TypeExpr| {
                    decode_itf_value(core, &member_type(ty, &params, args), &value[f])
                };
                let fields = s
                    .fields
                    .iter()
                    .map(|f| Ok((f.name.clone(), field(&f.name, &f.ty)?)));
                return Ok(Val::structure(
                    name.clone(),
                    fields.collect::<Result<_, String>>()?,
                ));
            }
            let e = core
                .enums
                .iter()
                .find(|e| e.name == *name)
                .ok_or_else(mismatch)?;
            decode_itf_variant(core, name, &e.variants, (&e.generic_param_names(), args), value)?
        }
        _ => return Err(mismatch()),
    })
}

/// Decodes a tagged enum or machine typestate variant from the canonical ADR-015 ITF encoding.
///
/// # Errors
///
/// Returns a human-readable mismatch description if `value` does not match any variant in
/// `variants`.
pub fn decode_itf_variant(
    core: &CoreProgram,
    owner: &str,
    variants: &[VariantDecl],
    (params, args): (&[String], &[TypeExpr]),
    value: &Value,
) -> Result<Val, String> {
    let mismatch = || format!("{value} is not a variant of {owner}");
    let variant = variants
        .iter()
        .find(|v| value["tag"].as_str() == Some(&v.name))
        .ok_or_else(mismatch)?;
    let member = |ty: &TypeExpr, v: &Value| decode_itf_value(core, &member_type(ty, params, args), v);
    let (owner, name, payload) = (owner.to_owned(), variant.name.clone(), &value["value"]);
    Ok(match &variant.kind {
        VariantKind::Unit => Val::ctor(owner, name, Vec::new()),
        VariantKind::Tuple(tys) => {
            let items = match (&tys[..], payload["#tup"].as_array()) {
                ([ty], _) => vec![member(ty, payload)?],
                (tys, Some(items)) if items.len() == tys.len() => tys
                    .iter()
                    .zip(items)
                    .map(|(ty, v)| member(ty, v))
                    .collect::<Result<_, _>>()?,
                _ => return Err(mismatch()),
            };
            Val::ctor(owner, name, items)
        }
        VariantKind::Struct(fields) => {
            let fields = fields
                .iter()
                .map(|f| Ok((f.name.clone(), member(&f.ty, &payload[&f.name])?)));
            Val::ctor_struct(owner, name, fields.collect::<Result<_, String>>()?)
        }
    })
}

pub(crate) fn resolve_machine<'a>(
    core: &'a CoreProgram,
    machine: &str,
) -> Result<&'a CoreMachine, LangError> {
    if let Some(exact) = core.machines.iter().find(|m| m.name == machine) {
        return Ok(exact);
    }
    let mut instances = core.machines.iter().filter(|m| m.source_name() == machine);
    if let (Some(only), None) = (instances.next(), instances.next()) {
        return Ok(only);
    }
    Err(LangError::refusal(
        "unknown-machine",
        Span::default(),
        format!("unknown machine `{machine}`"),
    ))
}

const fn is_non_exec_namespace(ns: DeclNamespace) -> bool {
    matches!(
        ns,
        DeclNamespace::Law
            | DeclNamespace::LawGroup
            | DeclNamespace::Refinement
            | DeclNamespace::Relation
            | DeclNamespace::Query
            | DeclNamespace::Tapes
            | DeclNamespace::Tokens
    )
}

const fn is_interface_only_namespace(ns: DeclNamespace) -> bool {
    matches!(ns, DeclNamespace::Effect | DeclNamespace::Abi)
}

/// Computes the canonical executable-only BLAKE3 hex digest of `machine` in `core`.
///
/// Covers `machine` itself plus every transitively reachable executable declaration (`fn`s,
/// `struct`s, `enum`s, `const`s, `grammar`s, `mapping`s, nested `machine`s, and `effect`/`abi`
/// *signatures*), while explicitly excluding `effect` `law`s, `abi` `law`s, and top-level `law`s.
/// Editing an `effect` law therefore preserves this digest, whereas editing the machine, any
/// helper function, type, constant, grammar, or `effect` signature changes it.
///
/// # Errors
///
/// Returns [`LangError`] if `machine` is not declared in `core`.
pub fn machine_exec_digest(core: &CoreProgram, machine: &str) -> Result<String, LangError> {
    let resolved = resolve_machine(core, machine)?;
    let table = core.digest_table();
    let root: DeclKey = (DeclNamespace::Machine, resolved.name.clone());
    if !table.defs.contains_key(&root) {
        return Err(LangError::refusal(
            "unknown-machine",
            Span::default(),
            format!("machine `{}` missing from digest table", resolved.name),
        ));
    }

    let exec_edges = EdgeSet::IFACE
        | EdgeSet::SEM
        | EdgeSet::CONFORM
        | EdgeSet::EFFECT
        | EdgeSet::HOOK_IFACE
        | EdgeSet::HOOK_EXEC
        | EdgeSet::INST_TEMPLATE
        | EdgeSet::INST_ARG;
    let iface_edges = EdgeSet::IFACE
        | EdgeSet::SEM
        | EdgeSet::CONFORM
        | EdgeSet::INST_TEMPLATE
        | EdgeSet::INST_ARG;

    let mut visited: BTreeSet<DeclKey> = BTreeSet::new();
    let mut stack: Vec<DeclKey> = vec![root.clone()];
    visited.insert(root.clone());

    while let Some(key) = stack.pop() {
        let mask = if is_interface_only_namespace(key.0) {
            iface_edges
        } else {
            exec_edges
        };
        let Some(deps) = table.typed_deps.get(&key) else {
            continue;
        };
        for (dep, edges) in deps {
            if is_non_exec_namespace(dep.0) || !edges.intersects(mask) {
                continue;
            }
            if table.defs.contains_key(dep) && visited.insert(dep.clone()) {
                stack.push(dep.clone());
            }
        }
    }

    let mut sink = CanonSink::with_version(DOMAIN_MACHINE_EXEC_DIGEST, CANON_CORE_VERSION);
    root.canon_encode(&mut sink);
    sink.write_usize(visited.len());
    for key in &visited {
        key.canon_encode(&mut sink);
        if let Some(def) = table.defs.get(key) {
            if is_interface_only_namespace(key.0) {
                sink.write_tag(0);
                sink.write_digest(&def.interface);
            } else {
                sink.write_tag(1);
                sink.write_digest(&def.semantic);
            }
        }
    }
    Ok(sink.finish().to_string())
}

fn encode_replay_action(action: &ReplayAction) -> Value {
    match action {
        ReplayAction::Invoke { rule, args } => json!({
            "kind": "invoke",
            "rule": rule,
            "args": itf_values(args),
        }),
        ReplayAction::Resume => json!({
            "kind": "resume",
        }),
        ReplayAction::ResumeSteps { max_steps } => json!({
            "kind": "resume",
            "max_steps": max_steps,
        }),
    }
}

pub(crate) fn encode_replay_meta(replay: &ReplayItfMeta) -> Value {
    let init_tapes: Map<String, Value> = replay
        .init_tapes
        .iter()
        .map(|(k, v)| (k.clone(), itf_value(v)))
        .collect();
    let actions: Vec<Value> = replay.actions.iter().map(encode_replay_action).collect();
    let schema = if replay
        .actions
        .iter()
        .any(|a| matches!(a, ReplayAction::ResumeSteps { .. }))
    {
        REPLAY_SCHEMA_V2
    } else {
        REPLAY_SCHEMA_V1
    };
    let mut obj = Map::new();
    obj.insert("schema".to_owned(), json!(schema));
    obj.insert("machine".to_owned(), json!(replay.machine));
    obj.insert("machine_digest".to_owned(), json!(replay.machine_digest));
    obj.insert("init_tapes".to_owned(), Value::Object(init_tapes));
    if let Some(state) = &replay.init_state {
        obj.insert("init_state".to_owned(), json!(state));
    }
    obj.insert(
        "limits".to_owned(),
        json!({
            "call_fuel": replay.limits.call_fuel,
            "max_steps": replay.limits.machine_steps,
            "call_depth": replay.limits.call_depth,
        }),
    );
    obj.insert("actions".to_owned(), Value::Array(actions));
    if !replay.hooks_cassette.is_empty() {
        let cassettes: Map<String, Value> = replay
            .hooks_cassette
            .iter()
            .map(|(hook, cassette)| (hook.clone(), Value::String(lowercase_hex(&cassette.encode()))))
            .collect();
        obj.insert("hooks_cassette".to_owned(), Value::Object(cassettes));
    }
    if let Some(src_digest) = &replay.source_digest {
        obj.insert("source_digest".to_owned(), json!(src_digest));
    }
    if let Some(snap_digest) = &replay.spec_snapshot_digest {
        obj.insert("spec_snapshot_digest".to_owned(), json!(snap_digest));
    }
    if !replay.crash_epochs.is_empty() {
        obj.insert("crash_epochs".to_owned(), json!(replay.crash_epochs));
    }
    if !replay.def_digests.is_empty() {
        obj.insert("def_digests".to_owned(), json!(replay.def_digests));
    }
    Value::Object(obj)
}

/// Exports `trace` as a standard ADR-015 ITF JSON object with `#meta.kayo.replay` embedded.
#[must_use]
pub fn export_replay_itf_json(trace: &MachineTraceRecorder, replay: &ReplayItfMeta) -> Value {
    kayo_par::with_worker_stack(|| {
        let mut itf = export_trace_to_itf_json(trace);
        if let Some(kayo) = itf
            .get_mut("#meta")
            .and_then(Value::as_object_mut)
            .and_then(|meta| meta.get_mut("kayo"))
            .and_then(Value::as_object_mut)
        {
            kayo.insert("replay".to_owned(), encode_replay_meta(replay));
        }
        itf
    })
}

/// Exports `trace` with `#meta.kayo.replay` as ITF JSON text.
///
/// # Errors
///
/// Returns the [`serde_json::Error`] of a failed serialization.
pub fn export_replay_itf_string(
    trace: &MachineTraceRecorder,
    replay: &ReplayItfMeta,
) -> Result<String, serde_json::Error> {
    let value = export_replay_itf_json(trace, replay);
    kayo_par::with_worker_stack(|| serde_json::to_string(&value))
}

fn rule_params(rule: &RuleDecl) -> Vec<(&str, &TypeExpr)> {
    rule.input
        .iter()
        .chain(&rule.extra_inputs)
        .map(|(name, ty)| (name.as_str(), ty))
        .collect()
}

fn is_input_rule(rule: &RuleDecl) -> bool {
    rule.has_input_parens || rule.input.is_some()
}

fn decode_limits(replay: &Map<String, Value>) -> Result<NormativeLimits, ReplayError> {
    let Some(limits_val) = replay.get("limits") else {
        return Ok(NormativeLimits::DEFAULT);
    };
    let limits = limits_val
        .as_object()
        .ok_or_else(|| ReplayError::Malformed("`#meta.kayo.replay.limits` must be an object".to_owned()))?;
    let call_fuel = match limits.get("call_fuel") {
        Some(v) => v.as_u64().ok_or_else(|| {
            ReplayError::Malformed("`limits.call_fuel` must be a non-negative integer".to_owned())
        })?,
        None => NormativeLimits::DEFAULT_CALL_FUEL,
    };
    let machine_steps = match limits.get("max_steps") {
        Some(v) => v.as_u64().ok_or_else(|| {
            ReplayError::Malformed("`limits.max_steps` must be a non-negative integer".to_owned())
        })?,
        None => NormativeLimits::DEFAULT_MACHINE_STEPS,
    };
    let call_depth = match limits.get("call_depth") {
        Some(v) => {
            let raw = v.as_u64().ok_or_else(|| {
                ReplayError::Malformed(
                    "`limits.call_depth` must be a non-negative integer".to_owned(),
                )
            })?;
            usize::try_from(raw).map_err(|_| {
                ReplayError::Malformed("`limits.call_depth` overflows usize".to_owned())
            })?
        }
        None => NormativeLimits::DEFAULT_CALL_DEPTH,
    };
    Ok(NormativeLimits {
        machine_steps,
        call_depth,
        call_fuel,
    })
}

fn decode_init_tapes(
    core: &CoreProgram,
    machine: &CoreMachine,
    replay: &Map<String, Value>,
) -> Result<BTreeMap<String, Val>, ReplayError> {
    let raw = replay
        .get("init_tapes")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            ReplayError::Malformed("`#meta.kayo.replay.init_tapes` must be an object".to_owned())
        })?;
    let known_tapes: BTreeSet<&str> = machine.tapes.iter().map(|t| t.name.as_str()).collect();
    for key in raw.keys() {
        if !known_tapes.contains(key.as_str()) {
            return Err(ReplayError::Malformed(format!(
                "unknown tape `{key}` in `init_tapes` for machine `{}`",
                machine.name
            )));
        }
    }
    let mut out = BTreeMap::new();
    for tape in &machine.tapes {
        let val_json = raw.get(&tape.name).ok_or_else(|| {
            ReplayError::Malformed(format!(
                "missing tape `{}` in `init_tapes` for machine `{}`",
                tape.name, machine.name
            ))
        })?;
        let val = decode_itf_value(core, &tape.ty, val_json).map_err(|detail| {
            ReplayError::DecodeValue {
                context: format!("init_tapes.{}", tape.name),
                detail,
            }
        })?;
        out.insert(tape.name.clone(), val);
    }
    Ok(out)
}

/// Validates `init_state` for `machine` and, when a non-default unit typestate variant is
/// selected, reseals `core` with that variant swapped into position `0`.
///
/// Rejects non-unit typestate variants even when they appear at index `0`.
///
/// # Errors
///
/// Returns [`ReplayError::InvalidInitState`] if `machine` is stateless, `init_state` is unknown,
/// or `init_state` is not a unit variant; returns [`ReplayError::Lang`] if resealing fails.
pub fn prepare_core_for_init_state<'a>(
    core: &'a CoreProgram,
    machine: &CoreMachine,
    init_state: Option<&str>,
) -> Result<Cow<'a, CoreProgram>, ReplayError> {
    let Some(state_name) = init_state.filter(|s| !s.is_empty()) else {
        return Ok(Cow::Borrowed(core));
    };
    if machine.states.is_empty() {
        return Err(ReplayError::InvalidInitState {
            machine: machine.name.clone(),
            state: state_name.to_owned(),
            detail: "machine is stateless".to_owned(),
        });
    }
    let Some(idx) = machine.states.iter().position(|v| v.name == state_name) else {
        return Err(ReplayError::InvalidInitState {
            machine: machine.name.clone(),
            state: state_name.to_owned(),
            detail: "state variant not declared on machine".to_owned(),
        });
    };
    if !matches!(machine.states[idx].kind, VariantKind::Unit) {
        return Err(ReplayError::InvalidInitState {
            machine: machine.name.clone(),
            state: state_name.to_owned(),
            detail: "only unit typestate variants can be selected as `init_state`".to_owned(),
        });
    }
    if idx == 0 {
        return Ok(Cow::Borrowed(core));
    }
    let machine_name = machine.name.clone();
    let resealed = core.try_reseal(|d| {
        for m in d.machines.iter_mut().filter(|m| m.name == machine_name) {
            m.states.swap(0, idx);
        }
    })?;
    Ok(Cow::Owned(resealed))
}

fn decode_actions(
    core: &CoreProgram,
    machine: &CoreMachine,
    replay: &Map<String, Value>,
) -> Result<Vec<ReplayAction>, ReplayError> {
    let raw_actions = replay
        .get("actions")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            ReplayError::Malformed("`#meta.kayo.replay.actions` must be an array".to_owned())
        })?;
    let mut actions = Vec::with_capacity(raw_actions.len());
    for (idx, item) in raw_actions.iter().enumerate() {
        let obj = item.as_object().ok_or_else(|| {
            ReplayError::Malformed(format!("action at index {idx} must be an object"))
        })?;
        let kind = match obj.get("kind").and_then(Value::as_str) {
            Some(k) => k,
            None if obj.contains_key("rule") => "invoke",
            None => {
                return Err(ReplayError::Malformed(format!(
                    "action at index {idx} missing `kind`"
                )));
            }
        };
        match kind {
            "resume" => match obj.get("max_steps") {
                None | Some(Value::Null) => actions.push(ReplayAction::Resume),
                Some(v) => {
                    let max_steps = v.as_u64().ok_or_else(|| {
                        ReplayError::Malformed(format!(
                            "resume action at index {idx} `max_steps` must be a non-negative integer"
                        ))
                    })?;
                    actions.push(ReplayAction::ResumeSteps { max_steps });
                }
            },
            "invoke" => {
                let rule_name = obj.get("rule").and_then(Value::as_str).ok_or_else(|| {
                    ReplayError::Malformed(format!(
                        "invoke action at index {idx} missing string `rule`"
                    ))
                })?;
                let raw_args = obj
                    .get("args")
                    .and_then(Value::as_array)
                    .ok_or_else(|| {
                        ReplayError::Malformed(format!(
                            "invoke action `{rule_name}` at index {idx} missing array `args`"
                        ))
                    })?;
                let rule = machine
                    .rules
                    .iter()
                    .find(|r| r.name == rule_name && is_input_rule(r))
                    .ok_or_else(|| {
                        ReplayError::Malformed(format!(
                            "unknown input rule `{rule_name}` on machine `{}`",
                            machine.name
                        ))
                    })?;
                let params = rule_params(rule);
                if params.len() != raw_args.len() {
                    return Err(ReplayError::Malformed(format!(
                        "input rule `{rule_name}` expects {} argument(s), got {}",
                        params.len(),
                        raw_args.len()
                    )));
                }
                let mut decoded_args = Vec::with_capacity(params.len());
                for ((pname, pty), raw_arg) in params.into_iter().zip(raw_args) {
                    let val = decode_itf_value(core, pty, raw_arg).map_err(|detail| {
                        ReplayError::DecodeValue {
                            context: format!("actions[{idx}]({rule_name}).{pname}"),
                            detail,
                        }
                    })?;
                    decoded_args.push(val);
                }
                actions.push(ReplayAction::Invoke {
                    rule: rule_name.to_owned(),
                    args: decoded_args,
                });
            }
            other => {
                return Err(ReplayError::Malformed(format!(
                    "unknown action kind `{other}` at index {idx}"
                )));
            }
        }
    }
    Ok(actions)
}

fn decode_hooks_cassette(
    replay: &Map<String, Value>,
) -> Result<BTreeMap<String, HookCassette>, ReplayError> {
    let Some(raw) = replay.get("hooks_cassette") else {
        return Ok(BTreeMap::new());
    };
    if raw.is_null() {
        return Ok(BTreeMap::new());
    }
    let obj = raw.as_object().ok_or_else(|| {
        ReplayError::Malformed("`#meta.kayo.replay.hooks_cassette` must be an object".to_owned())
    })?;
    let mut cassettes = BTreeMap::new();
    for (hook, val) in obj {
        let hex_str = val.as_str().ok_or_else(|| ReplayError::CassetteDecode {
            hook: hook.clone(),
            detail: "cassette value must be a hex string".to_owned(),
        })?;
        let bytes = decode_hex_bytes(hex_str).map_err(|detail| ReplayError::CassetteDecode {
            hook: hook.clone(),
            detail,
        })?;
        let cassette = HookCassette::decode(&bytes).map_err(|source| ReplayError::CassetteDecode {
            hook: hook.clone(),
            detail: source.to_string(),
        })?;
        cassettes.insert(hook.clone(), cassette);
    }
    Ok(cassettes)
}

pub(crate) fn build_replay_hooks(
    cassettes: BTreeMap<String, HookCassette>,
    wasm_hooks: Option<&WasmHooks>,
) -> Result<(WasmHooks, bool), ReplayError> {
    if cassettes.is_empty() {
        return Ok((wasm_hooks.cloned().unwrap_or_default(), false));
    }
    let provided = wasm_hooks;
    let mut out: WasmHooks = provided.cloned().unwrap_or_default();
    for (hook, cassette) in cassettes {
        let base_rt = provided
            .and_then(|hooks| hooks.get(&hook))
            .ok_or_else(|| ReplayError::MissingHook { hook: hook.clone() })?;
        let mut replay_rt =
            WasmHookRuntime::from_wasm_bytes(base_rt.wasm_bytes(), *base_rt.pool_config())
                .map_err(|err| ReplayError::HookRuntime {
                    hook: hook.clone(),
                    detail: err.to_string(),
                })?;
        replay_rt.set_hook_tape(SharedHookTape::replaying(cassette));
        out.insert(hook, Arc::new(replay_rt));
    }
    Ok((out, true))
}

fn verify_replayed_itf(
    replayed: &MachineTraceRecorder,
    recorded_itf: &Value,
) -> Result<(), ReplayError> {
    let replayed_itf = export_trace_to_itf_json(replayed);
    let recorded_states = recorded_itf
        .get("states")
        .and_then(Value::as_array)
        .ok_or_else(|| ReplayError::Malformed("missing top-level `states` array".to_owned()))?;
    let replayed_states = replayed_itf
        .get("states")
        .and_then(Value::as_array)
        .ok_or_else(|| ReplayError::Malformed("replayed trace missing `states`".to_owned()))?;

    if recorded_states.len() != replayed_states.len() {
        return Err(ReplayError::StateCountMismatch {
            recorded: recorded_states.len(),
            replayed: replayed_states.len(),
        });
    }
    for (step, (rec, rep)) in recorded_states.iter().zip(replayed_states).enumerate() {
        if rec != rep {
            return Err(ReplayError::StateMismatch {
                step,
                recorded: Box::new(rec.clone()),
                replayed: Box::new(rep.clone()),
            });
        }
    }

    if let Some(recorded_end) = recorded_itf["#meta"]["kayo"].get("end") {
        let replayed_end = &replayed_itf["#meta"]["kayo"]["end"];
        if recorded_end != replayed_end {
            return Err(ReplayError::EndMismatch {
                recorded: Box::new(recorded_end.clone()),
                replayed: Box::new(replayed_end.clone()),
            });
        }
    }
    Ok(())
}

/// Validates and deterministically replays an ADR-015 ITF trace containing `#meta.kayo.replay`
/// against `core`, verifying the executable-only machine digest, optional Wasm hook cassettes,
/// every recorded state, and the trace end reason.
///
/// # Errors
///
/// Returns [`ReplayError`] if the trace is malformed, uses an unsupported schema, has a stale
/// executable digest, fails value/cassette decoding, fails hook replay, or diverges from the
/// recorded states or end reason.
pub fn replay_itf_trace(
    core: &CoreProgram,
    itf: &Value,
    wasm_hooks: Option<&WasmHooks>,
) -> Result<MachineTraceRecorder, ReplayError> {
    replay_itf_trace_with_snapshot(core, itf, wasm_hooks, None)
}

fn extract_inline_def_digests(replay: &Map<String, Value>) -> Option<BTreeMap<String, String>> {
    let obj = replay.get("def_digests")?.as_object()?;
    let mut out = BTreeMap::new();
    for (k, v) in obj {
        if let Some(s) = v.as_str() {
            out.insert(k.clone(), s.to_owned());
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Same as [`replay_itf_trace`], supplying an optional [`ReplaySpecSnapshot`] so that
/// [`ReplayError::StaleDigest`] reports an O(|decls|) structural [`DeclDigestDiff`].
///
/// # Errors
///
/// Same as [`replay_itf_trace`].
pub fn replay_itf_trace_with_snapshot(
    core: &CoreProgram,
    itf: &Value,
    wasm_hooks: Option<&WasmHooks>,
    snapshot: Option<&ReplaySpecSnapshot>,
) -> Result<MachineTraceRecorder, ReplayError> {
    if itf["#meta"]["format"].as_str() != Some("ITF") {
        return Err(ReplayError::Malformed(
            "expected `#meta.format == \"ITF\"`".to_owned(),
        ));
    }
    let replay = itf["#meta"]["kayo"]["replay"]
        .as_object()
        .ok_or_else(|| ReplayError::Malformed("missing `#meta.kayo.replay` object".to_owned()))?;
    let schema = replay
        .get("schema")
        .and_then(Value::as_str)
        .ok_or_else(|| ReplayError::Malformed("missing `#meta.kayo.replay.schema`".to_owned()))?;
    if schema != REPLAY_SCHEMA_V1 && schema != REPLAY_SCHEMA_V2 {
        return Err(ReplayError::UnsupportedSchema {
            found: schema.to_owned(),
        });
    }

    let machine_name = replay
        .get("machine")
        .and_then(Value::as_str)
        .ok_or_else(|| ReplayError::Malformed("missing `#meta.kayo.replay.machine`".to_owned()))?;
    let recorded_digest = replay
        .get("machine_digest")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            ReplayError::Malformed("missing `#meta.kayo.replay.machine_digest`".to_owned())
        })?;

    let machine = resolve_machine(core, machine_name).map_err(|_| ReplayError::UnknownMachine {
        machine: machine_name.to_owned(),
    })?;
    let current_digest = machine_exec_digest(core, &machine.name)?;
    if current_digest != recorded_digest {
        let diff = snapshot
            .map(|snap| snap.diff_against(core))
            .or_else(|| {
                extract_inline_def_digests(replay)
                    .map(|rec| diff_def_digests(&rec, &collect_def_digests(core)))
            })
            .map(Box::new);
        return Err(ReplayError::StaleDigest {
            machine: machine.name.clone(),
            recorded: recorded_digest.to_owned(),
            current: current_digest,
            diff,
        });
    }

    let init_tapes = decode_init_tapes(core, machine, replay)?;
    let limits = decode_limits(replay)?;
    let actions = decode_actions(core, machine, replay)?;
    let cassettes = decode_hooks_cassette(replay)?;
    let init_state = match replay.get("init_state") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if s.is_empty() => None,
        Some(Value::String(s)) => Some(s.as_str()),
        Some(_) => {
            return Err(ReplayError::Malformed(
                "`#meta.kayo.replay.init_state` must be a string".to_owned(),
            ));
        }
    };
    let effective_core = prepare_core_for_init_state(core, machine, init_state)?;
    let (effective_hooks, verify_cassettes) = build_replay_hooks(cassettes, wasm_hooks)?;

    let trace_actions: Vec<TraceAction<'_>> =
        actions.iter().map(ReplayAction::to_trace_action).collect();
    let replayed = MachineTraceRecorder::record(
        &effective_core,
        &machine.name,
        init_tapes,
        &trace_actions,
        &effective_hooks,
        limits,
    );

    if verify_cassettes
        && let Err(err) = check_hook_replay(&effective_hooks)
    {
        return match err {
            HookReplayError::Mismatch { hook, mismatch } => {
                Err(ReplayError::HookReplayMismatch { hook, mismatch })
            }
            HookReplayError::Lang(lang) => Err(ReplayError::Lang(Box::new(lang))),
            HookReplayError::Decode { path, source } => Err(ReplayError::CassetteDecode {
                hook: path.display().to_string(),
                detail: source.to_string(),
            }),
        };
    }

    verify_replayed_itf(&replayed, itf)?;
    Ok(replayed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::TraceEnd;
    use crate::lang::elaborate_spec;
    use kayo_hooks::tape::{CallOutcome, HookOp, TapeCall};

    const SPEC_WITH_HELPER: &str = "
        effect Oracle {
            fn ping(x: U8) -> U8;
            law nonneg: forall x: U8. Oracle::ping(x) == Oracle::ping(x);
        }

        fn bump(v: U8, k: U8) -> U8 { v + k }

        law top_trivial: forall x: U8. bump(x, 0) == x;

        machine Counter [Oracle] emits U8 {
            tapes { x: U8, }
            states { Idle, Busy { n: U8 }, }
            rule add(k: U8): Idle -> Busy { n: k } { x: v => bump(v, k), } where { emit v; }
            rule finish: Busy { n } -> Idle { x: v => v, }
        }
    ";

    fn u8v(n: i128) -> Val {
        Val::Int(IntWidth::U8, n)
    }

    fn record_with_meta(
        core: &CoreProgram,
        machine: &str,
        init_tapes: BTreeMap<String, Val>,
        actions: Vec<ReplayAction>,
        limits: NormativeLimits,
    ) -> (MachineTraceRecorder, Value) {
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let trace = MachineTraceRecorder::record(
            core,
            machine,
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            limits,
        );
        let meta = ReplayItfMeta::from_run(
            core,
            machine,
            init_tapes,
            None,
            limits,
            actions,
            BTreeMap::new(),
        )
        .expect("replay meta");
        let itf = export_replay_itf_json(&trace, &meta);
        (trace, itf)
    }

    #[test]
    fn itf_replay_roundtrip_reproduces_every_state_and_fuel_limit() {
        let core = elaborate_spec(SPEC_WITH_HELPER).expect("spec");
        let limits = NormativeLimits {
            machine_steps: 64,
            call_depth: 32,
            call_fuel: 500,
        };
        let (recorded, itf) = record_with_meta(
            &core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            vec![
                ReplayAction::invoke("add", vec![u8v(2)]),
                ReplayAction::Resume,
                ReplayAction::invoke("add", vec![u8v(4)]),
            ],
            limits,
        );

        assert_eq!(itf["#meta"]["format"], "ITF");
        assert_eq!(itf["#meta"]["kayo"]["replay"]["schema"], REPLAY_SCHEMA_V1);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["machine"], "Counter");
        assert_eq!(itf["#meta"]["kayo"]["replay"]["init_state"], "Idle");
        assert_eq!(itf["#meta"]["kayo"]["replay"]["limits"]["call_fuel"], 500);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["limits"]["max_steps"], 64);

        let replayed = replay_itf_trace(&core, &itf, None).expect("replay");
        assert_eq!(replayed, recorded);
        assert_eq!(replayed.steps().len(), 4);
        assert_eq!(replayed.end(), &TraceEnd::Ok);

        let text = export_replay_itf_string(
            &recorded,
            &ReplayItfMeta::from_run(
                &core,
                "Counter",
                BTreeMap::from([("x".to_owned(), u8v(1))]),
                None,
                limits,
                vec![
                    ReplayAction::invoke("add", vec![u8v(2)]),
                    ReplayAction::Resume,
                    ReplayAction::invoke("add", vec![u8v(4)]),
                ],
                BTreeMap::new(),
            )
            .expect("meta"),
        )
        .expect("serialize");
        assert_eq!(serde_json::from_str::<Value>(&text).expect("json"), itf);
    }

    #[test]
    fn itf_replay_preserves_call_fuel_exhaustion() {
        let src = "
            partial fn spin(n: Int) -> Int {
                if n <= 0 { 0 } else { spin(n - 1) }
            }
            machine M {
                tapes { x: Int, }
                rule go(n: Int) { x: _ => spin(n), }
            }
        ";
        let core = elaborate_spec(src).expect("spec");
        let limits = NormativeLimits {
            machine_steps: 100,
            call_depth: 512,
            call_fuel: 5,
        };
        let (recorded, itf) = record_with_meta(
            &core,
            "M",
            BTreeMap::from([("x".to_owned(), Val::Z(0.into()))]),
            vec![ReplayAction::invoke("go", vec![Val::Z(20.into())])],
            limits,
        );
        assert_eq!(
            recorded.end(),
            &TraceEnd::Incomplete(limits.call_fuel_exhausted_reason().to_owned())
        );
        let replayed = replay_itf_trace(&core, &itf, None).expect("replay with same fuel");
        assert_eq!(replayed, recorded);
    }

    #[test]
    fn itf_replay_exec_digest_ignores_effect_law_and_catches_rule_or_fn_edits() {
        let base_core = elaborate_spec(SPEC_WITH_HELPER).expect("base");
        let base_digest = machine_exec_digest(&base_core, "Counter").expect("digest");
        let (_, itf) = record_with_meta(
            &base_core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            vec![ReplayAction::invoke("add", vec![u8v(2)]), ReplayAction::Resume],
            NormativeLimits::DEFAULT,
        );

        let edited_effect_law = SPEC_WITH_HELPER.replace(
            "law nonneg: forall x: U8. Oracle::ping(x) == Oracle::ping(x);",
            "law nonneg: forall x: U8. Oracle::ping(x) + 0 == Oracle::ping(x);",
        );
        let effect_law_core = elaborate_spec(&edited_effect_law).expect("effect law edit");
        assert_ne!(
            base_core
                .digest_table()
                .get(&(DeclNamespace::Machine, "Counter".to_owned()))
                .expect("base def")
                .transitive,
            effect_law_core
                .digest_table()
                .get(&(DeclNamespace::Machine, "Counter".to_owned()))
                .expect("edited def")
                .transitive,
            "DefDigest.transitive moves when an effect law changes (Review B M5)"
        );
        assert_eq!(
            machine_exec_digest(&effect_law_core, "Counter").expect("exec digest"),
            base_digest,
            "executable-only digest must remain invariant across effect law edits"
        );
        replay_itf_trace(&effect_law_core, &itf, None).expect("replays cleanly after effect law edit");

        let edited_top_law = SPEC_WITH_HELPER.replace(
            "law top_trivial: forall x: U8. bump(x, 0) == x;",
            "law top_trivial: forall x: U8. bump(0, x) == x;",
        );
        let top_law_core = elaborate_spec(&edited_top_law).expect("top law edit");
        assert_eq!(
            machine_exec_digest(&top_law_core, "Counter").expect("exec digest"),
            base_digest
        );
        replay_itf_trace(&top_law_core, &itf, None).expect("replays cleanly after top law edit");

        let edited_rule = SPEC_WITH_HELPER.replace("x: v => bump(v, k)", "x: v => bump(v, k) + 1");
        let rule_core = elaborate_spec(&edited_rule).expect("rule edit");
        let err = replay_itf_trace(&rule_core, &itf, None).expect_err("stale on rule edit");
        assert!(matches!(err, ReplayError::StaleDigest { .. }), "{err:?}");

        let edited_fn = SPEC_WITH_HELPER.replace("fn bump(v: U8, k: U8) -> U8 { v + k }", "fn bump(v: U8, k: U8) -> U8 { v + k + 0 }");
        let fn_core = elaborate_spec(&edited_fn).expect("fn edit");
        let err = replay_itf_trace(&fn_core, &itf, None).expect_err("stale on helper fn edit");
        assert!(matches!(err, ReplayError::StaleDigest { .. }), "{err:?}");

        let edited_effect_sig = SPEC_WITH_HELPER.replace(
            "fn ping(x: U8) -> U8;",
            "fn ping(x: U8) -> U8;\n fn pong(x: U8) -> U8;",
        );
        let sig_core = elaborate_spec(&edited_effect_sig).expect("effect sig edit");
        let err = replay_itf_trace(&sig_core, &itf, None).expect_err("stale on effect sig edit");
        assert!(matches!(err, ReplayError::StaleDigest { .. }), "{err:?}");
    }

    #[test]
    fn itf_replay_detects_tampered_states_and_missing_hook_cassettes() {
        let core = elaborate_spec(SPEC_WITH_HELPER).expect("spec");
        let (recorded, mut itf) = record_with_meta(
            &core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            vec![ReplayAction::invoke("add", vec![u8v(2)])],
            NormativeLimits::DEFAULT,
        );

        itf["states"][1]["x"] = json!({ "#bigint": "99" });
        let err = replay_itf_trace(&core, &itf, None).expect_err("tampered state");
        assert!(matches!(err, ReplayError::StateMismatch { step: 1, .. }), "{err:?}");

        let cassette = HookCassette {
            calls: vec![TapeCall {
                module_digest: [7_u8; 32],
                op: HookOp::CoreEntry(kayo_hooks::EntryIndex(0)),
                args: vec![],
                outcome: CallOutcome::Trap("boom".to_owned()),
                fuel_used: 10,
            }],
        };
        let meta = ReplayItfMeta::from_run(
            &core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            None,
            NormativeLimits::DEFAULT,
            vec![ReplayAction::invoke("add", vec![u8v(2)])],
            BTreeMap::from([("Oracle".to_owned(), cassette.clone())]),
        )
        .expect("meta");
        let with_cassette = export_replay_itf_json(&recorded, &meta);
        let encoded_hex = with_cassette["#meta"]["kayo"]["replay"]["hooks_cassette"]["Oracle"]
            .as_str()
            .expect("encoded cassette hex");
        assert_eq!(
            HookCassette::decode(&decode_hex_bytes(encoded_hex).expect("hex")).expect("decode"),
            cassette
        );
        let err = replay_itf_trace(&core, &with_cassette, None).expect_err("missing hook runtime");
        assert!(
            matches!(err, ReplayError::MissingHook { ref hook } if hook == "Oracle"),
            "{err:?}"
        );
    }

    #[test]
    fn itf_replay_supports_non_default_unit_init_state() {
        let src = "
            machine M {
                tapes { x: U8, }
                states { A, B, }
                rule go(): B -> A { x: v => v + 1, }
            }
        ";
        let core = elaborate_spec(src).expect("spec");
        let resealed = core
            .try_reseal(|d| {
                d.machines[0].states.swap(0, 1);
            })
            .expect("reseal");
        let actions = vec![ReplayAction::invoke("go", vec![])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &resealed,
            "M",
            BTreeMap::from([("x".to_owned(), u8v(10))]),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "M",
            BTreeMap::from([("x".to_owned(), u8v(10))]),
            Some("B".to_owned()),
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorded, &meta);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["init_state"], "B");
        let replayed = replay_itf_trace(&core, &itf, None).expect("replay from state B");
        assert_eq!(replayed, recorded);
    }

    #[test]
    fn itf_replay_honors_bounded_resume_steps_with_schema_v2() {
        let spec = "
            machine TickPoke {
                tapes { n: U64, k: U64 }
                rule tick { n: v => v + 1 } where { requires v < 3; }
                rule poke() { k: _ => if n == 1 { 50 } else { 1 } }
            }
        ";
        let core = crate::lang::elaborate_spec(spec).expect("elaborate TickPoke");
        let init_tapes = BTreeMap::from([
            ("n".to_owned(), Val::Int(IntWidth::U64, 0)),
            ("k".to_owned(), Val::Int(IntWidth::U64, 0)),
        ]);
        let actions = vec![
            ReplayAction::ResumeSteps { max_steps: 1 },
            ReplayAction::invoke("poke", vec![]),
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &core,
            "TickPoke",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "TickPoke",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorded, &meta);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["schema"], REPLAY_SCHEMA_V2);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["actions"][0]["max_steps"], 1);
        let replayed = replay_itf_trace(&core, &itf, None).expect("replay bounded resume");
        assert_eq!(replayed, recorded);
        assert_eq!(replayed.steps().len(), 3);
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn itf_replay_replays_live_wasm_hook_cassette() {
        use kayo_hooks::{GuestPoolConfig, TapeMode};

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
        let actions = vec![ReplayAction::invoke("sample", vec![Val::Z(7.into())])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &core,
            "Reader",
            BTreeMap::from([("last".to_owned(), Val::Z(0.into()))]),
            &trace_actions,
            &hooks,
            NormativeLimits::DEFAULT,
        );
        let cassettes = ReplayItfMeta::extract_hook_cassettes(&hooks);
        assert_eq!(cassettes["Sensor"].calls.len(), 1);
        let meta = ReplayItfMeta::from_run(
            &core,
            "Reader",
            BTreeMap::from([("last".to_owned(), Val::Z(0.into()))]),
            None,
            NormativeLimits::DEFAULT,
            actions,
            cassettes,
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorded, &meta);
        assert_eq!(itf["states"][1]["last"], json!({ "#bigint": "42" }));

        let untaped_rt = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("wasm runtime");
        let replay_hooks: WasmHooks = BTreeMap::from([("Sensor".to_owned(), Arc::new(untaped_rt))]);
        let replayed = replay_itf_trace(&core, &itf, Some(&replay_hooks)).expect("cassette replay");
        assert_eq!(replayed, recorded);
    }

    #[test]
    fn spec_snapshot_cas_roundtrip_and_zero_checkout_elaboration() {
        let core = elaborate_spec(SPEC_WITH_HELPER).expect("elaborate base");
        let snapshot =
            ReplaySpecSnapshot::from_source("counter.kayo", SPEC_WITH_HELPER, &core, "Counter")
                .expect("build snapshot");
        assert_eq!(snapshot.entry_rel, "counter.kayo");
        assert_eq!(
            snapshot.machine_exec_digest,
            machine_exec_digest(&core, "Counter").expect("digest")
        );
        assert!(snapshot.def_digests.contains_key("fn::bump"));
        assert!(snapshot.def_digests.contains_key("machine::Counter"));
        assert!(snapshot.def_digests.contains_key("effect::Oracle"));

        let cas_dir = tempfile::tempdir().expect("temp cas");
        let store = CasStore::open(cas_dir.path()).expect("open cas");
        let digest = snapshot.store_in_cas(&store).expect("store snapshot");
        let (kind, _) = store
            .get_blob(&digest)
            .expect("get blob")
            .expect("present");
        assert_eq!(kind, ArtifactKind::ElaboratedCore);
        assert_eq!(kind.domain_tag(), 16);

        let loaded = ReplaySpecSnapshot::load_from_cas(&store, &digest)
            .expect("load snapshot")
            .expect("snapshot exists");
        assert_eq!(loaded, snapshot);

        let zstd_bytes = snapshot.encode_zstd_bounded().expect("zstd encode");
        assert_eq!(
            ReplaySpecSnapshot::decode_zstd_bounded(&zstd_bytes).expect("zstd decode"),
            snapshot
        );
        assert!(ReplaySpecSnapshot::decode_zstd_bounded(b"not-zstd").is_err());

        let reloaded_core = elaborate_from_snapshot(&loaded).expect("zero-checkout elaborate");
        assert_eq!(
            machine_exec_digest(&reloaded_core, "Counter").expect("reloaded digest"),
            snapshot.machine_exec_digest
        );

        let mut bad_digest_snap = loaded.clone();
        bad_digest_snap.machine_exec_digest = "0".repeat(64);
        assert!(elaborate_from_snapshot(&bad_digest_snap).is_err());

        let mut traversal_snap = loaded.clone();
        traversal_snap.entry_rel = "../escape.kayo".to_owned();
        assert!(elaborate_from_snapshot(&traversal_snap).is_err());

        // Reject kayo.toml collision when manifest_toml is set.
        let mut manifest_collision = loaded.clone();
        manifest_collision.manifest_toml = Some("[package]\nname = \"x\"\n".to_owned());
        manifest_collision
            .files
            .insert("kayo.toml".to_owned(), "evil".to_owned());
        assert!(elaborate_from_snapshot(&manifest_collision).is_err());

        // Reject > MAX_SNAPSHOT_FILES.
        let mut too_many = loaded;
        for i in 0..=MAX_SNAPSHOT_FILES {
            too_many.files.insert(format!("f{i}.kayo"), String::new());
        }
        assert!(elaborate_from_snapshot(&too_many).is_err());
    }

    #[test]
    fn spec_snapshot_multi_file_workspace_roundtrip() {
        let dir = tempfile::tempdir().expect("temp workspace");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"snap-demo\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
        )
        .expect("write manifest");
        std::fs::write(
            dir.path().join("helper.kayo"),
            "pub fn inc(v: U8) -> U8 { v + 1 }\n",
        )
        .expect("write helper");
        std::fs::write(
            dir.path().join("main.kayo"),
            "import helper::{inc};\nmachine M { tapes { x: U8, } rule step() { x: v => inc(v), } }\n",
        )
        .expect("write main");

        let proj = super::super::project::load_project(dir.path()).expect("load project");
        let snap = ReplaySpecSnapshot::from_path(dir.path(), &proj.core, "M")
            .expect("snapshot from workspace");
        assert!(snap.manifest_toml.is_some());
        assert!(snap.files.contains_key("main.kayo"));
        assert!(snap.files.contains_key("helper.kayo"));

        let reloaded = elaborate_from_snapshot_for_machine(&snap, Some("M"))
            .expect("zero-checkout multi-file elaborate");
        assert_eq!(
            machine_exec_digest(&reloaded, "M").expect("digest"),
            snap.machine_exec_digest
        );
    }

    #[test]
    fn stale_digest_reports_structural_decl_diff_and_meta_builders_roundtrip() {
        let v1_src = "
            struct OldCfg { limit: U8 }
            fn bump(v: U8) -> U8 { v + 1 }
            machine M {
                tapes { x: U8, }
                rule tick() { x: v => bump(v), }
            }
        ";
        let v2_src = "
            struct NewCfg { cap: U8 }
            fn bump(v: U8) -> U8 { v + 2 }
            fn extra(v: U8) -> U8 { v }
            machine M {
                tapes { x: U8, }
                rule tick() { x: v => bump(v), }
            }
        ";
        let v1_core = elaborate_spec(v1_src).expect("v1");
        let v2_core = elaborate_spec(v2_src).expect("v2");
        let snap = ReplaySpecSnapshot::from_source("m.kayo", v1_src, &v1_core, "M").expect("snap");

        let actions = vec![ReplayAction::invoke("tick", vec![])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &v1_core,
            "M",
            BTreeMap::from([("x".to_owned(), u8v(0))]),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &v1_core,
            "M",
            BTreeMap::from([("x".to_owned(), u8v(0))]),
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta")
        .with_source_digest("abcd1234")
        .with_spec_snapshot_digest("deadbeef")
        .with_crash_epochs(vec![ReplayCrashEpoch {
            incarnation: 0,
            start_step: 0,
            faults: Vec::new(),
        }])
        .with_def_digests(snap.def_digests.clone());
        let itf = export_replay_itf_json(&recorded, &meta);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["source_digest"], "abcd1234");
        assert_eq!(
            itf["#meta"]["kayo"]["replay"]["spec_snapshot_digest"],
            "deadbeef"
        );
        assert_eq!(
            itf["#meta"]["kayo"]["replay"]["crash_epochs"][0]["incarnation"],
            0
        );

        let err = replay_itf_trace_with_snapshot(&v2_core, &itf, None, Some(&snap))
            .expect_err("stale digest expected");
        match err {
            ReplayError::StaleDigest { diff: Some(d), .. } => {
                assert!(d.added.contains(&"fn::extra".to_owned()), "{d:?}");
                assert!(d.added.contains(&"type::NewCfg".to_owned()), "{d:?}");
                assert!(d.removed.contains(&"type::OldCfg".to_owned()), "{d:?}");
                assert!(d.changed.contains(&"fn::bump".to_owned()), "{d:?}");
            }
            other => panic!("expected StaleDigest with diff, got {other:?}"),
        }

        // Also verify inline def_digests works without passing an explicit snapshot.
        let err_inline = replay_itf_trace(&v2_core, &itf, None).expect_err("stale inline");
        assert!(matches!(
            err_inline,
            ReplayError::StaleDigest { diff: Some(_), .. }
        ));
    }

    #[test]
    fn replay_error_wrappers_expose_error_source() {
        use std::error::Error as _;

        let lang = ReplayError::Lang(Box::new(LangError::Io {
            context: "spec.kayo".to_owned(),
            detail: "missing".to_owned(),
        }));
        assert!(lang.source().is_some(), "ReplayError::Lang must expose Error::source");

        let mismatch = Box::new(TapeMismatch {
            index: 0,
            expected: kayo_hooks::tape::TapeValue::EndOfTape,
            actual: kayo_hooks::tape::TapeValue::EndOfTape,
        });
        let hook_err = ReplayError::HookReplayMismatch {
            hook: "Sensor".to_owned(),
            mismatch,
        };
        assert!(
            hook_err.source().is_some(),
            "ReplayError::HookReplayMismatch must expose Error::source"
        );
    }

    #[test]
    fn prepare_core_for_init_state_rejects_non_unit_variant_even_at_index_zero() {
        let src = "
            machine M {
                tapes { x: U8, }
                states { Idle, Busy { n: U8 }, }
                rule go(): Idle -> Busy { n: 1 } { x: v => v, }
            }
        ";
        let base = elaborate_spec(src).expect("spec");
        let resealed = base
            .try_reseal(|d| {
                d.machines[0].states.swap(0, 1);
            })
            .expect("swap Busy to idx 0");
        assert_eq!(resealed.machines[0].states[0].name, "Busy");
        let err = prepare_core_for_init_state(&resealed, &resealed.machines[0], Some("Busy"))
            .expect_err("non-unit variant at index 0 must be rejected");
        assert!(
            matches!(err, ReplayError::InvalidInitState { ref state, .. } if state == "Busy"),
            "{err:?}"
        );
    }
}
