//! Hot-path sentence provenance and lazy cold provenance side-channel (`provenance.prov.zst`).

use std::fs;
use std::path::Path;

use kayo_kore::{ContentDigest, Span};
use serde::{Deserialize, Serialize};

use crate::manifest::{BundleManifest, PROVENANCE_FILE_NAME};
use crate::{BundleError, codec};

/// Compact hot-path provenance entry kept in memory for rule attribution and pruning.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SentenceProvenance {
    /// Dense rule/sentence index inside the compiled definition.
    pub sentence_index: u32,
    /// Interned source file index (resolved lazily via cold `provenance.prov.zst`).
    pub file_index: u32,
    /// Byte span in the originating source file.
    pub span: Span,
    /// Optional user-defined rule label.
    pub label: Option<String>,
}

/// Per-node origin metadata linking a lowered AST node to its source span and optional macro trace.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct NodeOrigin {
    /// Owning dense sentence index.
    pub sentence_index: u32,
    /// Dense node index within the sentence.
    pub node_index: u32,
    /// Interned source file index inside [`ColdProvenanceTable::source_files`].
    pub file_index: u32,
    /// Byte span in the originating source file.
    pub span: Span,
    /// Optional macro expansion step index inside [`ColdProvenanceTable::macro_traces`].
    pub macro_trace_index: Option<u32>,
}

/// Single macro expansion step recorded for diagnostics and blame rendering.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MacroTraceEntry {
    /// Name or label of the expanded macro rule.
    pub macro_name: String,
    /// Interned source file index of the macro call site.
    pub call_site_file_index: u32,
    /// Byte span of the macro call site.
    pub call_site_span: Span,
    /// Optional parent macro expansion index for nested expansions.
    pub parent_trace_index: Option<u32>,
}

/// Lazy cold provenance side-channel stored in `provenance.prov.zst`.
///
/// Never loaded during normal execution or checking unless explicitly requested for diagnostics
/// or blame rendering.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ColdProvenanceTable {
    /// Interned source file paths indexed by `file_index`.
    pub source_files: Vec<String>,
    /// Per-node origin metadata for detailed diagnostics.
    pub node_origins: Vec<NodeOrigin>,
    /// Macro expansion trace records referenced by [`NodeOrigin::macro_trace_index`].
    pub macro_traces: Vec<MacroTraceEntry>,
}

impl ColdProvenanceTable {
    /// Creates an empty cold provenance table.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            source_files: Vec::new(),
            node_origins: Vec::new(),
            macro_traces: Vec::new(),
        }
    }

    /// Interns `path` and returns its dense `u32` file index.
    ///
    /// # Errors
    /// Returns [`BundleError::InvalidBundle`] if the table exceeds `u32::MAX` source files.
    pub fn intern_file(&mut self, path: impl Into<String>) -> Result<u32, BundleError> {
        let path = path.into();
        if let Some(existing) = self.source_files.iter().position(|entry| entry.as_str() == path) {
            return u32::try_from(existing)
                .map_err(|_| BundleError::InvalidBundle("source file index overflow".to_owned()));
        }
        let index = u32::try_from(self.source_files.len())
            .map_err(|_| BundleError::InvalidBundle("source file table exceeds u32::MAX".to_owned()))?;
        self.source_files.push(path);
        Ok(index)
    }

    /// Resolves a dense `file_index` to its interned source file path.
    #[must_use]
    pub fn file_path(&self, file_index: u32) -> Option<&str> {
        let idx = usize::try_from(file_index).ok()?;
        self.source_files.get(idx).map(String::as_str)
    }

    /// Appends one per-node origin record.
    pub fn push_node_origin(&mut self, origin: NodeOrigin) {
        self.node_origins.push(origin);
    }

    /// Appends one macro trace entry and returns its dense index.
    ///
    /// # Errors
    /// Returns [`BundleError::InvalidBundle`] if the table exceeds `u32::MAX` macro trace entries.
    pub fn push_macro_trace(&mut self, entry: MacroTraceEntry) -> Result<u32, BundleError> {
        let index = u32::try_from(self.macro_traces.len())
            .map_err(|_| BundleError::InvalidBundle("macro trace table exceeds u32::MAX".to_owned()))?;
        self.macro_traces.push(entry);
        Ok(index)
    }

    /// Iterates over all per-node origins belonging to `sentence_index`.
    pub fn origins_for_sentence(
        &self,
        sentence_index: u32,
    ) -> impl Iterator<Item = &NodeOrigin> {
        self.node_origins
            .iter()
            .filter(move |origin| origin.sentence_index == sentence_index)
    }

    /// Walks the macro expansion chain starting at `trace_index` from innermost to outermost.
    #[must_use]
    pub fn macro_chain(&self, trace_index: u32) -> Vec<&MacroTraceEntry> {
        let mut chain = Vec::new();
        let mut current = Some(trace_index);
        let limit = self.macro_traces.len();
        while let Some(idx) = current {
            if chain.len() >= limit {
                break;
            }
            let Some(entry) = usize::try_from(idx)
                .ok()
                .and_then(|pos| self.macro_traces.get(pos))
            else {
                break;
            };
            chain.push(entry);
            current = entry.parent_trace_index;
        }
        chain
    }

    /// Loads and verifies `provenance.prov.zst` from `bundle_dir` using `manifest.json`.
    ///
    /// # Errors
    /// Returns [`BundleError::MissingColdProvenance`] if the bundle was written without cold
    /// provenance, [`BundleError::ChecksumMismatch`] if `provenance.prov.zst` was corrupted,
    /// [`BundleError::UnsupportedSchema`] if the manifest schema is unsupported, or codec/I/O errors.
    pub fn load(bundle_dir: &Path) -> Result<Self, BundleError> {
        let manifest = BundleManifest::load(bundle_dir)?;
        let expected = manifest
            .provenance_checksum
            .ok_or(BundleError::MissingColdProvenance)?;
        Self::load_verified(bundle_dir, expected)
    }

    /// Loads and verifies `provenance.prov.zst` when present in `manifest.json`, or returns `Ok(None)`.
    ///
    /// # Errors
    /// Returns [`BundleError::ChecksumMismatch`] if `provenance.prov.zst` is corrupted,
    /// [`BundleError::UnsupportedSchema`] if the manifest schema is unsupported, or codec/I/O errors.
    pub fn load_optional(bundle_dir: &Path) -> Result<Option<Self>, BundleError> {
        let manifest = BundleManifest::load(bundle_dir)?;
        manifest
            .provenance_checksum
            .map(|expected| Self::load_verified(bundle_dir, expected))
            .transpose()
    }

    /// Loads `provenance.prov.zst` from `bundle_dir` and verifies its BLAKE3 checksum against `expected`.
    ///
    /// # Errors
    /// Returns [`BundleError::ChecksumMismatch`] on corruption or [`BundleError::Io`]/[`BundleError::Codec`]
    /// on read or decode failure.
    pub fn load_verified(
        bundle_dir: &Path,
        expected: ContentDigest,
    ) -> Result<Self, BundleError> {
        let compressed = fs::read(bundle_dir.join(PROVENANCE_FILE_NAME))?;
        codec::verify_checksum(&compressed, expected)?;
        codec::decode_zstd_postcard(&compressed)
    }
}
