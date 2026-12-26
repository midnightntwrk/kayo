#![forbid(unsafe_code)]
//! Shared incremental semantic & IDE engine for `kayo lsp` and `kayo inspect` (human + AI agents).
//!
//! Built directly on top of Layer 0's unified lossless Green/Red CST ([`parse_cst`] and
//! [`parse_grammar_cst_resilient`]) and `DefDigest { interface, semantic, transitive }` early
//! cutoff ([`CoreDigestTable`] + [`reverse_cone`]) — zero `salsa` dependency and `wasm32`-clean.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use kayo_cas_core::ArtifactCache;
use serde::{Deserialize, Serialize};

use kayo_lang_core::lang::ast::{
    ElseItem, Expr, GenericParam, GrammarItem, GrammarItemDecl, HookBind, LawBody, LawDecl,
    MachineItem, Pat, Program, QueryClause, RuleDecl, StateExpr, StatePat, TopItem, WhereClause,
};
use kayo_lang_core::lang::check::{check_and_elaborate, check_and_elaborate_with_options};
use kayo_lang_core::lang::core_hash::CoreDigestTable;
use kayo_lang_core::lang::core_ir::{CoreGrammar, CoreProgram, DeclKey, DeclNamespace};
use kayo_lang_core::lang::cst::{
    GRAMMAR_ERROR_KIND, GRAMMAR_NT_BASE, GRAMMAR_ROOT_KIND, GrammarCstResult, RepairedOffsetMap,
    expected_terminals_at, extract_resilient_source_view_from_parsed, parse_grammar_cst_resilient,
    parse_grammar_cst_with_options,
};
pub use kayo_lang_core::lang::cst::CompletionCandidate;
pub use crate::lang::ide_contract::{
    CancelToken, IdeCapabilities, IdeCodeLens, IdeInlayHint, IdeProviderError, IdeRef,
    IdeRelatedInfo, IdeSemanticOutput, IdeSemanticProvider, IdeVerifyOverlayProvider,
    TryLawRequest, TryLawVerdict,
};
use kayo_lang_core::lang::desugar::desugar_program;
use kayo_lang_core::lang::diagnostics::lookup_diagnostic;
use kayo_lang_fmt::{
    FormatError, LintTextEdit, format_kayo_range_from_parsed, format_kayo_resilient_from_parsed,
    lint_kayo_smashed_lines, parse_kayo_cst, sort_imports,
};
use kayo_lang_core::lang::parser::parse_program;
use kayo_lang_core::lang::resolve::{
    Declarations, LocalBinderSite, OccurrenceKind, ResolvedIndex, ResolvedOccurrence,
    ResolvedTarget, collect_field_pat_spans, collect_pat_spans, resolve as resolve_program_strict,
    resolve_program_index,
};
use kayo_lang_core::lang::span::{LangError, Span};
use kayo_lang_core::lang::syntax_tree::NodeId;
use kayo_lang_core::lang::token::{TokenKind, lex as lex_kayo};
use kayo_lang_core::lang::transform::{BlastRadiusReport, measure_blast_radius, reverse_cone};

/// Verdict for a single `law` obligation discharged by Z3.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LawProofStatus {
    /// Negation of the law is `unsat` and premises are non-vacuous — universally valid.
    Proved,
    /// Negation of the law is `sat` (counterexample found) or premises are vacuous (`unsat`).
    Refuted,
    /// Z3 returned `unknown` or the law uses constructs outside the SMT fragment.
    Unknown,
    /// Z3 process failed, crashed, or emitted a solver error on stderr/stdout.
    ToolError,
    /// Evaluating the law on the model of Z3 contradicted what the checker established, which is
    /// a defect of Kayo and decides nothing about the law.
    SoundnessFault,
}

/// Proof result for one `law` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LawProofEntry {
    /// Law identifier.
    pub name: String,
    /// Prover status.
    pub status: LawProofStatus,
    /// Concrete counterexample or diagnostic note.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Injectable law prover callback used by `kayo inspect --prove` and LSP proof overlays.
pub type LawProverCallback = fn(&CoreProgram, Option<&dyn ArtifactCache>) -> Vec<LawProofEntry>;

static LAW_PROVER_CALLBACK: OnceLock<LawProverCallback> = OnceLock::new();

/// Registers the external law-prover callback (injected by `kayo-lang-verify` / `kayo-cli`).
pub fn register_law_prover(prover: LawProverCallback) {
    let _ = LAW_PROVER_CALLBACK.set(prover);
}

/// Diagnostic severity matching LSP (`1 = Error`, `2 = Warning`, `3 = Information`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IdeSeverity {
    /// Lexical, syntax, or static semantic refusal.
    Error,
    /// Non-blocking structural lint warning (e.g., `smashed-line`).
    Warning,
    /// Informational overlay (e.g., proof status).
    Information,
}

impl IdeSeverity {
    /// LSP numeric severity (`1 = Error`, `2 = Warning`, `3 = Information`).
    #[must_use]
    pub const fn lsp_code(self) -> u8 {
        match self {
            Self::Error => 1,
            Self::Warning => 2,
            Self::Information => 3,
        }
    }
}

/// 1-based line/column source range for IDE / agent responses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeRange {
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based start column.
    pub start_col: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 1-based end column.
    pub end_col: u32,
}

impl IdeRange {
    /// Constructs an [`IdeRange`] from byte offsets `(start, end)`; `O(log lines)` when `src`
    /// carries a [`LineIndex`] (an open [`DocumentSnapshot`] or [`LineText::indexed`]).
    #[must_use]
    pub fn from_bytes<'a>(src: impl Into<LineText<'a>>, start: usize, end: usize) -> Self {
        src.into().with_index(|text, index| {
            let (sl, sc) = index.line_col(text, start);
            let (el, ec) = index.line_col(text, end.max(start));
            Self {
                start_line: sl,
                start_col: sc,
                end_line: el,
                end_col: ec,
            }
        })
    }

    /// Converts a [`Span`] into an [`IdeRange`].
    #[must_use]
    pub fn from_span<'a>(src: impl Into<LineText<'a>>, span: Span) -> Self {
        Self::from_bytes(src, span.start, span.end)
    }

    /// Converts this 1-based scalar range into 0-based LSP 3.17 UTF-16 `(sl, sc, el, ec)`
    /// coordinates; `O(log lines)` when `src` carries a [`LineIndex`].
    #[must_use]
    pub fn to_lsp_utf16<'a>(self, src: impl Into<LineText<'a>>) -> (u32, u32, u32, u32) {
        src.into().with_index(|text, index| {
            let s_off = index.offset(text, self.start_line, self.start_col).unwrap_or(0);
            let e_off = index.offset(text, self.end_line, self.end_col).unwrap_or(s_off);
            let (sl, sc) = index.utf16_line_col(text, s_off);
            let (el, ec) = index.utf16_line_col(text, e_off);
            (sl, sc, el, ec)
        })
    }

    fn contains(self, line: u32, col: u32) -> bool {
        (self.start_line, self.start_col) <= (line, col) && (line, col) <= (self.end_line, self.end_col)
    }
}

/// Line-start table of one source text: byte offset ↔ 1-based scalar `(line, col)` and 0-based
/// UTF-16 LSP positions via binary search over lines. Columns on pure-ASCII lines are pure
/// arithmetic; only lines containing non-ASCII bytes are scanned (and only that one line).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LineIndex {
    line_starts: Vec<usize>,
    non_ascii: Vec<bool>,
    len: usize,
}

impl LineIndex {
    /// Builds the table for `text` in one pass.
    #[must_use]
    pub fn new(text: &str) -> Self {
        let mut line_starts = vec![0];
        let mut non_ascii = Vec::new();
        let mut wide = false;
        for (idx, b) in text.bytes().enumerate() {
            if b == b'\n' {
                non_ascii.push(wide);
                wide = false;
                line_starts.push(idx + 1);
            } else if !b.is_ascii() {
                wide = true;
            }
        }
        non_ascii.push(wide);
        Self {
            line_starts,
            non_ascii,
            len: text.len(),
        }
    }

    /// Number of lines (a trailing `'\n'` opens one more, empty, line).
    #[must_use]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    fn line_of(&self, offset: usize) -> usize {
        self.line_starts.partition_point(|&s| s <= offset).saturating_sub(1)
    }

    fn line_start(&self, line: usize) -> usize {
        self.line_starts.get(line).copied().unwrap_or(self.len)
    }

    fn line_end(&self, line: usize) -> usize {
        self.line_starts
            .get(line + 1)
            .map_or(self.len, |next| next.saturating_sub(1))
    }

    fn is_wide(&self, line: usize) -> bool {
        self.non_ascii.get(line).copied().unwrap_or(true)
    }

    fn clamp(text: &str, offset: usize) -> usize {
        let mut o = offset.min(text.len());
        while !text.is_char_boundary(o) {
            o -= 1;
        }
        o
    }

    /// 1-based `(line, scalar column)` of byte `offset` (clamped to a char boundary).
    #[must_use]
    pub fn line_col(&self, text: &str, offset: usize) -> (u32, u32) {
        let offset = Self::clamp(text, offset);
        let line = self.line_of(offset);
        let start = self.line_start(line).min(offset);
        let col = if self.is_wide(line) {
            text.get(start..offset).map_or(0, |s| s.chars().count())
        } else {
            offset - start
        };
        (saturating_u32(line).saturating_add(1), saturating_u32(col).saturating_add(1))
    }

    /// 0-based LSP 3.17 `(line, UTF-16 column)` of byte `offset`.
    #[must_use]
    pub fn utf16_line_col(&self, text: &str, offset: usize) -> (u32, u32) {
        let offset = Self::clamp(text, offset);
        let line = self.line_of(offset);
        let start = self.line_start(line).min(offset);
        let col = if self.is_wide(line) {
            text.get(start..offset).map_or(0, |s| s.encode_utf16().count())
        } else {
            offset - start
        };
        (saturating_u32(line), saturating_u32(col))
    }

    /// Byte offset of 1-based `(line, col)`; a column past the end of its line clamps to the
    /// line end, and `None` is returned when `line == 0`, `col == 0`, or `line` is outside the
    /// text.
    #[must_use]
    pub fn offset(&self, text: &str, line: u32, col: u32) -> Option<usize> {
        let line_idx = usize::try_from(line).ok()?.checked_sub(1)?;
        let steps = usize::try_from(col).ok()?.checked_sub(1)?;
        let start = *self.line_starts.get(line_idx)?;
        let end = self.line_end(line_idx).max(start);
        if !self.is_wide(line_idx) {
            return Some(start.saturating_add(steps).min(end));
        }
        Some(
            text.get(start..end)
                .and_then(|s| s.char_indices().nth(steps))
                .map_or(end, |(i, _)| start + i),
        )
    }

    /// Byte offset of 0-based LSP 3.17 `(line, UTF-16 column)`; a column past the end of its
    /// line clamps to the line end, and `None` is returned only for a line outside the text.
    #[must_use]
    pub fn offset_from_utf16(&self, text: &str, line: u32, utf16_col: u32) -> Option<usize> {
        let line_idx = usize::try_from(line).ok()?;
        let start = *self.line_starts.get(line_idx)?;
        let end = self.line_end(line_idx).max(start);
        let target = usize::try_from(utf16_col).ok()?;
        if !self.is_wide(line_idx) {
            return Some(start.saturating_add(target).min(end));
        }
        let mut units = 0usize;
        for (rel, ch) in text.get(start..end)?.char_indices() {
            if units >= target {
                return Some(start + rel);
            }
            units += ch.len_utf16();
        }
        Some(end)
    }

    /// Converts a 0-based LSP 3.17 `(line, UTF-16 column)` into a 1-based scalar `(line, col)`
    /// coordinate pair.
    #[must_use]
    pub fn utf16_to_line_col(&self, text: &str, line: u32, utf16_col: u32) -> Option<(u32, u32)> {
        let offset = self.offset_from_utf16(text, line, utf16_col)?;
        Some(self.line_col(text, offset))
    }
}

fn saturating_u32(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// Source text paired with an optional precomputed [`LineIndex`]; plain `&str` builds a
/// throwaway index per conversion.
#[derive(Debug, Clone, Copy)]
pub struct LineText<'a> {
    text: &'a str,
    index: Option<&'a LineIndex>,
}

impl<'a> LineText<'a> {
    /// Pairs `text` with its precomputed `index`.
    #[must_use]
    pub const fn indexed(text: &'a str, index: &'a LineIndex) -> Self {
        Self {
            text,
            index: Some(index),
        }
    }

    fn with_index<R>(self, f: impl FnOnce(&str, &LineIndex) -> R) -> R {
        match self.index {
            Some(index) => f(self.text, index),
            None => f(self.text, &LineIndex::new(self.text)),
        }
    }
}

impl<'a> From<&'a str> for LineText<'a> {
    fn from(text: &'a str) -> Self {
        Self { text, index: None }
    }
}

impl<'a> From<&'a String> for LineText<'a> {
    fn from(text: &'a String) -> Self {
        Self {
            text: text.as_str(),
            index: None,
        }
    }
}

impl<'a> From<&'a DocumentSnapshot> for LineText<'a> {
    fn from(doc: &'a DocumentSnapshot) -> Self {
        Self::indexed(&doc.text, &doc.line_index)
    }
}

/// Single diagnostic emitted by [`WorkspaceEngine`] or [`GenericDslEngine`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeDiagnostic {
    /// Source range.
    pub range: IdeRange,
    /// Diagnostic severity.
    pub severity: IdeSeverity,
    /// Canonical diagnostic code (`KY####`, `smashed-line`, or `cpct-recovery`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub code: Option<String>,
    /// Human-readable message.
    pub message: String,
    /// Optional `kayo explain` hint / repair suggestion.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
    /// Optional structured single-edit quick-fix (e.g., for `smashed-line` lints, `FMT-28b`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fix: Option<LintTextEdit>,
    /// Secondary related locations linked from this diagnostic.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub related: Vec<IdeRelatedInfo>,
}

/// Outline / document symbol entry extracted directly from the lossless CST (works even when the
/// file contains syntax errors!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeSymbol {
    /// Declaration name.
    pub name: String,
    /// Kind label (`fn`, `struct`, `enum`, `machine`, `rule`, `law`, `query`, `grammar`, ...).
    pub kind: String,
    /// Full declaration range.
    pub range: IdeRange,
    /// Identifier selection range.
    pub selection_range: IdeRange,
}

/// Definition target returned by go-to-definition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeLocation {
    /// Document URI.
    pub uri: String,
    /// Target symbol range.
    pub range: IdeRange,
    /// Target symbol name.
    pub name: String,
    /// Declaration kind label.
    pub kind: String,
}

/// Hover payload returned for a cursor position.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeHover {
    /// Markdown hover body (signature, type, fields, or Z3 law proof status + counterexample).
    pub markdown: String,
    /// Token range covered by the hover.
    pub range: IdeRange,
}

/// Declaration-level content-addressing & reverse-cone blast radius snapshot (for `kayo inspect`
/// and `kayo/blastRadius` SLSP).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeBlastRadius {
    /// Declaration key (`namespace::name`).
    pub decl: String,
    /// Interface digest (early-cutoff boundary).
    pub interface_digest: String,
    /// Semantic body digest.
    pub semantic_digest: String,
    /// Transitive closure digest.
    pub transitive_digest: String,
    /// Every declaration in the reverse dependency cone that depends on `decl`.
    pub reverse_cone: Vec<String>,
}

/// Early-cutoff delta summary recorded on [`WorkspaceEngine::update_document`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EarlyCutoffSummary {
    /// `true` iff no declaration's `interface` digest changed (dependent files can skip re-check!).
    pub early_cutoff_hit: bool,
    /// Declarations whose `interface` digest changed.
    pub interface_changed: Vec<String>,
    /// Declarations whose `semantic` digest changed.
    pub semantic_changed: Vec<String>,
    /// Declarations whose `transitive` digest changed.
    pub transitive_changed: Vec<String>,
}

impl EarlyCutoffSummary {
    fn from_blast_radius(report: &BlastRadiusReport) -> Self {
        let fmt_key = |k: &DeclKey| format!("{:?}::{}", k.0, k.1);
        Self {
            early_cutoff_hit: report.interface_changed.is_empty() && report.removed.is_empty(),
            interface_changed: report.interface_changed.iter().map(fmt_key).collect(),
            semantic_changed: report.semantic_changed.iter().map(fmt_key).collect(),
            transitive_changed: report.transitive_changed.iter().map(fmt_key).collect(),
        }
    }
}

/// Cached per-document snapshot maintained by [`WorkspaceEngine`].
#[derive(Debug, Clone)]
pub struct DocumentSnapshot {
    /// Document URI.
    pub uri: String,
    /// Exact source text.
    pub text: String,
    /// Line table of `text` for `O(log lines)` position conversion.
    pub line_index: LineIndex,
    /// Lossless resilient flat-arena CST parsed by the compiled `syntax.kayo` engine.
    pub cst: GrammarCstResult,
    /// Resiliently parsed partial AST (all healthy top-level declarations even on broken files).
    pub partial_program: Program,
    /// Merged import-closure program when the document was elaborated together with its
    /// imports (every open buffer substituted for its on-disk file).
    pub linked_program: Option<Program>,
    /// Scoped resolved reference index over `linked_program` (or `partial_program` when the
    /// document has no imports), covering every module of the import closure.
    pub resolved: ResolvedIndex,
    /// On-disk identity of this document and of every module in its import closure.
    pub link: WorkspaceLink,
    /// Sealed Core-IR when static checking succeeded on `partial_program`.
    pub core: Option<CoreProgram>,
    /// Stratified Merkle-SCC digest table (`DefDigest { I, S, T }`) when `core` is available.
    pub digests: Option<CoreDigestTable>,
    /// Live diagnostics (parse + static `KY####` + `smashed-line` lints).
    pub diagnostics: Vec<IdeDiagnostic>,
    /// CST document outline symbols.
    pub symbols: Vec<IdeSymbol>,
    /// Early-cutoff summary compared against the previous version of this document.
    pub cutoff: EarlyCutoffSummary,
}

impl DocumentSnapshot {
    /// Converts a byte range of this document into an [`IdeRange`] in `O(log lines)`.
    #[must_use]
    pub fn range(&self, start: usize, end: usize) -> IdeRange {
        IdeRange::from_bytes(self, start, end)
    }

    /// Byte offset of the 1-based `(line, col)` position in this document.
    #[must_use]
    pub fn offset(&self, line: u32, col: u32) -> Option<usize> {
        self.line_index.offset(&self.text, line, col)
    }

    fn byte_range(&self, range: IdeRange) -> Option<(usize, usize)> {
        Some((
            self.offset(range.start_line, range.start_col)?,
            self.offset(range.end_line, range.end_col)?,
        ))
    }
}

/// On-disk identity of an open document and of the modules its import closure loaded.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WorkspaceLink {
    /// Canonical local path decoded from the document URI (`None` for non-`file:` URIs).
    pub path: Option<PathBuf>,
    /// Module id of this document inside [`DocumentSnapshot::resolved`] (`main` when the
    /// document was checked on its own).
    pub root_module: String,
    /// Module id → canonical file for every module of the import closure. Direct imports are
    /// recorded even when loading fails, so opening or fixing the missing module re-checks
    /// this document.
    pub module_files: BTreeMap<String, PathBuf>,
}

/// Stateful incremental workspace engine for `.kayo` files, shared by `kayo lsp` and `kayo inspect`.
#[derive(Debug, Default)]
pub struct WorkspaceEngine {
    docs: BTreeMap<String, DocumentSnapshot>,
    confined_root: Option<PathBuf>,
    workspace_roots: Vec<PathBuf>,
}

impl WorkspaceEngine {
    /// Creates an empty [`WorkspaceEngine`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            docs: BTreeMap::new(),
            confined_root: None,
            workspace_roots: Vec::new(),
        }
    }

    /// Confines disk reads performed while resolving imports and enclosing manifests to `root`.
    #[must_use]
    pub fn with_confined_root(mut self, root: PathBuf) -> Self {
        self.confined_root = Some(root);
        self
    }

    /// Sets the client workspace folder roots scanned for closed on-disk importers during rename.
    pub fn set_workspace_roots(&mut self, roots: Vec<PathBuf>) {
        let mut canonical: Vec<PathBuf> = roots
            .into_iter()
            .filter(|p| p.is_dir())
            .map(|p| canonical_or_raw(&p))
            .collect();
        canonical.sort();
        canonical.dedup();
        self.workspace_roots = canonical;
    }

    /// Removes a closed document and re-checks every open document importing it against the
    /// on-disk contents that now replace its buffer.
    pub fn close_document(&mut self, uri: &str) {
        if let Some(closed) = self.docs.remove(uri)
            && let Some(path) = closed.link.path.as_deref()
        {
            self.refresh_dependents(uri, path, None);
        }
    }

    /// Returns the cached snapshot for `uri`, if open.
    #[must_use]
    pub fn snapshot(&self, uri: &str) -> Option<&DocumentSnapshot> {
        self.docs.get(uri)
    }

    /// Parses, checks, lints, and updates the [`DocumentSnapshot`] for `uri` using `DefDigest`
    /// early-cutoff tracking, elaborating against every open (unsaved) buffer, then re-checks
    /// every open document whose import closure contains `uri`.
    pub fn update_document(&mut self, uri: &str, text: String) -> &DocumentSnapshot {
        let prev = self.docs.remove(uri);
        let prev_digests = prev.as_ref().and_then(|d| d.digests.as_ref());
        let prev_link_files = prev.as_ref().map(|d| &d.link.module_files);
        let snap = self.analyze(uri, text, prev_digests, prev_link_files, None);
        if let Some(path) = snap.link.path.clone() {
            self.refresh_dependents(uri, &path, Some(&snap));
        }
        self.docs.entry(uri.to_owned()).or_insert(snap)
    }

    fn refresh_dependents(
        &mut self,
        changed_uri: &str,
        changed_path: &Path,
        pending: Option<&DocumentSnapshot>,
    ) {
        let dependents: Vec<String> = self
            .docs
            .iter()
            .filter(|(u, d)| {
                u.as_str() != changed_uri && d.link.module_files.values().any(|p| p == changed_path)
            })
            .map(|(u, _)| u.clone())
            .collect();
        for dep in dependents {
            let Some(old) = self.docs.remove(&dep) else {
                continue;
            };
            let snap = self.analyze(
                &dep,
                old.text,
                old.digests.as_ref(),
                Some(&old.link.module_files),
                pending,
            );
            self.docs.insert(dep, snap);
        }
    }

    #[expect(
        clippy::too_many_lines,
        clippy::large_stack_frames,
        reason = "full resilient document analysis pass across CST, typecheck, and index"
    )]
    fn analyze(
        &self,
        uri: &str,
        text: String,
        prev_digests: Option<&CoreDigestTable>,
        prev_link_files: Option<&BTreeMap<String, PathBuf>>,
        pending: Option<&DocumentSnapshot>,
    ) -> DocumentSnapshot {
        let line_index = LineIndex::new(&text);
        let cst = parse_kayo_cst(&text);
        let src = LineText::indexed(&text, &line_index);
        let mut diagnostics = Vec::new();

        // 1. Lex/parse diagnostics from resilient compiled `syntax.kayo` CST parse.
        let mut error_spans: Vec<Span> = Vec::new();
        for d in &cst.diagnostics {
            let sp = Span::new(
                d.span.start,
                d.span.end,
                u32::try_from(d.span.line).unwrap_or(1),
                u32::try_from(d.span.col).unwrap_or(1),
            );
            error_spans.push(sp);
            diagnostics.push(IdeDiagnostic {
                range: IdeRange::from_bytes(src, d.span.start, d.span.end),
                severity: IdeSeverity::Error,
                code: Some("parse-error".to_owned()),
                message: d.message.clone(),
                hint: Some(format!("CPCT+ repair: {}", d.repair)),
                fix: None,
                related: Vec::new(),
            });
        }

        // 2. Resilient partial AST recovery + static checking (healthy top-level decls still
        // type-check even when a sibling function has syntax errors!). `masked` is the
        // offset-preserving source the recovered program was parsed from.
        let (partial_program, masked) = match parse_program(&text) {
            Ok(prog) => (prog, None),
            Err(err) => {
                if diagnostics.is_empty() {
                    if let Some(sp) = err.span() {
                        error_spans.push(sp);
                    }
                    diagnostics.push(lang_error_to_diagnostic(src, &err));
                }
                recover_healthy_top_items(&text, &cst)
            }
        };
        let entry_src = masked.as_deref().unwrap_or(&text);

        let mut link = WorkspaceLink {
            path: uri_to_local_path(uri).map(|p| canonical_or_raw(&p)),
            root_module: "main".to_owned(),
            module_files: BTreeMap::new(),
        };
        let base_dir = link
            .path
            .as_deref()
            .map(|p| p.parent().unwrap_or_else(|| Path::new(".")).to_path_buf());
        let entry_mode = link
            .path
            .as_deref()
            .map_or(kayo_lang_core::lang::LoadMode::World1, |p| {
                load_mode_for_entry(p, self.confined_root.as_deref())
            });
        let mut has_imports = false;
        for item in &partial_program.items {
            let (package, module) = match item {
                TopItem::Import {
                    package, module, ..
                } => (package.as_deref(), module.as_str()),
                TopItem::UseLawGroup(u) => (u.package.as_deref(), u.module.as_str()),
                _ => continue,
            };
            has_imports = true;
            if let Some(entry_path) = link.path.as_deref()
                && let Some(resolved_path) = kayo_lang_core::lang::resolve_import_path_for_file(
                    entry_path,
                    package,
                    module,
                    self.confined_root.as_deref(),
                    entry_mode,
                )
            {
                if package.is_none() || package == Some("crate") {
                    link.module_files
                        .insert(module.to_owned(), canonical_or_raw(&resolved_path));
                }
            } else if package.is_none()
                && let Some(base) = &base_dir
            {
                link.module_files.insert(
                    module.to_owned(),
                    canonical_or_raw(&base.join(format!("{module}.kayo"))),
                );
            }
        }

        let mut core = None;
        let mut digests = None;
        let mut linked_program = None;
        if !partial_program.items.is_empty() || !partial_program.tests.is_empty() {
            let entry_path = link.path.clone();
            let outcome = match (entry_path.as_deref(), base_dir.as_deref()) {
                (Some(path), Some(_base)) if has_imports => self
                    .elaborate_linked(path, entry_src, pending)
                    .map(|(program, sources, elaborated)| {
                        link = workspace_link_for_loaded(path, &program, &sources);
                        (Some(program), elaborated)
                    }),
                _ => check_and_elaborate(&partial_program).map(|c| (None, c)),
            };
            match outcome {
                Ok((program, elaborated)) => {
                    digests = Some(elaborated.digest_table());
                    core = Some(elaborated);
                    linked_program = program;
                }
                Err(err) => {
                    record_failed_link_origins(&mut link, prev_link_files, &err);
                    match link.path.as_deref() {
                        Some(path) if !error_is_local(path, entry_src, &err) => {
                            diagnostics.push(imported_module_diagnostic(
                                src,
                                &partial_program,
                                &link,
                                &err,
                            ));
                        }
                        _ => {
                            let overlaps_parse_err = err.span().is_some_and(|sp| {
                                error_spans
                                    .iter()
                                    .any(|ep| sp.start < ep.end && ep.start < sp.end)
                            });
                            if !overlaps_parse_err {
                                diagnostics.push(lang_error_to_diagnostic(src, &err));
                            }
                        }
                    }
                }
            }
        }

        // 3. Structural anti-smashing lint warnings directly over the cached `SyntaxArena`.
        for lint in lint_kayo_smashed_lines(&text, &cst) {
            diagnostics.push(IdeDiagnostic {
                range: IdeRange::from_bytes(src, lint.start, lint.end),
                severity: IdeSeverity::Warning,
                code: Some("smashed-line".to_owned()),
                message: lint.message,
                hint: Some("Add a trailing comma to expand cleanly across lines".to_owned()),
                fix: lint.fix,
                related: Vec::new(),
            });
        }

        // 4. Compute early-cutoff delta vs previous snapshot via `DefDigest { I, S, T }`.
        let cutoff = match (prev_digests, &digests) {
            (Some(before), Some(after)) => {
                EarlyCutoffSummary::from_blast_radius(&measure_blast_radius(before, after))
            }
            _ => EarlyCutoffSummary::default(),
        };

        let symbols = extract_kayo_symbols(src, &cst);
        let resolved = resolve_program_index(linked_program.as_ref().unwrap_or(&partial_program));

        DocumentSnapshot {
            uri: uri.to_owned(),
            text,
            line_index,
            cst,
            partial_program,
            linked_program,
            resolved,
            link,
            core,
            digests,
            diagnostics,
            symbols,
            cutoff,
        }
    }

    fn elaborate_linked(
        &self,
        entry: &Path,
        entry_src: &str,
        pending: Option<&DocumentSnapshot>,
    ) -> Result<(Program, Vec<kayo_lang_core::lang::LoadedSource>, CoreProgram), LangError> {
        let mut overrides = BTreeMap::new();
        for doc in self.docs.values().chain(pending) {
            if let Some(path) = &doc.link.path {
                overrides.insert(path.clone(), doc.text.clone());
            }
        }
        overrides.insert(entry.to_path_buf(), entry_src.to_owned());
        let mode = load_mode_for_entry(entry, self.confined_root.as_deref());
        kayo_lang_core::lang::load_and_elaborate_with_sources_confined_and_mode(
            entry,
            &overrides,
            self.confined_root.as_deref(),
            mode,
        )
    }

    /// Formats an open document using the resilient CST-native formatter (`FMT-4`), reusing the
    /// cached `doc.cst` directly without re-parsing!
    ///
    /// # Errors
    /// Returns [`FormatError`] only when `uri` is not open.
    pub fn format_document(&self, uri: &str) -> Result<String, FormatError> {
        let Some(doc) = self.docs.get(uri) else {
            return Err(FormatError::InputParse(LangError::parse(
                Span::new(0, 0, 1, 1),
                format!("document not open: {uri}"),
            )));
        };
        Ok(format_kayo_resilient_from_parsed(&doc.text, &doc.cst).formatted)
    }

    /// Formats only the top-level declaration(s) overlapping the 1-based `(start_line, start_col)`
    /// to `(end_line, end_col)` range (`FMT-4`), reusing `doc.cst` directly without re-parsing.
    ///
    /// # Errors
    /// Returns [`FormatError`] when `uri` is not open or range formatting fails.
    pub fn format_range(
        &self,
        uri: &str,
        start_line: u32,
        start_col: u32,
        end_line: u32,
        end_col: u32,
    ) -> Result<Option<(IdeRange, String)>, FormatError> {
        let Some(doc) = self.docs.get(uri) else {
            return Err(FormatError::InputParse(LangError::parse(
                Span::new(0, 0, 1, 1),
                format!("document not open: {uri}"),
            )));
        };
        let start_byte = doc.offset(start_line, start_col).unwrap_or(0);
        let end_byte = doc.offset(end_line, end_col).unwrap_or(doc.text.len());
        let Some((es, ee, new_text)) =
            format_kayo_range_from_parsed(&doc.text, &doc.cst, start_byte, end_byte)?
        else {
            return Ok(None);
        };
        Ok(Some((doc.range(es, ee), new_text)))
    }

    /// Sorts contiguous top-level `import` blocks in `uri` (for LSP `source.organizeImports`).
    ///
    /// # Errors
    /// Returns [`FormatError`] if the document is not open or fails to parse.
    pub fn sort_imports(&self, uri: &str) -> Result<Option<String>, FormatError> {
        let Some(doc) = self.docs.get(uri) else {
            return Err(FormatError::InputParse(LangError::parse(
                Span::new(0, 0, 1, 1),
                format!("document not open: {uri}"),
            )));
        };
        let (sorted, changed) = sort_imports(&doc.text)?;
        Ok(changed.then_some(sorted))
    }

    /// Resolves hover markdown at 1-based `(line, col)` in `uri`, optionally querying live Z3
    /// proof verdicts (cached via `cache`) when hovering a `law` declaration.
    #[must_use]
    pub fn hover(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        prove_laws: bool,
        cache: Option<&dyn ArtifactCache>,
    ) -> Option<IdeHover> {
        let doc = self.docs.get(uri)?;
        let offset = doc.offset(line, col)?;
        let ((s, e), target) = target_at(doc, offset)?;
        let markdown = match &target {
            ResolvedTarget::Local { name, .. } => format!("```kayo\n(local) {name}\n```"),
            ResolvedTarget::Decl {
                module,
                namespace,
                name,
                ..
            } => {
                let program = doc.linked_program.as_ref().unwrap_or(&doc.partial_program);
                let item = find_item(program, module, *namespace, name)?;
                describe_item(item, doc.core.as_ref(), doc.digests.as_ref(), prove_laws, cache)?
            }
        };
        Some(IdeHover {
            markdown,
            range: doc.range(s, e),
        })
    }

    /// Resolves go-to-definition at 1-based `(line, col)` in `uri` (a cursor just past the last
    /// identifier byte still counts) from the scoped [`ResolvedIndex`]: locals, declarations,
    /// synthesized grammar/mapping callees, and imported declarations in their defining file,
    /// selecting the exact declared identifier token.
    #[must_use]
    pub fn goto_definition(&self, uri: &str, line: u32, col: u32) -> Option<IdeLocation> {
        let doc = self.docs.get(uri)?;
        let offset = doc.offset(line, col)?;
        let (_, target) = target_at(doc, offset)?;
        match target {
            ResolvedTarget::Local { name, def_span } => Some(IdeLocation {
                uri: doc.uri.clone(),
                range: doc.range(def_span.start, def_span.end),
                name,
                kind: "local".to_owned(),
            }),
            ResolvedTarget::Decl {
                module,
                namespace,
                name,
                def_span,
            } => {
                let site = def_site(doc, &module)?;
                let mut cache = BTreeMap::new();
                self.cache_site(&site, &mut cache);
                let view = self.site_view(&site, &cache)?;
                let (s, e) = decl_name_span(view.text, def_span, namespace, &name)
                    .or_else(|| ident_span(view.text, def_span, &name))
                    .unwrap_or((def_span.start, def_span.end));
                let range = view.range(s, e);
                let kind = view
                    .symbols
                    .iter()
                    .find(|sym| sym.name == name && sym.selection_range == range)
                    .map_or_else(|| namespace_label(namespace).to_owned(), |sym| sym.kind.clone());
                Some(IdeLocation {
                    uri: view.uri.to_owned(),
                    range,
                    name,
                    kind,
                })
            }
        }
    }

    /// Resolves every reference to the symbol at 1-based `(line, col)` in `uri`: locals within
    /// the document, declarations across every open document's import closure (matched by
    /// namespace, name, and defining file — never by spelling alone).
    #[must_use]
    pub fn references(&self, uri: &str, line: u32, col: u32) -> Vec<IdeLocation> {
        let Some(doc) = self.docs.get(uri) else {
            return Vec::new();
        };
        let Some((_, target)) = doc.offset(line, col).and_then(|o| target_at(doc, o)) else {
            return Vec::new();
        };
        match &target {
            ResolvedTarget::Local { name, .. } => doc
                .resolved
                .references_to(&target)
                .into_iter()
                .filter(|occ| occ.module == doc.link.root_module)
                .map(|occ| IdeLocation {
                    uri: doc.uri.clone(),
                    range: doc.range(occ.span.start, occ.span.end),
                    name: name.clone(),
                    kind: "local".to_owned(),
                })
                .collect(),
            ResolvedTarget::Decl {
                module,
                namespace,
                name,
                ..
            } => {
                let Some(site) = def_site(doc, module) else {
                    return Vec::new();
                };
                let kind = format!("{namespace:?}").to_lowercase();
                let mut cache = BTreeMap::new();
                let mut seen = BTreeSet::new();
                let mut out = Vec::new();
                let others = self.docs.values().filter(|d| d.uri != doc.uri);
                for holder in std::iter::once(doc).chain(others) {
                    for occ in &holder.resolved.occurrences {
                        let ResolvedTarget::Decl {
                            module: m,
                            namespace: ns,
                            name: n,
                            ..
                        } = &occ.target
                        else {
                            continue;
                        };
                        if ns != namespace || n != name || def_site(holder, m).as_ref() != Some(&site) {
                            continue;
                        }
                        let Some(occ_site) = def_site(holder, &occ.module) else {
                            continue;
                        };
                        self.cache_site(&occ_site, &mut cache);
                        let Some(view) = self.site_view(&occ_site, &cache) else {
                            continue;
                        };
                        if seen.insert((view.uri.to_owned(), occ.span.start, occ.span.end)) {
                            out.push(IdeLocation {
                                uri: view.uri.to_owned(),
                                range: view.range(occ.span.start, occ.span.end),
                                name: name.clone(),
                                kind: kind.clone(),
                            });
                        }
                    }
                }
                out
            }
        }
    }

    /// Computes safe workspace-wide rename edits for the symbol at 1-based `(line, col)` in
    /// `uri`, narrowing every occurrence and definition span to an exact identifier token
    /// matching the target symbol name.
    ///
    /// # Errors
    /// Returns an error message and emits no edits if `new_name` is not a valid identifier, no
    /// renameable symbol is found at `(line, col)`, any occurrence or definition span cannot be
    /// narrowed to an exact identifier token matching the symbol name (for example parameter type
    /// annotations recorded on the parameter name or synthesized `G_parse_str` callees), or any
    /// resulting edit spans overlap.
    #[expect(clippy::too_many_lines, reason = "validates local and cross-file declaration rename spans safely")]
    pub fn rename_edits(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        new_name: &str,
    ) -> Result<BTreeMap<String, Vec<(IdeRange, String)>>, String> {
        if !is_valid_ident(new_name) {
            return Err(format!("invalid rename target identifier `{new_name}`"));
        }
        let Some(doc) = self.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        if doc_has_blocking_errors(doc) {
            return Err(format!(
                "cannot safely rename: document `{uri}` has parse, link, or resolution errors"
            ));
        }
        let Some(cursor_offset) = doc.offset(line, col) else {
            return Err("no renameable symbol at position".to_owned());
        };
        let Some((_, target)) = target_at(doc, cursor_offset) else {
            return Err("no renameable symbol at position".to_owned());
        };

        let mut raw_edits: BTreeMap<String, BTreeMap<(usize, usize), String>> = BTreeMap::new();
        let mut shorthand_edits: BTreeMap<String, BTreeMap<(usize, usize), usize>> =
            BTreeMap::new();
        let mut cache = BTreeMap::new();

        let subject = match &target {
            ResolvedTarget::Local { name, def_span } => {
                let mut seen_narrowed = BTreeSet::new();
                let binder_key = (
                    doc.link.root_module.clone(),
                    name.clone(),
                    def_span.start,
                    def_span.end,
                );
                let Some((_, sites)) = doc.resolved.local_binders.get(&binder_key) else {
                    return Err(format!(
                        "cannot safely rename `{name}`: binding is not a tracked local binder"
                    ));
                };
                let mut first_site_shorthand_span = None;
                for (site_idx, &site) in sites.iter().enumerate() {
                    let Some(((ds, de), expand_shorthand)) =
                        narrow_local_binder(&doc.text, site, name)
                    else {
                        return Err(format!(
                            "cannot safely rename local `{name}`: definition span cannot be narrowed uniquely to `{name}`"
                        ));
                    };
                    if !seen_narrowed.insert((ds, de)) {
                        return Err(format!(
                            "cannot safely rename local `{name}`: multiple binder sites narrow to the same span"
                        ));
                    }
                    let replacement = if expand_shorthand {
                        if site_idx == 0 {
                            first_site_shorthand_span = Some((ds, de));
                        }
                        shorthand_edits
                            .entry(doc.uri.clone())
                            .or_default()
                            .insert((ds, de), name.len() + 2);
                        format!("{name}: {new_name}")
                    } else {
                        new_name.to_owned()
                    };
                    raw_edits
                        .entry(doc.uri.clone())
                        .or_default()
                        .insert((ds, de), replacement);
                }
                for occ in doc.resolved.references_to(&target) {
                    if occ.module != doc.link.root_module {
                        continue;
                    }
                    let Some(((s, e), expand_shorthand)) =
                        narrow_occurrence(&doc.text, occ, name)
                    else {
                        return Err(format!(
                            "cannot safely rename local `{name}`: occurrence span cannot be narrowed uniquely to `{name}`"
                        ));
                    };
                    if !seen_narrowed.insert((s, e)) {
                        return Err(format!(
                            "cannot safely rename local `{name}`: distinct occurrences narrow to the same span"
                        ));
                    }
                    let replacement = if expand_shorthand {
                        shorthand_edits
                            .entry(doc.uri.clone())
                            .or_default()
                            .insert((s, e), name.len() + 2);
                        format!("{name}: {new_name}")
                    } else {
                        new_name.to_owned()
                    };
                    raw_edits
                        .entry(doc.uri.clone())
                        .or_default()
                        .insert((s, e), replacement);
                }
                RenameSubject::Local {
                    uri: doc.uri.clone(),
                    old_name: name.clone(),
                    def_span: *def_span,
                    first_site_shorthand_span,
                }
            }
            ResolvedTarget::Decl {
                module,
                namespace,
                name,
                def_span,
            } => {
                let doc_program = doc.linked_program.as_ref().unwrap_or(&doc.partial_program);
                let source_name = doc_program.decl_modules.source_name(name).into_owned();
                if *namespace == DeclNamespace::LawGroup {
                    return Err(format!(
                        "cannot safely rename `law_group` `{source_name}`: law_group references are not tracked for rename"
                    ));
                }
                let Some(site) = def_site(doc, module) else {
                    return Err(format!("cannot locate definition site for `{source_name}`"));
                };
                if let DefSite::File(site_path) = &site {
                    if let Some(def_doc) = self.open_doc_at(site_path)
                        && doc_has_blocking_errors(def_doc)
                    {
                        return Err(format!(
                            "cannot safely rename `{source_name}`: defining document `{}` has parse, link, or resolution errors",
                            def_doc.uri
                        ));
                    }
                    let site_parent = site_path.parent();
                    let module_stem = site_path
                        .file_stem()
                        .and_then(std::ffi::OsStr::to_str)
                        .unwrap_or("");
                    for other in self.docs.values() {
                        let other_program = other
                            .linked_program
                            .as_ref()
                            .unwrap_or(&other.partial_program);
                        let is_dependent = other
                            .link
                            .module_files
                            .values()
                            .any(|p| p == site_path)
                            || other.resolved.occurrences.iter().any(|occ| {
                                matches!(
                                    &occ.target,
                                    ResolvedTarget::Decl {
                                        module: m,
                                        namespace: ns,
                                        name: n,
                                        ..
                                    } if ns == namespace
                                        && other_program.decl_modules.source_name(n) == source_name
                                        && def_site(other, m).as_ref() == Some(&site)
                                )
                            })
                            || (!other.cst.is_ok()
                                && other.link.path.as_deref() != Some(site_path.as_path())
                                && other.link.path.as_deref().and_then(Path::parent) == site_parent
                                && !module_stem.is_empty()
                                && other.text.contains("import")
                                && other.text.contains(module_stem));
                        if is_dependent && doc_has_blocking_errors(other) {
                            return Err(format!(
                                "cannot safely rename `{source_name}`: open dependent `{}` has parse, link, or resolution errors",
                                other.uri
                            ));
                        }
                    }
                }
                self.cache_site(&site, &mut cache);
                let Some(def_view) = self.site_view(&site, &cache) else {
                    return Err(format!("cannot read defining document for `{source_name}`"));
                };
                let def_uri = def_view.uri.to_owned();
                if let DefSite::File(site_path) = &site {
                    let key = (*namespace, source_name.clone());
                    let is_pub = self.open_doc_at(site_path).map_or_else(
                        || parse_program(def_view.text).is_ok_and(|p| p.pub_decls.contains(&key)),
                        |d| d.partial_program.pub_decls.contains(&key),
                    );
                    if is_pub {
                        self.check_closed_disk_importers(site_path, &source_name)?;
                    }
                }
                let Some((ds, de)) =
                    decl_name_span(def_view.text, *def_span, *namespace, &source_name)
                else {
                    return Err(format!(
                        "cannot safely rename `{source_name}`: definition span does not contain an exact `{source_name}` declaration header"
                    ));
                };
                raw_edits
                    .entry(def_uri.clone())
                    .or_default()
                    .insert((ds, de), new_name.to_owned());

                let others = self.docs.values().filter(|d| d.uri != doc.uri);
                for holder in std::iter::once(doc).chain(others) {
                    let holder_program = holder
                        .linked_program
                        .as_ref()
                        .unwrap_or(&holder.partial_program);
                    let mut holder_seen = BTreeSet::new();
                    for occ in &holder.resolved.occurrences {
                        let ResolvedTarget::Decl {
                            module: m,
                            namespace: ns,
                            name: n,
                            ..
                        } = &occ.target
                        else {
                            continue;
                        };
                        if ns != namespace
                            || holder_program.decl_modules.source_name(n) != source_name
                            || def_site(holder, m).as_ref() != Some(&site)
                        {
                            continue;
                        }
                        let Some(occ_site) = def_site(holder, &occ.module) else {
                            return Err(format!(
                                "cannot safely rename `{source_name}`: missing site for occurrence module `{}`",
                                occ.module
                            ));
                        };
                        self.cache_site(&occ_site, &mut cache);
                        let Some(view) = self.site_view(&occ_site, &cache) else {
                            return Err(format!(
                                "cannot safely rename `{source_name}`: cannot read source for occurrence module `{}`",
                                occ.module
                            ));
                        };
                        let Some(((s, e), expand_shorthand)) =
                            narrow_occurrence(view.text, occ, &source_name)
                        else {
                            return Err(format!(
                                "cannot safely rename `{source_name}`: occurrence in `{}` cannot be narrowed uniquely to `{source_name}`",
                                view.uri
                            ));
                        };
                        if !holder_seen.insert((view.uri.to_owned(), s, e)) {
                            return Err(format!(
                                "cannot safely rename `{source_name}`: multiple occurrences in `{}` narrow to the same token",
                                view.uri
                            ));
                        }
                        let replacement = if expand_shorthand {
                            shorthand_edits
                                .entry(view.uri.to_owned())
                                .or_default()
                                .insert((s, e), source_name.len() + 2);
                            format!("{source_name}: {new_name}")
                        } else {
                            new_name.to_owned()
                        };
                        let entry = raw_edits.entry(view.uri.to_owned()).or_default();
                        if let Some(prev) = entry.get(&(s, e))
                            && prev != &replacement
                        {
                            return Err(format!(
                                "cannot safely rename `{source_name}`: conflicting edits at the same span in `{}`",
                                view.uri
                            ));
                        }
                        entry.insert((s, e), replacement);
                    }
                }
                RenameSubject::Decl {
                    def_uri,
                    namespace: *namespace,
                    old_name: source_name,
                }
            }
        };

        let cursor_in_origin_edit = raw_edits.get(&doc.uri).is_some_and(|spans| {
            spans
                .keys()
                .any(|&(s, e)| s <= cursor_offset && cursor_offset <= e)
        });
        if !cursor_in_origin_edit {
            return Err("no renameable symbol at position".to_owned());
        }

        let mut edited_texts: BTreeMap<String, String> = BTreeMap::new();
        let mut edited_programs: BTreeMap<String, Program> = BTreeMap::new();
        let mut edit_maps: BTreeMap<String, EditOffsetMap> = BTreeMap::new();
        let mut edits_by_uri: BTreeMap<String, Vec<(IdeRange, String)>> = BTreeMap::new();
        for (edit_uri, spans) in &raw_edits {
            let mut prev_end: Option<usize> = None;
            for &(s, e) in spans.keys() {
                if let Some(pe) = prev_end
                    && s < pe
                {
                    return Err(format!(
                        "cannot safely rename: overlapping edit spans in `{edit_uri}`"
                    ));
                }
                prev_end = Some(e);
            }
            let view = self
                .docs
                .get(edit_uri)
                .map(|d| SourceView {
                    uri: &d.uri,
                    text: &d.text,
                    index: &d.line_index,
                    symbols: &d.symbols,
                })
                .or_else(|| {
                    cache.values().find(|d| &d.uri == edit_uri).map(|d| SourceView {
                        uri: &d.uri,
                        text: &d.text,
                        index: &d.index,
                        symbols: &[],
                    })
                })
                .ok_or_else(|| format!("missing source view for `{edit_uri}`"))?;
            let edited = apply_byte_edits(view.text, spans);
            let parsed = parse_program(&edited).map_err(|err| {
                format!("cannot safely rename: edited `{edit_uri}` fails to parse: {err}")
            })?;
            edit_maps.insert(
                edit_uri.clone(),
                EditOffsetMap::new(spans, shorthand_edits.get(edit_uri)),
            );
            edited_texts.insert(edit_uri.clone(), edited);
            edited_programs.insert(edit_uri.clone(), parsed);
            let list = spans
                .iter()
                .map(|(&(s, e), rep)| (view.range(s, e), rep.clone()))
                .collect();
            edits_by_uri.insert(edit_uri.clone(), list);
        }

        self.validate_rename_semantics(
            &subject,
            new_name,
            &edited_texts,
            &edited_programs,
            &edit_maps,
            &cache,
        )?;

        Ok(edits_by_uri)
    }

    fn canonical_module_uri(&self, link: &WorkspaceLink, doc_uri: &str, module: &str) -> String {
        if module == link.root_module {
            return doc_uri.to_owned();
        }
        if let Some(path) = link.module_files.get(module) {
            if let Some(open) = self.open_doc_at(path) {
                return open.uri.clone();
            }
            return file_uri_from_path(path);
        }
        format!("module:{module}")
    }

    fn check_closed_disk_importers(&self, site_path: &Path, old_name: &str) -> Result<(), String> {
        if !site_path.is_file() {
            return Ok(());
        }
        let mut watched: BTreeSet<PathBuf> = BTreeSet::new();
        watched.insert(site_path.to_path_buf());
        loop {
            let mut added = false;
            for open in self.docs.values() {
                let Some(open_path) = open.link.path.as_deref() else {
                    continue;
                };
                if watched.contains(open_path) {
                    continue;
                }
                let open_mode = load_mode_for_entry(open_path, self.confined_root.as_deref());
                let open_dir = open_path.parent().unwrap_or_else(|| Path::new("."));
                let reexports = open.partial_program.items.iter().any(|item| {
                    let TopItem::Import {
                        is_pub: true,
                        package,
                        module,
                        names,
                        ..
                    } = item
                    else {
                        return false;
                    };
                    if !names.is_empty() && !names.iter().any(|n| n == old_name) {
                        return false;
                    }
                    let target = kayo_lang_core::lang::resolve_import_path_for_file(
                        open_path,
                        package.as_deref(),
                        module,
                        self.confined_root.as_deref(),
                        open_mode,
                    )
                    .or_else(|| {
                        package
                            .is_none()
                            .then(|| open_dir.join(format!("{module}.kayo")))
                    });
                    target.is_some_and(|p| watched.contains(&canonical_or_raw(&p)))
                });
                if reexports {
                    watched.insert(open_path.to_path_buf());
                    added = true;
                }
            }
            if !added {
                break;
            }
        }

        let candidates = self.collect_closed_kayo_candidates(site_path, old_name)?;
        for cand in candidates {
            let canon = canonical_or_raw(&cand);
            if watched.contains(&canon) || self.open_doc_at(&canon).is_some() {
                continue;
            }
            self.check_closed_candidate(&canon, &watched, old_name)?;
        }
        Ok(())
    }

    fn check_closed_candidate(
        &self,
        canon: &Path,
        watched: &BTreeSet<PathBuf>,
        old_name: &str,
    ) -> Result<(), String> {
        let Ok(text) = std::fs::read_to_string(canon) else {
            return Ok(());
        };
        if !text.contains("import") {
            return Ok(());
        }
        let cand_mode = load_mode_for_entry(canon, self.confined_root.as_deref());
        if let Ok(prog) = parse_program(&text) {
            let cand_dir = canon.parent().unwrap_or_else(|| Path::new("."));
            for item in &prog.items {
                let TopItem::Import {
                    package,
                    module,
                    names,
                    ..
                } = item
                else {
                    continue;
                };
                if !names.is_empty() && !names.iter().any(|n| n == old_name) {
                    continue;
                }
                if let Some(resolved) = kayo_lang_core::lang::resolve_import_path_for_file(
                    canon,
                    package.as_deref(),
                    module,
                    self.confined_root.as_deref(),
                    cand_mode,
                ) {
                    if watched.contains(&canonical_or_raw(&resolved)) {
                        return Err(format!(
                            "cannot safely rename `{old_name}`: unopened file `{}` imports it",
                            canon.display()
                        ));
                    }
                } else if package.is_none() {
                    let target = canonical_or_raw(&cand_dir.join(format!("{module}.kayo")));
                    if watched.contains(&target) {
                        return Err(format!(
                            "cannot safely rename `{old_name}`: unopened file `{}` imports it",
                            canon.display()
                        ));
                    }
                } else if watched.iter().any(|w| {
                    w.file_stem().and_then(std::ffi::OsStr::to_str) == Some(module.as_str())
                }) {
                    let imports_watched = match kayo_lang_core::lang::load_program_and_sources_confined_with_mode(
                        canon,
                        &BTreeMap::new(),
                        self.confined_root.as_deref(),
                        cand_mode,
                    ) {
                        Ok((_, sources)) => sources
                            .iter()
                            .any(|s| watched.contains(&canonical_or_raw(&s.file))),
                        Err(_) => true,
                    };
                    if imports_watched {
                        return Err(format!(
                            "cannot safely rename `{old_name}`: unopened file `{}` imports it",
                            canon.display()
                        ));
                    }
                }
            }
        } else {
            let mentions_watched = text.contains("crate")
                || watched.iter().any(|w| {
                    w.parent() == canon.parent()
                        && w.file_stem()
                            .and_then(std::ffi::OsStr::to_str)
                            .is_some_and(|stem| text.contains(stem))
                });
            if mentions_watched && text.contains(old_name) {
                return Err(format!(
                    "cannot safely rename `{old_name}`: unopened file `{}` appears to import it and has parse errors",
                    canon.display()
                ));
            }
        }
        Ok(())
    }

    fn collect_closed_kayo_candidates(
        &self,
        site_path: &Path,
        old_name: &str,
    ) -> Result<Vec<PathBuf>, String> {
        const MAX_SCAN: usize = 2048;
        self.collect_closed_kayo_candidates_with_limit(site_path, old_name, MAX_SCAN)
    }

    fn collect_closed_kayo_candidates_with_limit(
        &self,
        site_path: &Path,
        old_name: &str,
        max_scan: usize,
    ) -> Result<Vec<PathBuf>, String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();

        if let Some(root) = &self.confined_root {
            scan_kayo_dir_recursive(root.clone(), old_name, max_scan, &mut out, &mut seen)?;
            return Ok(out);
        }

        let temp_dir = canonical_or_raw(&std::env::temp_dir());
        let is_broad_dir = |dir: &Path| {
            let canon = canonical_or_raw(dir);
            canon.parent().is_none() || canon == temp_dir
        };
        let mut recursive_roots = BTreeSet::new();
        for ws_root in &self.workspace_roots {
            if !is_broad_dir(ws_root) {
                recursive_roots.insert(canonical_or_raw(ws_root));
            }
        }
        if let Some(manifest_root) = enclosing_manifest_dir(site_path, None)
            && !is_broad_dir(&manifest_root)
        {
            recursive_roots.insert(canonical_or_raw(&manifest_root));
        }
        for open in self.docs.values() {
            if let Some(open_path) = open.link.path.as_deref()
                && let Some(manifest_root) = enclosing_manifest_dir(open_path, None)
                && !is_broad_dir(&manifest_root)
            {
                recursive_roots.insert(canonical_or_raw(&manifest_root));
            }
        }
        let minimal_roots: Vec<PathBuf> = recursive_roots
            .iter()
            .filter(|r| {
                !recursive_roots
                    .iter()
                    .any(|other| other != *r && path_covered_by_recursive_scan(other, r))
            })
            .cloned()
            .collect();
        for root in &minimal_roots {
            scan_kayo_dir_recursive(root.clone(), old_name, max_scan, &mut out, &mut seen)?;
        }

        let mut dirs = BTreeSet::new();
        for dir in site_path
            .parent()
            .into_iter()
            .chain(self.docs.values().filter_map(|o| o.link.path.as_deref().and_then(Path::parent)))
            .filter(|d| !is_broad_dir(d))
        {
            let canon = canonical_or_raw(dir);
            if !minimal_roots
                .iter()
                .any(|r| path_covered_by_recursive_scan(r, &canon))
            {
                dirs.insert(canon);
            }
        }
        for dir in dirs {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let Ok(ft) = entry.file_type() else {
                    continue;
                };
                let path = entry.path();
                if ft.is_file()
                    && path.extension().and_then(std::ffi::OsStr::to_str) == Some("kayo")
                {
                    push_kayo_candidate(path, old_name, max_scan, &mut out, &mut seen)?;
                }
            }
        }
        Ok(out)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "validates post-edit resolution, static checks, binding equivalence, and local shadowing across open and cached documents"
    )]
    fn validate_rename_semantics(
        &self,
        subject: &RenameSubject,
        new_name: &str,
        edited_texts: &BTreeMap<String, String>,
        edited_programs: &BTreeMap<String, Program>,
        edit_maps: &BTreeMap<String, EditOffsetMap>,
        cache: &BTreeMap<PathBuf, DiskSource>,
    ) -> Result<(), String> {
        let mut post_overrides: BTreeMap<PathBuf, String> = BTreeMap::new();
        let mut pre_overrides: BTreeMap<PathBuf, String> = BTreeMap::new();
        for doc in self.docs.values() {
            if let Some(path) = &doc.link.path {
                pre_overrides.insert(path.clone(), doc.text.clone());
                post_overrides.insert(path.clone(), doc.text.clone());
            }
        }
        let mut edited_paths: BTreeSet<PathBuf> = BTreeSet::new();
        for (edit_uri, edited_text) in edited_texts {
            let path = self
                .docs
                .get(edit_uri)
                .and_then(|d| d.link.path.clone())
                .or_else(|| {
                    cache
                        .iter()
                        .find(|(_, d)| &d.uri == edit_uri)
                        .map(|(p, _)| p.clone())
                })
                .or_else(|| uri_to_local_path(edit_uri).map(|p| canonical_or_raw(&p)));
            if let Some(p) = path {
                edited_paths.insert(p.clone());
                post_overrides.insert(p, edited_text.clone());
            }
        }

        for holder in self.docs.values() {
            let affected = edited_texts.contains_key(&holder.uri)
                || holder
                    .link
                    .module_files
                    .values()
                    .any(|p| edited_paths.contains(p));
            if !affected {
                continue;
            }
            let pre_program = holder
                .linked_program
                .as_ref()
                .unwrap_or(&holder.partial_program);
            let post_partial = edited_programs
                .get(&holder.uri)
                .unwrap_or(&holder.partial_program);
            let needs_linked = holder.linked_program.is_some() || program_has_imports(post_partial);
            let (post_program, post_link) = if needs_linked
                && let Some(path) = holder.link.path.as_deref()
            {
                let mode = load_mode_for_entry(path, self.confined_root.as_deref());
                let (prog, sources) = kayo_lang_core::lang::load_program_and_sources_confined_with_mode(
                    path,
                    &post_overrides,
                    self.confined_root.as_deref(),
                    mode,
                )
                .map_err(|err| {
                    format!(
                        "cannot safely rename to `{new_name}`: post-edit loading failed for `{}`: {err}",
                        holder.uri
                    )
                })?;
                let link = workspace_link_for_loaded(path, &prog, &sources);
                (prog, link)
            } else {
                (post_partial.clone(), holder.link.clone())
            };
            self.validate_document_binding_preservation(
                &holder.uri,
                pre_program,
                &holder.resolved,
                &holder.link,
                &post_program,
                &post_link,
                subject,
                new_name,
                edit_maps,
            )?;
        }

        for (disk_path, disk) in cache {
            if self.docs.contains_key(&disk.uri) || !edited_texts.contains_key(&disk.uri) {
                continue;
            }
            let pre_partial = parse_program(&disk.text).map_err(|err| {
                format!(
                    "cannot safely rename to `{new_name}`: failed to parse `{}`: {err}",
                    disk.uri
                )
            })?;
            let post_partial = edited_programs
                .get(&disk.uri)
                .ok_or_else(|| format!("missing edited program for `{}`", disk.uri))?;
            let disk_mode = load_mode_for_entry(disk_path, self.confined_root.as_deref());
            let (pre_program, pre_link) = if program_has_imports(&pre_partial) {
                let (prog, sources) = kayo_lang_core::lang::load_program_and_sources_confined_with_mode(
                    disk_path,
                    &pre_overrides,
                    self.confined_root.as_deref(),
                    disk_mode,
                )
                .map_err(|err| {
                    format!(
                        "cannot safely rename to `{new_name}`: failed to load `{}`: {err}",
                        disk.uri
                    )
                })?;
                let link = workspace_link_for_loaded(disk_path, &prog, &sources);
                (prog, link)
            } else {
                let link = WorkspaceLink {
                    path: Some(disk_path.clone()),
                    root_module: "main".to_owned(),
                    module_files: BTreeMap::new(),
                };
                (pre_partial, link)
            };
            let pre_resolved = resolve_program_index(&pre_program);
            let (post_program, post_link) = if program_has_imports(post_partial) {
                let (prog, sources) = kayo_lang_core::lang::load_program_and_sources_confined_with_mode(
                    disk_path,
                    &post_overrides,
                    self.confined_root.as_deref(),
                    disk_mode,
                )
                .map_err(|err| {
                    format!(
                        "cannot safely rename to `{new_name}`: post-edit loading failed for `{}`: {err}",
                        disk.uri
                    )
                })?;
                let link = workspace_link_for_loaded(disk_path, &prog, &sources);
                (prog, link)
            } else {
                let link = WorkspaceLink {
                    path: Some(disk_path.clone()),
                    root_module: "main".to_owned(),
                    module_files: BTreeMap::new(),
                };
                (post_partial.clone(), link)
            };
            self.validate_document_binding_preservation(
                &disk.uri,
                &pre_program,
                &pre_resolved,
                &pre_link,
                &post_program,
                &post_link,
                subject,
                new_name,
                edit_maps,
            )?;
        }

        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "strict resolution, elaboration, binding bijection, and local-shadowing check for one document"
    )]
    fn validate_document_binding_preservation(
        &self,
        doc_uri: &str,
        pre_program: &Program,
        pre_resolved: &ResolvedIndex,
        pre_link: &WorkspaceLink,
        post_program: &Program,
        post_link: &WorkspaceLink,
        subject: &RenameSubject,
        new_name: &str,
        edit_maps: &BTreeMap<String, EditOffsetMap>,
    ) -> Result<(), String> {
        let post_desugared = desugar_program(post_program).map_err(|err| {
            format!("cannot safely rename to `{new_name}`: desugaring `{doc_uri}` failed: {err}")
        })?;
        let post_decls = Declarations::new(&post_desugared);
        let post_table = resolve_program_strict(&post_desugared, &post_decls).map_err(|err| {
            format!(
                "cannot safely rename to `{new_name}`: name resolution failed in `{doc_uri}`: {err}"
            )
        })?;
        let post_resolved = &post_table.index;

        check_and_elaborate_with_options(post_program, false).map_err(|err| {
            format!(
                "cannot safely rename to `{new_name}`: static check failed in `{doc_uri}`: {err}"
            )
        })?;

        let mut expected_occs: BTreeMap<(String, usize, usize), BTreeMap<CanonTarget, usize>> =
            BTreeMap::new();
        for occ in &pre_resolved.occurrences {
            let occ_uri = self.canonical_module_uri(pre_link, doc_uri, &occ.module);
            let (occ_start, occ_end) =
                map_span_in(edit_maps, &occ_uri, occ.span.start, occ.span.end);
            let exp_target = match &occ.target {
                ResolvedTarget::Local { name, def_span } => {
                    let is_subject = matches!(
                        subject,
                        RenameSubject::Local {
                            uri: s_uri,
                            old_name,
                            def_span: s_def,
                            ..
                        } if s_uri == &occ_uri && old_name == name && *s_def == *def_span
                    );
                    let (def_start, def_end) = match subject {
                        RenameSubject::Local {
                            first_site_shorthand_span: Some((ss, se)),
                            ..
                        } if is_subject => map_span_in(edit_maps, &occ_uri, *ss, *se),
                        _ => map_span_in(edit_maps, &occ_uri, def_span.start, def_span.end),
                    };
                    CanonTarget::Local {
                        uri: occ_uri.clone(),
                        name: if is_subject {
                            new_name.to_owned()
                        } else {
                            name.clone()
                        },
                        def_start,
                        def_end,
                    }
                }
                ResolvedTarget::Decl {
                    module,
                    namespace,
                    name,
                    def_span,
                } => {
                    let def_uri = self.canonical_module_uri(pre_link, doc_uri, module);
                    let src_name = pre_program.decl_modules.source_name(name);
                    let is_subject = matches!(
                        subject,
                        RenameSubject::Decl {
                            def_uri: s_uri,
                            namespace: s_ns,
                            old_name,
                        } if s_uri == &def_uri && s_ns == namespace && old_name == src_name.as_ref()
                    );
                    let (def_start, def_end) =
                        map_span_in(edit_maps, &def_uri, def_span.start, def_span.end);
                    CanonTarget::Decl {
                        uri: def_uri,
                        namespace: *namespace,
                        name: if is_subject {
                            new_name.to_owned()
                        } else {
                            src_name.into_owned()
                        },
                        def_start,
                        def_end,
                    }
                }
            };
            *expected_occs
                .entry((occ_uri, occ_start, occ_end))
                .or_default()
                .entry(exp_target)
                .or_insert(0) += 1;
        }

        let mut actual_occs: BTreeMap<(String, usize, usize), BTreeMap<CanonTarget, usize>> =
            BTreeMap::new();
        for occ in &post_resolved.occurrences {
            let occ_uri = self.canonical_module_uri(post_link, doc_uri, &occ.module);
            let act_target = match &occ.target {
                ResolvedTarget::Local { name, def_span } => CanonTarget::Local {
                    uri: occ_uri.clone(),
                    name: name.clone(),
                    def_start: def_span.start,
                    def_end: def_span.end,
                },
                ResolvedTarget::Decl {
                    module,
                    namespace,
                    name,
                    def_span,
                } => {
                    let def_uri = self.canonical_module_uri(post_link, doc_uri, module);
                    let src_name = post_program.decl_modules.source_name(name).into_owned();
                    CanonTarget::Decl {
                        uri: def_uri,
                        namespace: *namespace,
                        name: src_name,
                        def_start: def_span.start,
                        def_end: def_span.end,
                    }
                }
            };
            *actual_occs
                .entry((occ_uri, occ.span.start, occ.span.end))
                .or_default()
                .entry(act_target)
                .or_insert(0) += 1;
        }

        if expected_occs != actual_occs {
            return Err(format!(
                "cannot safely rename to `{new_name}`: rename would capture or alter bindings in `{doc_uri}`"
            ));
        }

        let mut expected_binders: BTreeMap<(String, String, usize, usize), usize> =
            BTreeMap::new();
        for ((module, name, _, _), (def_span, sites)) in &pre_resolved.local_binders {
            let binder_uri = self.canonical_module_uri(pre_link, doc_uri, module);
            let is_subject = matches!(
                subject,
                RenameSubject::Local {
                    uri: s_uri,
                    old_name,
                    def_span: s_def,
                    ..
                } if s_uri == &binder_uri && old_name == name && *s_def == *def_span
            );
            let (def_start, def_end) = match subject {
                RenameSubject::Local {
                    first_site_shorthand_span: Some((ss, se)),
                    ..
                } if is_subject => map_span_in(edit_maps, &binder_uri, *ss, *se),
                _ => map_span_in(edit_maps, &binder_uri, def_span.start, def_span.end),
            };
            let exp_name = if is_subject {
                new_name.to_owned()
            } else {
                name.clone()
            };
            *expected_binders
                .entry((binder_uri, exp_name, def_start, def_end))
                .or_insert(0) += sites.len();
        }

        let mut actual_binders: BTreeMap<(String, String, usize, usize), usize> = BTreeMap::new();
        for ((module, name, _, _), (def_span, sites)) in &post_resolved.local_binders {
            let binder_uri = self.canonical_module_uri(post_link, doc_uri, module);
            *actual_binders
                .entry((binder_uri, name.clone(), def_span.start, def_span.end))
                .or_insert(0) += sites.len();
        }

        if expected_binders != actual_binders {
            return Err(format!(
                "cannot safely rename to `{new_name}`: rename would collide local bindings in `{doc_uri}`"
            ));
        }

        let pre_desugared = desugar_program(pre_program).unwrap_or_else(|_| pre_program.clone());
        let pre_decls = Declarations::new(&pre_desugared);
        let pre_shadowed: BTreeSet<(String, usize, usize, String)> =
            collect_local_shadowed_calls(&pre_desugared, &pre_decls)
                .into_iter()
                .map(|(module, span, callee)| {
                    let call_uri = self.canonical_module_uri(pre_link, doc_uri, &module);
                    let (ms, me) = map_span_in(edit_maps, &call_uri, span.start, span.end);
                    (call_uri, ms, me, callee)
                })
                .collect();
        for (module, span, callee) in collect_local_shadowed_calls(&post_desugared, &post_decls) {
            let call_uri = self.canonical_module_uri(post_link, doc_uri, &module);
            if !pre_shadowed.contains(&(call_uri, span.start, span.end, callee.clone())) {
                return Err(format!(
                    "cannot safely rename to `{new_name}`: call `{callee}(...)` in `{doc_uri}` would be shadowed by a local binding in scope"
                ));
            }
        }

        Ok(())
    }

    fn open_doc_at(&self, path: &Path) -> Option<&DocumentSnapshot> {
        self.docs
            .values()
            .find(|d| d.link.path.as_deref() == Some(path))
    }

    fn cache_site(&self, site: &DefSite, cache: &mut BTreeMap<PathBuf, DiskSource>) {
        if let DefSite::File(path) = site
            && self.open_doc_at(path).is_none()
            && !cache.contains_key(path)
            && let Ok(text) = std::fs::read_to_string(path)
        {
            let index = LineIndex::new(&text);
            cache.insert(
                path.clone(),
                DiskSource {
                    uri: file_uri_from_path(path),
                    text,
                    index,
                },
            );
        }
    }

    fn site_view<'a>(
        &'a self,
        site: &DefSite,
        cache: &'a BTreeMap<PathBuf, DiskSource>,
    ) -> Option<SourceView<'a>> {
        let open = match site {
            DefSite::Doc(uri) => self.docs.get(uri),
            DefSite::File(path) => self.open_doc_at(path),
        };
        if let Some(doc) = open {
            return Some(SourceView {
                uri: &doc.uri,
                text: &doc.text,
                index: &doc.line_index,
                symbols: &doc.symbols,
            });
        }
        let DefSite::File(path) = site else {
            return None;
        };
        cache.get(path).map(|d| SourceView {
            uri: &d.uri,
            text: &d.text,
            index: &d.index,
            symbols: &[],
        })
    }

    /// Computes stratified [`IdeBlastRadius`] (`DefDigest { I, S, T }` + `reverse_cone`) for a
    /// named declaration in `uri`.
    #[must_use]
    pub fn blast_radius_of(&self, uri: &str, decl_name: &str) -> Option<IdeBlastRadius> {
        let doc = self.docs.get(uri)?;
        let table = doc.digests.as_ref()?;
        let (key, def) = table
            .defs
            .iter()
            .find(|(k, _)| k.1 == decl_name || format!("{:?}::{}", k.0, k.1) == decl_name)?;
        let mut seeds = BTreeSet::new();
        seeds.insert(key.clone());
        let cone = reverse_cone(table, &seeds);
        Some(IdeBlastRadius {
            decl: format!("{:?}::{}", key.0, key.1),
            interface_digest: def.interface.to_string(),
            semantic_digest: def.semantic.to_string(),
            transitive_digest: def.transitive.to_string(),
            reverse_cone: cone
                .into_iter()
                .map(|k| format!("{:?}::{}", k.0, k.1))
                .collect(),
        })
    }

    /// Runs cached Z3 law proofs on `uri` (for `kayo inspect --prove` and LSP proof overlays).
    #[must_use]
    pub fn prove_laws(
        &self,
        uri: &str,
        cache: Option<&dyn ArtifactCache>,
    ) -> Vec<LawProofEntry> {
        let Some(core) = self.docs.get(uri).and_then(|d| d.core.as_ref()) else {
            return Vec::new();
        };
        run_cached_z3_laws(core, cache)
    }
}

fn run_cached_z3_laws(core: &CoreProgram, cache: Option<&dyn ArtifactCache>) -> Vec<LawProofEntry> {
    if core.laws.is_empty() {
        return Vec::new();
    }
    LAW_PROVER_CALLBACK
        .get()
        .map_or_else(Vec::new, |prover| prover(core, cache))
}

/// Identity of the file (or, for non-`file:` URIs, the open document) defining a module.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum DefSite {
    File(PathBuf),
    Doc(String),
}

fn def_site(doc: &DocumentSnapshot, module: &str) -> Option<DefSite> {
    if module == doc.link.root_module {
        return Some(
            doc.link
                .path
                .clone()
                .map_or_else(|| DefSite::Doc(doc.uri.clone()), DefSite::File),
        );
    }
    doc.link.module_files.get(module).cloned().map(DefSite::File)
}

/// Unopened module read from disk for navigation results.
struct DiskSource {
    uri: String,
    text: String,
    index: LineIndex,
}

#[derive(Clone, Copy)]
struct SourceView<'a> {
    uri: &'a str,
    text: &'a str,
    index: &'a LineIndex,
    symbols: &'a [IdeSymbol],
}

impl SourceView<'_> {
    fn range(&self, start: usize, end: usize) -> IdeRange {
        IdeRange::from_bytes(LineText::indexed(self.text, self.index), start, end)
    }
}

/// Innermost resolved occurrence (or declared name) under the cursor. The end is inclusive so
/// a cursor right after an identifier still resolves it; a declaration's own identifier token
/// always wins over whole-item type/header occurrences, and an occurrence strictly containing the
/// cursor wins over one merely ending there (`a+b` with the cursor before `b` resolves `b`).
fn target_at(doc: &DocumentSnapshot, offset: usize) -> Option<((usize, usize), ResolvedTarget)> {
    let root = doc.link.root_module.as_str();
    let (line, col) = doc.line_index.line_col(&doc.text, offset);
    if let Some(sym) = doc
        .symbols
        .iter()
        .find(|s| s.selection_range.contains(line, col))
        && let Some((s0, s1)) = doc.byte_range(sym.selection_range)
        && let Some(((namespace, name), (module, def_span))) = doc
            .resolved
            .decls
            .iter()
            .find(|((_, n), (m, sp))| *n == sym.name && m == root && sp.start <= s0 && s1 <= sp.end)
    {
        return Some((
            (s0, s1),
            ResolvedTarget::Decl {
                module: module.clone(),
                namespace: *namespace,
                name: name.clone(),
                def_span: *def_span,
            },
        ));
    }
    let mut best: Option<((usize, usize), ResolvedTarget)> = None;
    let mut consider = |span_pair: (usize, usize), target: ResolvedTarget| {
        let (s, e) = span_pair;
        if !(s <= offset && offset <= e) {
            return;
        }
        let rank = (s < offset && offset == e, e.saturating_sub(s));
        let replace = best.as_ref().is_none_or(|((bs, be), _)| {
            let best_rank = (*bs < offset && offset == *be, be.saturating_sub(*bs));
            rank < best_rank
        });
        if replace {
            best = Some((span_pair, target));
        }
    };
    for occ in &doc.resolved.occurrences {
        if occ.module != root {
            continue;
        }
        let (s, e) = match occ.kind {
            OccurrenceKind::ImportItem | OccurrenceKind::AmbiguousImportItem => {
                let target_name = match &occ.target {
                    ResolvedTarget::Decl { name, .. } | ResolvedTarget::Local { name, .. } => {
                        name.as_str()
                    }
                };
                let Some(narrowed) = narrow_import_item_span(&doc.text, occ.span, target_name)
                else {
                    continue;
                };
                narrowed
            }
            _ => (occ.span.start, occ.span.end),
        };
        consider((s, e), occ.target.clone());
    }
    for ((module, name, _, _), (def_span, sites)) in &doc.resolved.local_binders {
        if module != root {
            continue;
        }
        for &site in sites {
            if let Some(((s, e), _)) = narrow_local_binder(&doc.text, site, name) {
                consider(
                    (s, e),
                    ResolvedTarget::Local {
                        name: name.clone(),
                        def_span: *def_span,
                    },
                );
            }
        }
    }
    best
}

fn doc_has_blocking_errors(doc: &DocumentSnapshot) -> bool {
    !doc.cst.is_ok()
        || doc
            .diagnostics
            .iter()
            .any(|d| d.severity == IdeSeverity::Error)
        || (doc.core.is_none()
            && (!doc.partial_program.items.is_empty() || !doc.partial_program.tests.is_empty()))
}

fn apply_byte_edits(text: &str, spans: &BTreeMap<(usize, usize), String>) -> String {
    let mut out = text.to_owned();
    for (&(s, e), rep) in spans.iter().rev() {
        out.replace_range(s..e, rep);
    }
    out
}

#[derive(Debug, Clone)]
enum RenameSubject {
    Local {
        uri: String,
        old_name: String,
        def_span: Span,
        first_site_shorthand_span: Option<(usize, usize)>,
    },
    Decl {
        def_uri: String,
        namespace: DeclNamespace,
        old_name: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum CanonTarget {
    Local {
        uri: String,
        name: String,
        def_start: usize,
        def_end: usize,
    },
    Decl {
        uri: String,
        namespace: DeclNamespace,
        name: String,
        def_start: usize,
        def_end: usize,
    },
}

struct EditSpanEntry {
    old_start: usize,
    old_end: usize,
    new_start: usize,
    new_end: usize,
    delta: isize,
    shorthand_prefix_len: Option<usize>,
}

struct EditOffsetMap {
    entries: Vec<EditSpanEntry>,
}

impl EditOffsetMap {
    fn new(
        spans: &BTreeMap<(usize, usize), String>,
        shorthand: Option<&BTreeMap<(usize, usize), usize>>,
    ) -> Self {
        let mut entries = Vec::with_capacity(spans.len());
        let mut shift: isize = 0;
        for (&(old_start, old_end), rep) in spans {
            let old_s = isize::try_from(old_start).unwrap_or(0);
            let old_len = isize::try_from(old_end.saturating_sub(old_start)).unwrap_or(0);
            let rep_len = isize::try_from(rep.len()).unwrap_or(0);
            let new_start = usize::try_from(old_s + shift).unwrap_or(0);
            let new_end = new_start + rep.len();
            let delta = rep_len - old_len;
            let shorthand_prefix_len = shorthand.and_then(|m| m.get(&(old_start, old_end)).copied());
            entries.push(EditSpanEntry {
                old_start,
                old_end,
                new_start,
                new_end,
                delta,
                shorthand_prefix_len,
            });
            shift += delta;
        }
        Self { entries }
    }

    fn map_span(&self, old_start: usize, old_end: usize) -> (usize, usize) {
        if let Ok(idx) = self.entries.binary_search_by_key(&old_start, |e| e.old_start) {
            let entry = &self.entries[idx];
            if entry.old_end == old_end {
                let start = entry.new_start + entry.shorthand_prefix_len.unwrap_or(0);
                return (start, entry.new_end);
            }
        }
        let mut start_shift: isize = 0;
        let mut end_shift: isize = 0;
        for entry in &self.entries {
            if entry.old_end <= old_start {
                start_shift += entry.delta;
            }
            if entry.old_end <= old_end {
                end_shift += entry.delta;
            }
        }
        let mapped_start =
            usize::try_from(isize::try_from(old_start).unwrap_or(0) + start_shift).unwrap_or(0);
        let mapped_end =
            usize::try_from(isize::try_from(old_end).unwrap_or(0) + end_shift).unwrap_or(0);
        (mapped_start, mapped_end)
    }
}

fn map_span_in(
    edit_maps: &BTreeMap<String, EditOffsetMap>,
    uri: &str,
    start: usize,
    end: usize,
) -> (usize, usize) {
    edit_maps
        .get(uri)
        .map_or((start, end), |m| m.map_span(start, end))
}

fn program_has_imports(program: &Program) -> bool {
    program
        .items
        .iter()
        .any(|item| matches!(item, TopItem::Import { .. } | TopItem::UseLawGroup(_)))
}

fn push_kayo_candidate(
    path: PathBuf,
    old_name: &str,
    max_scan: usize,
    out: &mut Vec<PathBuf>,
    seen: &mut BTreeSet<PathBuf>,
) -> Result<(), String> {
    let canon = canonical_or_raw(&path);
    if !seen.insert(canon) {
        return Ok(());
    }
    if out.len() >= max_scan {
        return Err(format!(
            "cannot safely rename `{old_name}`: workspace scan exceeded {max_scan} `.kayo` files; cannot prove no unopened importers exist"
        ));
    }
    out.push(path);
    Ok(())
}

fn is_skipped_scan_dir_name(name: &std::ffi::OsStr) -> bool {
    name.to_str()
        .is_some_and(|n| n.starts_with('.') || matches!(n, "target" | "node_modules"))
}

fn path_covered_by_recursive_scan(root: &Path, candidate: &Path) -> bool {
    let Ok(rel) = candidate.strip_prefix(root) else {
        return false;
    };
    !rel.components().any(|c| match c {
        std::path::Component::Normal(name) => is_skipped_scan_dir_name(name),
        _ => false,
    })
}

fn scan_kayo_dir_recursive(
    root: PathBuf,
    old_name: &str,
    max_scan: usize,
    out: &mut Vec<PathBuf>,
    seen: &mut BTreeSet<PathBuf>,
) -> Result<(), String> {
    let mut stack = vec![root];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            let path = entry.path();
            if ft.is_dir() {
                let skip = path.file_name().is_some_and(is_skipped_scan_dir_name);
                if !skip {
                    stack.push(path);
                }
            } else if ft.is_file()
                && path.extension().and_then(std::ffi::OsStr::to_str) == Some("kayo")
            {
                push_kayo_candidate(path, old_name, max_scan, out, seen)?;
            }
        }
    }
    Ok(())
}

fn enclosing_manifest_dir(entry: &Path, confined_root: Option<&Path>) -> Option<PathBuf> {
    let canon_entry = canonical_or_raw(entry);
    let canon_confined = confined_root.map(canonical_or_raw);
    canon_entry
        .ancestors()
        .skip(1)
        .take_while(|dir| {
            canon_confined
                .as_deref()
                .is_none_or(|root| dir.starts_with(root))
        })
        .find(|dir| dir.join("kayo.toml").is_file())
        .map(Path::to_path_buf)
}

fn load_mode_for_entry(entry: &Path, confined_root: Option<&Path>) -> kayo_lang_core::lang::LoadMode {
    let canon_entry = canonical_or_raw(entry);
    let Some(manifest_dir) = enclosing_manifest_dir(&canon_entry, confined_root) else {
        return kayo_lang_core::lang::LoadMode::World1;
    };
    let Ok(manifest) = kayo_lang_core::lang::manifest::KayoManifest::load(&manifest_dir) else {
        return kayo_lang_core::lang::LoadMode::World1;
    };
    if manifest
        .tools
        .values()
        .any(|p| canonical_or_raw(&manifest.root_dir.join(p)) == canon_entry)
    {
        kayo_lang_core::lang::LoadMode::Tool
    } else {
        kayo_lang_core::lang::LoadMode::World1
    }
}

fn workspace_link_for_loaded(
    entry: &Path,
    program: &Program,
    sources: &[kayo_lang_core::lang::LoadedSource],
) -> WorkspaceLink {
    let root = program
        .modules
        .last()
        .map(|m| m.id.clone())
        .or_else(|| sources.first().map(|s| s.module.clone()))
        .unwrap_or_else(|| {
            entry
                .file_stem()
                .and_then(std::ffi::OsStr::to_str)
                .unwrap_or("main")
                .to_owned()
        });
    let mut module_files = BTreeMap::new();
    for src in sources {
        if src.module != root && !src.module.contains("::") {
            module_files.insert(src.module.clone(), canonical_or_raw(&src.file));
        }
    }
    WorkspaceLink {
        path: Some(canonical_or_raw(entry)),
        root_module: root,
        module_files,
    }
}

fn collect_local_shadowed_calls(
    program: &Program,
    decls: &Declarations<'_>,
) -> Vec<(String, Span, String)> {
    let mut out = Vec::new();
    let owner = |id| program.modules.iter().find(|m| m.items.contains(&id));
    for (id, item) in program.items.iter().enumerate() {
        let module = owner(id).map_or("main", |m| m.id.as_str());
        let mut walker = LocalCallShadowWalker {
            program,
            decls,
            module,
            locals: BTreeSet::new(),
            out: &mut out,
        };
        walker.item(item);
    }
    let test_module = program.modules.last().map_or("main", |m| m.id.as_str());
    let mut walker = LocalCallShadowWalker {
        program,
        decls,
        module: test_module,
        locals: BTreeSet::new(),
        out: &mut out,
    };
    for t in &program.tests {
        walker.binds(&t.hook_binds);
        walker.expr(&t.body);
    }
    out
}

struct LocalCallShadowWalker<'a, 'o> {
    program: &'a Program,
    decls: &'a Declarations<'a>,
    module: &'a str,
    locals: BTreeSet<String>,
    out: &'o mut Vec<(String, Span, String)>,
}

impl LocalCallShadowWalker<'_, '_> {
    fn enter_const_params(&mut self, params: &[GenericParam]) {
        for p in params {
            if let GenericParam::ConstNat { name, .. } = p {
                self.locals.insert(name.clone());
            }
        }
    }

    fn bind_pat(&mut self, pat: &Pat) {
        let mut spans = BTreeMap::new();
        collect_pat_spans(pat, &mut spans);
        self.locals.extend(spans.into_keys());
    }

    fn bind_state_pat(&mut self, pat: &StatePat, span: Span) {
        match pat {
            StatePat::Unit(_) => {}
            StatePat::Tuple(_, ps) => {
                for p in ps {
                    self.bind_pat(p);
                }
            }
            StatePat::Struct(_, fields) => {
                let mut spans = BTreeMap::new();
                collect_field_pat_spans(fields, span, &mut spans);
                self.locals.extend(spans.into_keys());
            }
        }
    }

    fn with_scope(&mut self, f: impl FnOnce(&mut Self)) {
        let saved = self.locals.clone();
        f(self);
        self.locals = saved;
    }

    fn item(&mut self, item: &TopItem) {
        match item {
            TopItem::Const { value, .. } => self.expr(value),
            TopItem::Fn(f) => self.with_scope(|this| {
                this.enter_const_params(&f.generic_params);
                for p in &f.params {
                    this.locals.insert(p.name.clone());
                }
                if let Some(req) = &f.requires {
                    this.expr(req);
                }
                if let Some(dec) = &f.decreases {
                    this.expr(dec);
                }
                this.expr(&f.body);
            }),
            TopItem::Query(q) => self.with_scope(|this| {
                for p in &q.params {
                    this.locals.insert(p.name.clone());
                }
                this.expr(&q.body);
            }),
            TopItem::Machine(m) => self.with_scope(|this| {
                this.enter_const_params(&m.generic_params);
                for (owner, tape) in this.decls.tapes.keys() {
                    if *owner == m.name {
                        this.locals.insert((*tape).to_owned());
                    }
                }
                for mi in &m.items {
                    if let MachineItem::Rule(r) = mi {
                        this.with_scope(|rule_this| rule_this.rule(r));
                    }
                }
            }),
            TopItem::Law(l) => self.with_scope(|this| this.law(l)),
            TopItem::Effect(h) | TopItem::Abi(h) => {
                for l in &h.laws {
                    self.with_scope(|this| this.law(l));
                }
            }
            TopItem::LawGroup(g) => {
                for l in &g.laws {
                    self.with_scope(|this| this.law(l));
                }
            }
            TopItem::Grammar(g) => self.grammar(&g.items),
            TopItem::Refinement(r) => {
                if let Some(e) = &r.map_expr {
                    self.expr(e);
                }
            }
            TopItem::Struct(_)
            | TopItem::Enum(_)
            | TopItem::Mapping(_)
            | TopItem::TapesGroup { .. }
            | TopItem::TokensGroup { .. }
            | TopItem::Relation(_)
            | TopItem::Import { .. }
            | TopItem::UseLawGroup(_) => {}
        }
    }

    fn law(&mut self, l: &LawDecl) {
        match &l.body {
            LawBody::ForallVal { params, body } => {
                for p in params {
                    self.locals.insert(p.name.clone());
                }
                self.expr(body);
            }
            LawBody::Expr(e) => self.expr(e),
            LawBody::Steps {
                machine,
                s1,
                s2,
                body,
                ..
            } => {
                if let Some(params) = self.decls.machine_generics.get(machine.as_str()).copied() {
                    self.enter_const_params(params);
                }
                self.locals.insert(s1.clone());
                self.locals.insert(s2.clone());
                self.expr(body);
            }
            LawBody::Runs {
                machine,
                first,
                mid,
                last,
                body,
                ..
            } => {
                if let Some(params) = self.decls.machine_generics.get(machine.as_str()).copied() {
                    self.enter_const_params(params);
                }
                for v in [first, last].into_iter().chain(mid) {
                    self.locals.insert(v.clone());
                }
                self.expr(body);
            }
        }
    }

    fn grammar(&mut self, items: &[GrammarItemDecl]) {
        for item in items {
            match item {
                GrammarItemDecl::NonTermBlock { items, params, .. } => self.with_scope(|this| {
                    for p in params {
                        this.locals.insert(p.name.clone());
                    }
                    this.grammar(items);
                }),
                GrammarItemDecl::Rule { items, guard, .. } => self.with_scope(|this| {
                    for sym in items {
                        match sym {
                            GrammarItem::Lit(_) => {}
                            GrammarItem::TokCap { var, .. } | GrammarItem::NonTerm(var) => {
                                this.locals.insert(var.clone());
                            }
                            GrammarItem::TokVariant { vars, .. } => {
                                for v in vars {
                                    this.locals.insert(v.clone());
                                }
                            }
                            GrammarItem::ByteRead { var, len_expr, .. } => {
                                if let Some(e) = len_expr.as_deref() {
                                    this.expr(e);
                                }
                                this.locals.insert(var.clone());
                            }
                            GrammarItem::TypedNonTerm { var, args, .. } => {
                                for a in args {
                                    this.expr(a);
                                }
                                this.locals.insert(var.clone());
                            }
                        }
                    }
                    if let Some(g) = guard.as_deref() {
                        this.expr(g);
                    }
                }),
                GrammarItemDecl::InlineToken(_)
                | GrammarItemDecl::Precedence { .. }
                | GrammarItemDecl::Format { .. } => {}
            }
        }
    }

    fn rule(&mut self, r: &RuleDecl) {
        for (name, _) in r.input.iter().chain(&r.extra_inputs) {
            self.locals.insert(name.clone());
        }
        if let Some(st) = &r.state_trans {
            self.bind_state_pat(&st.from, st.span);
        }
        for d in &r.diffs {
            self.bind_pat(&d.pat);
        }
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Let(p, e, _) => {
                    self.expr(e);
                    self.bind_pat(p);
                }
                WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => self.expr(e),
                WhereClause::RequiresElse(e, arm, _) => {
                    self.expr(e);
                    self.with_scope(|this| this.else_arm(arm));
                }
                WhereClause::LetElse(p, e, arm, _) => {
                    self.expr(e);
                    self.with_scope(|this| this.else_arm(arm));
                    self.bind_pat(p);
                }
            }
        }
        for d in &r.diffs {
            if let Some(after) = &d.after {
                self.expr(after);
            }
        }
        if let Some(ret) = &r.ret_expr {
            self.expr(ret);
        }
        if let Some(st) = &r.state_trans {
            self.state_expr(&st.to);
        }
    }

    fn else_arm(&mut self, arm: &kayo_lang_core::lang::ast::ElseArm) {
        for item in &arm.items {
            match item {
                ElseItem::Let(p, e, _) => {
                    self.expr(e);
                    self.bind_pat(p);
                }
                ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => self.expr(e),
                ElseItem::Goto(st, _) => self.state_expr(st),
            }
        }
    }

    fn state_expr(&mut self, se: &StateExpr) {
        match se {
            StateExpr::Unit(_) => {}
            StateExpr::Tuple(_, es) => {
                for e in es {
                    self.expr(e);
                }
            }
            StateExpr::Struct(_, fs) => {
                for (_, e) in fs {
                    self.expr(e);
                }
            }
            StateExpr::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for (p, st) in arms {
                    self.with_scope(|this| {
                        this.bind_pat(p);
                        this.state_expr(st);
                    });
                }
            }
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.expr(cond);
                self.state_expr(then_st);
                self.state_expr(else_st);
            }
        }
    }

    fn binds(&mut self, hbs: &[HookBind]) {
        for hb in hbs {
            for a in &hb.args {
                self.expr(a);
            }
            self.expr(&hb.result);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive traversal over every Expr variant"
    )]
    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for (p, b) in arms {
                    self.with_scope(|this| {
                        this.bind_pat(p);
                        this.expr(b);
                    });
                }
            }
            Expr::Pipe { lhs: a, rhs: b, .. }
            | Expr::Tuple(a, b, _, _)
            | Expr::Binary { lhs: a, rhs: b, .. }
            | Expr::ListCons {
                head: a, tail: b, ..
            } => {
                self.expr(a);
                self.expr(b);
            }
            Expr::TupleList(es, _) | Expr::List(es, _) => {
                for x in es {
                    self.expr(x);
                }
            }
            Expr::Let {
                pat, value, body, ..
            } => {
                self.expr(value);
                self.with_scope(|this| {
                    this.bind_pat(pat);
                    this.expr(body);
                });
            }
            Expr::IsPat { expr, .. }
            | Expr::Some(expr, _)
            | Expr::Ok(expr, _)
            | Expr::Err(expr, _)
            | Expr::Field { base: expr, .. }
            | Expr::Try(expr, _)
            | Expr::Unary { expr, .. }
            | Expr::Discard(expr, _) => self.expr(expr),
            Expr::Lambda { params, body, .. } => self.with_scope(|this| {
                for p in params {
                    this.bind_pat(p);
                }
                this.expr(body);
            }),
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                ..
            } => {
                self.expr(list);
                self.expr(init);
                self.with_scope(|this| {
                    this.locals.insert(acc_var.clone());
                    this.locals.insert(elem_var.clone());
                    this.expr(body);
                });
            }
            Expr::Forall { var, pred, .. } | Expr::Exists { var, pred, .. } => {
                self.with_scope(|this| {
                    this.locals.insert(var.clone());
                    this.expr(pred);
                });
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                self.expr(cond);
                self.expr(then_br);
                self.expr(else_br);
            }
            Expr::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                ..
            } => {
                self.expr(trace);
                self.with_scope(|this| {
                    for v in [s1, mid, s2] {
                        this.locals.insert(v.clone());
                    }
                    for c in clauses {
                        match c {
                            QueryClause::Requires(e, _) => this.expr(e),
                            QueryClause::RequiresForall { var, pred, .. } => {
                                this.with_scope(|inner| {
                                    inner.locals.insert(var.clone());
                                    inner.expr(pred);
                                });
                            }
                            QueryClause::Let(p, e, _) => {
                                this.expr(e);
                                this.bind_pat(p);
                            }
                        }
                    }
                    this.expr(then_br);
                });
                self.expr(else_br);
            }
            Expr::MachineInit {
                fields, hook_binds, ..
            } => {
                for (_, f) in fields {
                    self.expr(f);
                }
                self.binds(hook_binds);
            }
            Expr::MachineRun {
                fields,
                handle_arms,
                hook_binds,
                ..
            } => {
                for (_, f) in fields {
                    self.expr(f);
                }
                for h in handle_arms {
                    self.with_scope(|this| {
                        this.bind_state_pat(&h.state_pat, h.span);
                        this.expr(&h.arg);
                    });
                }
                self.binds(hook_binds);
            }
            Expr::QualCall { args, .. } => {
                for a in args.iter().flatten() {
                    self.expr(a);
                }
            }
            Expr::Call {
                callee, args, span, ..
            } => {
                let source_callee = self.program.decl_modules.source_name(callee);
                if self.locals.contains(source_callee.as_ref()) {
                    self.out
                        .push((self.module.to_owned(), *span, source_callee.into_owned()));
                }
                for a in args {
                    self.expr(a);
                }
            }
            Expr::MethodCall { base, args, .. } => {
                self.expr(base);
                for a in args {
                    self.expr(a);
                }
            }
            Expr::HandleEffect {
                expr: inner,
                handlers,
                ..
            } => {
                self.expr(inner);
                for (_, h) in handlers {
                    self.expr(h);
                }
            }
            Expr::CtorStruct { fields, .. } => {
                for (_, f) in fields {
                    self.expr(f);
                }
            }
            Expr::StructLit { base, fields, .. } => {
                if let Some(b) = base.as_deref() {
                    self.expr(b);
                }
                for (_, f) in fields {
                    self.expr(f);
                }
            }
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond);
                if let Some(r) = rest.as_deref() {
                    self.expr(r);
                }
            }
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::BigInt(_, _)
            | Expr::Float(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::None(_)
            | Expr::Var(_, _) => {}
        }
    }
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_valid_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    if !bytes
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        || !bytes.iter().all(|b| is_ident_byte(*b))
    {
        return false;
    }
    matches!(
        lex_kayo(s).as_deref(),
        Ok([
            kayo_lang_core::lang::token::Token {
                kind: TokenKind::Ident(ident),
                ..
            },
            kayo_lang_core::lang::token::Token {
                kind: TokenKind::Eof,
                ..
            }
        ]) if ident == s
    )
}

fn decl_name_span(
    text: &str,
    def_span: Span,
    namespace: DeclNamespace,
    name: &str,
) -> Option<(usize, usize)> {
    let slice = text.get(def_span.start..def_span.end.min(text.len()))?;
    let toks = lex_kayo(slice).ok()?;
    let mut i = 0usize;
    while i < toks.len() {
        match &toks[i].kind {
            TokenKind::Hash => {
                i += 1;
                if toks.get(i).is_some_and(|t| t.kind == TokenKind::LBracket) {
                    let mut depth = 0usize;
                    while i < toks.len() {
                        match toks[i].kind {
                            TokenKind::LBracket => depth += 1,
                            TokenKind::RBracket => {
                                depth = depth.saturating_sub(1);
                                if depth == 0 {
                                    i += 1;
                                    break;
                                }
                            }
                            _ => {}
                        }
                        i += 1;
                    }
                }
            }
            TokenKind::KwPub
            | TokenKind::KwPartial
            | TokenKind::KwLinear
            | TokenKind::KwAffine => i += 1,
            TokenKind::Ident(s) if s == "transparent" => i += 1,
            _ => break,
        }
    }
    let kw_tok = toks.get(i)?;
    let matches_kw = match namespace {
        DeclNamespace::Value => kw_tok.kind == TokenKind::KwFn,
        DeclNamespace::Type => matches!(kw_tok.kind, TokenKind::KwStruct | TokenKind::KwEnum),
        DeclNamespace::Constant => kw_tok.kind == TokenKind::KwConst,
        DeclNamespace::Query => kw_tok.kind == TokenKind::KwQuery,
        DeclNamespace::Machine => kw_tok.kind == TokenKind::KwMachine,
        DeclNamespace::Grammar => kw_tok.kind == TokenKind::KwGrammar,
        DeclNamespace::Mapping => kw_tok.kind == TokenKind::KwMapping,
        DeclNamespace::Law => kw_tok.kind == TokenKind::KwLaw,
        DeclNamespace::Effect => kw_tok.kind == TokenKind::KwEffect,
        DeclNamespace::Tapes => kw_tok.kind == TokenKind::KwTapes,
        DeclNamespace::Tokens => kw_tok.kind == TokenKind::KwTokens,
        DeclNamespace::Abi => matches!(&kw_tok.kind, TokenKind::Ident(s) if s == "abi"),
        DeclNamespace::Refinement => {
            matches!(&kw_tok.kind, TokenKind::Ident(s) if s == "refinement")
        }
        DeclNamespace::LawGroup => matches!(&kw_tok.kind, TokenKind::Ident(s) if s == "law_group"),
        DeclNamespace::Relation => matches!(&kw_tok.kind, TokenKind::Ident(s) if s == "relation"),
    };
    if !matches_kw {
        return None;
    }
    let name_tok = toks.get(i + 1)?;
    if matches!(&name_tok.kind, TokenKind::Ident(id) if id == name) {
        Some((
            def_span.start + name_tok.span.start,
            def_span.start + name_tok.span.end,
        ))
    } else {
        None
    }
}

fn ident_span_unique_lexed(text: &str, span: Span, name: &str) -> Option<(usize, usize)> {
    let slice = text.get(span.start..span.end.min(text.len()))?;
    let toks = lex_kayo(slice).ok()?;
    let mut found: Option<(usize, usize)> = None;
    for tok in &toks {
        if matches!(&tok.kind, TokenKind::Ident(id) if id == name) {
            if found.is_some() {
                return None;
            }
            found = Some((span.start + tok.span.start, span.start + tok.span.end));
        }
    }
    found
}

fn narrow_import_item_span(text: &str, span: Span, name: &str) -> Option<(usize, usize)> {
    let slice = text.get(span.start..span.end.min(text.len()))?;
    let toks = lex_kayo(slice).ok()?;
    let mut in_braces = false;
    let mut found: Option<(usize, usize)> = None;
    for tok in &toks {
        match &tok.kind {
            TokenKind::LBrace => in_braces = true,
            TokenKind::RBrace => in_braces = false,
            TokenKind::Ident(id) if in_braces && id == name => {
                if found.is_some() {
                    return None;
                }
                found = Some((span.start + tok.span.start, span.start + tok.span.end));
            }
            _ => {}
        }
    }
    found
}

fn narrow_tuple_variant_payload_span(text: &str, span: Span, name: &str) -> Option<(usize, usize)> {
    let slice = text.get(span.start..span.end.min(text.len()))?;
    let toks = lex_kayo(slice).ok()?;
    let mut depth = 0usize;
    let mut seen_paren = false;
    let mut found: Option<(usize, usize)> = None;
    for tok in &toks {
        match &tok.kind {
            TokenKind::LParen => {
                depth += 1;
                seen_paren = true;
            }
            TokenKind::RParen => {
                depth = depth.saturating_sub(1);
                if seen_paren && depth == 0 {
                    break;
                }
            }
            TokenKind::Ident(id) if depth >= 1 && id == name => {
                if found.is_some() {
                    return None;
                }
                found = Some((span.start + tok.span.start, span.start + tok.span.end));
            }
            _ => {}
        }
    }
    found
}

fn narrow_shorthand_field_pat_span(text: &str, span: Span, name: &str) -> Option<(usize, usize)> {
    let slice = text.get(span.start..span.end.min(text.len()))?;
    let toks = lex_kayo(slice).ok()?;
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut found: Option<(usize, usize)> = None;
    for (idx, tok) in toks.iter().enumerate() {
        match &tok.kind {
            TokenKind::LBrace => brace_depth += 1,
            TokenKind::RBrace => {
                brace_depth = brace_depth.saturating_sub(1);
                if brace_depth == 0 {
                    break;
                }
            }
            TokenKind::LParen => paren_depth += 1,
            TokenKind::RParen => paren_depth = paren_depth.saturating_sub(1),
            TokenKind::LBracket => bracket_depth += 1,
            TokenKind::RBracket => bracket_depth = bracket_depth.saturating_sub(1),
            TokenKind::Ident(id)
                if brace_depth == 1 && paren_depth == 0 && bracket_depth == 0 && id == name =>
            {
                let prev_ok = idx > 0
                    && matches!(
                        toks[idx - 1].kind,
                        TokenKind::LBrace | TokenKind::Comma
                    );
                let next_ok = toks.get(idx + 1).is_some_and(|next| {
                    matches!(next.kind, TokenKind::Comma | TokenKind::RBrace)
                });
                if prev_ok && next_ok {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((span.start + tok.span.start, span.start + tok.span.end));
                }
            }
            _ => {}
        }
    }
    found
}

fn is_expr_field_shorthand(text: &str, token_start: usize) -> bool {
    let Some(prefix) = text.get(..token_start) else {
        return false;
    };
    let Ok(toks) = lex_kayo(prefix) else {
        return false;
    };
    let last_non_eof = toks
        .iter()
        .rev()
        .find(|t| t.kind != TokenKind::Eof);
    matches!(
        last_non_eof.map(|t| &t.kind),
        Some(TokenKind::LBrace | TokenKind::Comma)
    )
}

fn narrow_local_binder(
    text: &str,
    site: LocalBinderSite,
    name: &str,
) -> Option<((usize, usize), bool)> {
    if site.is_field_shorthand {
        return narrow_shorthand_field_pat_span(text, site.span, name).map(|r| (r, true));
    }
    let slice = text.get(site.span.start..site.span.end.min(text.len()))?;
    let toks = lex_kayo(slice).ok()?;
    if let [t0, t1, ..] = toks.as_slice()
        && matches!(&t0.kind, TokenKind::Ident(id) if id == name)
        && t1.kind == TokenKind::At
    {
        return Some((
            (site.span.start + t0.span.start, site.span.start + t0.span.end),
            false,
        ));
    }
    ident_span_unique_lexed(text, site.span, name).map(|r| (r, false))
}

fn narrow_occurrence(
    text: &str,
    occ: &ResolvedOccurrence,
    name: &str,
) -> Option<((usize, usize), bool)> {
    match occ.kind {
        OccurrenceKind::TypeOnBinderSpan | OccurrenceKind::AmbiguousImportItem => None,
        OccurrenceKind::ImportItem => {
            narrow_import_item_span(text, occ.span, name).map(|r| (r, false))
        }
        OccurrenceKind::TupleVariantPayload => {
            narrow_tuple_variant_payload_span(text, occ.span, name).map(|r| (r, false))
        }
        OccurrenceKind::FieldInitSameName => {
            let (s, e) = ident_span_unique_lexed(text, occ.span, name)?;
            let shorthand = is_expr_field_shorthand(text, s);
            Some(((s, e), shorthand))
        }
        OccurrenceKind::CallCallee => {
            let slice = text.get(occ.span.start..occ.span.end.min(text.len()))?;
            let toks = lex_kayo(slice).ok()?;
            if let Some(tok) = toks.first()
                && matches!(&tok.kind, TokenKind::Ident(id) if id == name)
            {
                return Some((
                    (occ.span.start + tok.span.start, occ.span.start + tok.span.end),
                    false,
                ));
            }
            ident_span_unique_lexed(text, occ.span, name).map(|r| (r, false))
        }
        OccurrenceKind::LeadingTypeOrNs => {
            let slice = text.get(occ.span.start..occ.span.end.min(text.len()))?;
            let toks = lex_kayo(slice).ok()?;
            match toks.as_slice() {
                [tok, ..] if matches!(&tok.kind, TokenKind::Ident(id) if id == name) => Some((
                    (occ.span.start + tok.span.start, occ.span.start + tok.span.end),
                    false,
                )),
                [t0, tok, ..]
                    if t0.kind == TokenKind::KwNew
                        && matches!(&tok.kind, TokenKind::Ident(id) if id == name) =>
                {
                    Some((
                        (occ.span.start + tok.span.start, occ.span.start + tok.span.end),
                        false,
                    ))
                }
                _ => ident_span_unique_lexed(text, occ.span, name).map(|r| (r, false)),
            }
        }
        OccurrenceKind::General => {
            ident_span_unique_lexed(text, occ.span, name).map(|r| (r, false))
        }
    }
}

/// Exact byte span of the first identifier token spelled `name` inside `span` (whole tokens
/// only: `f` never matches inside `fn`, `e` never inside `enum`).
fn ident_span(text: &str, span: Span, name: &str) -> Option<(usize, usize)> {
    let slice = text.get(span.start..span.end.min(text.len()))?;
    let bytes = slice.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if is_ident_byte(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_ident_byte(bytes[i]) {
                i += 1;
            }
            if slice.get(start..i) == Some(name) {
                return Some((span.start + start, span.start + i));
            }
        } else {
            i += 1;
        }
    }
    None
}

const fn namespace_label(ns: DeclNamespace) -> &'static str {
    match ns {
        DeclNamespace::Constant => "const",
        DeclNamespace::Value => "fn",
        DeclNamespace::Query => "query",
        DeclNamespace::Type => "type",
        DeclNamespace::Machine => "machine",
        DeclNamespace::Grammar => "grammar",
        DeclNamespace::Mapping => "mapping",
        DeclNamespace::Law => "law",
        DeclNamespace::Effect => "effect",
        DeclNamespace::Tapes => "tapes",
        DeclNamespace::Tokens => "tokens",
        DeclNamespace::Abi => "abi",
        DeclNamespace::Refinement => "refinement",
        DeclNamespace::LawGroup => "law_group",
        DeclNamespace::Relation => "relation",
    }
}

/// The declaration `(namespace, name)` owned by `module` (any module when `program` was
/// parsed standalone and has no module table).
fn find_item<'p>(
    program: &'p Program,
    module: &str,
    namespace: DeclNamespace,
    name: &str,
) -> Option<&'p TopItem> {
    let is_target = |item: &&TopItem| {
        kayo_lang_core::lang::resolve::decl_key(item).is_some_and(|(ns, n)| ns == namespace && n == name)
    };
    if let Some(m) = program.modules.iter().find(|m| m.id == module) {
        return program.items.get(m.items.clone())?.iter().find(is_target);
    }
    program.items.iter().find(is_target)
}

fn canonical_or_raw(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

#[inline(never)]
fn record_failed_link_origins(
    link: &mut WorkspaceLink,
    prev_link_files: Option<&BTreeMap<String, PathBuf>>,
    err: &LangError,
) {
    if let Some(prev_files) = prev_link_files {
        for (mod_id, file_path) in prev_files {
            link.module_files
                .entry(mod_id.clone())
                .or_insert_with(|| file_path.clone());
        }
    }
    if let Some(origin) = error_origin(err) {
        let origin_path = canonical_or_raw(Path::new(&origin));
        if link.path.as_deref() != Some(origin_path.as_path())
            && !link.module_files.values().any(|p| p == &origin_path)
        {
            let stem = origin_path
                .file_stem()
                .and_then(std::ffi::OsStr::to_str)
                .map_or_else(|| origin.clone(), str::to_owned);
            let key = if link.module_files.contains_key(&stem) {
                origin
            } else {
                stem
            };
            link.module_files.insert(key, origin_path);
        }
    }
}

/// Source file a load/elaboration error originates from (`Io` errors name the unreadable file).
fn error_origin(err: &LangError) -> Option<String> {
    match err {
        LangError::Io { context, .. } => Some(context.clone()),
        _ => err.source_path().map(str::to_owned),
    }
}

/// Whether a linked-elaboration error points into the entry document itself.
fn error_is_local(entry: &Path, entry_src: &str, err: &LangError) -> bool {
    error_origin(err).map_or_else(
        || {
            err.span()
                .is_none_or(|sp| kayo_lang_core::lang::diagnostics::span_matches_source(entry_src, sp))
        },
        |origin| canonical_or_raw(Path::new(&origin)) == entry,
    )
}

/// Reports an error raised inside the import closure at the `import` that pulls the failing
/// module in (the first `import` when the failure is transitive).
fn imported_module_diagnostic(
    src: LineText<'_>,
    partial: &Program,
    link: &WorkspaceLink,
    err: &LangError,
) -> IdeDiagnostic {
    let origin = error_origin(err);
    let failing_module = origin.as_deref().and_then(|o| {
        let file = canonical_or_raw(Path::new(o));
        link.module_files
            .iter()
            .find(|(_, f)| **f == file)
            .map(|(m, _)| m.clone())
    });
    let import_spans = partial.items.iter().filter_map(|item| match item {
        TopItem::Import { module, span, .. } => Some((module, *span)),
        TopItem::UseLawGroup(u) => Some((&u.module, u.span)),
        _ => None,
    });
    let anchor = import_spans
        .clone()
        .find(|(m, _)| failing_module.as_ref() == Some(*m))
        .or_else(|| import_spans.clone().next())
        .map(|(_, sp)| sp);
    let mut diag = lang_error_to_diagnostic(src, err);
    diag.range = anchor.map_or(
        IdeRange {
            start_line: 1,
            start_col: 1,
            end_line: 1,
            end_col: 1,
        },
        |sp| IdeRange::from_span(src, sp),
    );
    if err.refusal_code().is_none() {
        diag.code = Some("import-error".to_owned());
    }
    diag.message = origin.map_or_else(
        || format!("in imported module: {err}"),
        |o| format!("in imported module `{o}`: {err}"),
    );
    diag
}

fn describe_item(
    item: &TopItem,
    core: Option<&CoreProgram>,
    digests: Option<&CoreDigestTable>,
    prove_laws: bool,
    cache: Option<&dyn ArtifactCache>,
) -> Option<String> {
    {
        match item {
            TopItem::Fn(f) => {
                let params: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("{}: {:?}", p.name, p.ty))
                    .collect();
                let mut md = format!(
                    "```kayo\n{}fn {}({}) -> {:?}\n```",
                    if f.is_partial { "partial " } else { "" },
                    f.name,
                    params.join(", "),
                    f.ret_ty
                );
                append_digest_footer(&mut md, digests, DeclNamespace::Value, &f.name);
                return Some(md);
            }
            TopItem::Struct(s) => {
                let fields: Vec<String> = s
                    .fields
                    .iter()
                    .map(|f| format!("    {}: {:?},", f.name, f.ty))
                    .collect();
                let mut md = format!("```kayo\nstruct {} {{\n{}\n}}\n```", s.name, fields.join("\n"));
                append_digest_footer(&mut md, digests, DeclNamespace::Type, &s.name);
                return Some(md);
            }
            TopItem::Enum(e) => {
                let vars: Vec<String> = e.variants.iter().map(|v| format!("    {},", v.name)).collect();
                let mut md = format!("```kayo\nenum {} {{\n{}\n}}\n```", e.name, vars.join("\n"));
                append_digest_footer(&mut md, digests, DeclNamespace::Type, &e.name);
                return Some(md);
            }
            TopItem::Machine(m) => {
                let mut md = format!("```kayo\nmachine {}\n```", m.name);
                append_digest_footer(&mut md, digests, DeclNamespace::Machine, &m.name);
                return Some(md);
            }
            TopItem::Law(l) => {
                let mut md = format!("```kayo\nlaw {}\n```", l.name);
                if prove_laws
                    && let Some(c) = core
                    && let Some(entry) = run_cached_z3_laws(c, cache)
                        .into_iter()
                        .find(|e| e.name == l.name)
                {
                    let badge = match entry.status {
                        LawProofStatus::Proved => "Z3: Proved",
                        LawProofStatus::Refuted => "Z3: Refuted",
                        LawProofStatus::Unknown => "Z3: Unknown",
                        LawProofStatus::ToolError => "Z3: ToolError",
                        LawProofStatus::SoundnessFault => "Z3: SoundnessFault",
                    };
                    md.push_str("\n\n**");
                    md.push_str(badge);
                    md.push_str("**");
                    if let Some(detail) = entry.detail {
                        md.push_str("\n\n");
                        md.push_str(&detail);
                    }
                }
                append_digest_footer(&mut md, digests, DeclNamespace::Law, &l.name);
                return Some(md);
            }
            TopItem::Const { name, ty, .. } => {
                let mut md = format!("```kayo\nconst {name}: {ty:?}\n```");
                append_digest_footer(&mut md, digests, DeclNamespace::Constant, name);
                return Some(md);
            }
            TopItem::Query(q) => {
                return Some(format!("```kayo\nquery {}(...) -> {:?}\n```", q.name, q.ret_ty));
            }
            TopItem::Effect(e) => {
                let ops: Vec<String> = e.fns.iter().map(|f| format!("    fn {}(...);", f.name)).collect();
                return Some(format!("```kayo\neffect {} {{\n{}\n}}\n```", e.name, ops.join("\n")));
            }
            TopItem::Grammar(g) => {
                return Some(format!(
                    "```kayo\ngrammar {}: {} <-> {}\n```",
                    g.name, g.source, g.ast_ty
                ));
            }
            TopItem::Mapping(m) => {
                return Some(format!(
                    "```kayo\nmapping {}: {:?} <-> {:?}\n```",
                    m.name, m.src_ty, m.dst_ty
                ));
            }
            _ => {}
        }
    }
    None
}

fn append_digest_footer(
    md: &mut String,
    digests: Option<&CoreDigestTable>,
    ns: DeclNamespace,
    name: &str,
) {
    if let Some(table) = digests
        && let Some(def) = table.defs.get(&(ns, name.to_owned()))
    {
        let i_short: String = def.interface.to_string().chars().take(12).collect();
        let t_short: String = def.transitive.to_string().chars().take(12).collect();
        let _ = write!(md, "\n\n`DefDigest` I=`{i_short}` T=`{t_short}`");
    }
}

fn lang_error_to_diagnostic(src: LineText<'_>, err: &LangError) -> IdeDiagnostic {
    let range = err.span().map_or(
        IdeRange {
            start_line: 1,
            start_col: 1,
            end_line: 1,
            end_col: 1,
        },
        |sp| IdeRange::from_span(src, sp),
    );
    let slug = err.refusal_code().unwrap_or("parse-error");
    let doc = lookup_diagnostic(slug);
    IdeDiagnostic {
        range,
        severity: IdeSeverity::Error,
        code: Some(slug.to_owned()),
        message: err.to_string(),
        hint: doc.map(|d| format!("{} — run `kayo explain {slug}`", d.summary)),
        fix: None,
        related: Vec::new(),
    }
}

fn collect_kayo_top_items(cst: &GrammarCstResult, node: NodeId, out: &mut Vec<NodeId>) {
    for &el in cst.arena.node_children(node) {
        if let Some(child) = el.as_node() {
            let cn = cst.arena.node(child);
            let is_wrapper = cst.prod_info(cn.kind).is_some_and(|m| {
                m.is_recursive_list || m.nonterm == "KProgram" || m.nonterm.starts_with("__many")
            });
            if is_wrapper {
                collect_kayo_top_items(cst, child, out);
            } else if cn.full_len > 0 {
                out.push(child);
            }
        }
    }
}

/// Replaces `range` in `buf` with ASCII spaces (preserving `'\n'`) so every surviving token keeps
/// its exact original byte offset, line, and column!
fn blank_range_preserving_newlines(buf: &mut [u8], start: usize, end: usize) {
    let end = end.min(buf.len());
    for b in &mut buf[start.min(end)..end] {
        if *b != b'\n' {
            *b = b' ';
        }
    }
}

/// Recovers every healthy top-level declaration, returning the program together with the
/// offset-preserving masked source it was parsed from (`None` when nothing was recovered).
fn recover_healthy_top_items(src: &str, cst: &GrammarCstResult) -> (Program, Option<String>) {
    let mut top = Vec::new();
    collect_kayo_top_items(cst, cst.arena.root, &mut top);

    // Mask out any error-containing top-level item with same-length spaces while keeping `\n`
    // intact, then parse once so every healthy declaration retains 100% exact spans! Only when
    // that single parse fails is each surviving item re-parsed on its own to find the culprit.
    let mut masked = src.as_bytes().to_vec();
    let mut survivors = Vec::new();
    for node in &top {
        let (s, e) = cst.arena.node_full_range(*node);
        if cst.arena.node(*node).has_error() {
            blank_range_preserving_newlines(&mut masked, s, e);
        } else {
            survivors.push((s, e));
        }
    }
    if !survivors.is_empty()
        && let Ok(masked_str) = String::from_utf8(masked.clone())
    {
        if let Ok(prog) = parse_program(&masked_str) {
            return (prog, Some(masked_str));
        }
        let mut any_healthy = false;
        for &(s, e) in &survivors {
            if src.get(s..e).is_some_and(|slice| parse_program(slice).is_ok()) {
                any_healthy = true;
            } else {
                blank_range_preserving_newlines(&mut masked, s, e);
            }
        }
        if any_healthy
            && let Ok(masked_str) = String::from_utf8(masked)
            && let Ok(prog) = parse_program(&masked_str)
        {
            return (prog, Some(masked_str));
        }
    }

    // Fallback: line-anchored top-level keyword slicing (handles errors where CPCT+ grouped two
    // sibling declarations under one `Error` node).
    let mut masked2 = src.as_bytes().to_vec();
    let mut starts: Vec<usize> = Vec::new();
    let mut off = 0usize;
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if [
            "pub ", "fn ", "partial ", "struct ", "linear ", "affine ", "enum ", "const ",
            "tapes ", "effect ", "law ", "mapping ", "tokens ", "grammar ", "machine ", "query ",
            "test ", "import ", "abi ", "refinement ", "law_group ", "relation ", "premise ",
            "transparent ", "use ", "#[",
        ]
        .iter()
        .any(|kw| trimmed.starts_with(kw))
        {
            starts.push(off);
        }
        off += line.len();
    }
    for (idx, &s) in starts.iter().enumerate() {
        let e = starts.get(idx + 1).copied().unwrap_or(src.len());
        if src.get(s..e).is_none_or(|sl| parse_program(sl).is_err()) {
            blank_range_preserving_newlines(&mut masked2, s, e);
        }
    }
    if let Ok(masked_str) = String::from_utf8(masked2)
        && let Ok(prog) = parse_program(&masked_str)
    {
        return (prog, Some(masked_str));
    }

    let empty = Program {
        items: Vec::new(),
        tests: Vec::new(),
        modules: Vec::new(),
        decl_modules: kayo_lang_core::lang::ast::DeclModules::default(),
        pub_decls: BTreeSet::new(),
    };
    (empty, None)
}

fn decl_kind_label_for_node(cst: &GrammarCstResult, node: NodeId) -> Option<&'static str> {
    let kind = cst.arena.node(node).kind;
    let meta = cst.prod_info(kind)?;
    match meta.ctor.as_deref() {
        Some("KTopItem::Pub") => {
            for &el in cst.arena.node_children(node) {
                if let Some(child) = el.as_node()
                    && let Some(lbl) = decl_kind_label_for_node(cst, child)
                {
                    return Some(lbl);
                }
            }
            None
        }
        None if meta.nonterm == "KTopItem" => {
            for &el in cst.arena.node_children(node) {
                if let Some(child) = el.as_node()
                    && let Some(lbl) = decl_kind_label_for_node(cst, child)
                {
                    return Some(lbl);
                }
            }
            None
        }
        Some("KTopItem::Const" | "KPubDecl::Const") => Some("const"),
        Some(
            "KTopItem::Struct"
            | "KTopItem::LinearStruct"
            | "KTopItem::AffineStruct"
            | "KPubDecl::Struct"
            | "KPubDecl::LinearStruct"
            | "KPubDecl::AffineStruct",
        ) => Some("struct"),
        Some("KTopItem::Enum" | "KPubDecl::Enum") => Some("enum"),
        Some("KTopItem::Fn" | "KPubDecl::Fn" | "KFnDecl::Fn" | "KFnDecl::PartialFn") => Some("fn"),
        Some("KTopItem::TapesGroup" | "KPubDecl::TapesGroup") => Some("tapes"),
        Some("KTopItem::Effect" | "KPubDecl::Effect") => Some("effect"),
        Some("KTopItem::Law" | "KPubDecl::Law") => cst
            .arena
            .node_children(node)
            .iter()
            .filter_map(|el| el.as_node())
            .find_map(|child| decl_kind_label_for_node(cst, child))
            .or(Some("law")),
        Some("KLawDecl::Law" | "KLawDecl::LawUsing") => Some("law"),
        Some("KLawDecl::Premise") => Some("premise"),
        Some("KTopItem::Abi") => Some("abi"),
        Some("KTopItem::Refinement") => Some("refinement"),
        Some("KTopItem::LawGroup") => Some("law_group"),
        Some("KTopItem::Relation") => Some("relation"),
        Some("KTopItem::Mapping" | "KPubDecl::Mapping") => Some("mapping"),
        Some("KTopItem::TokensGroup" | "KPubDecl::TokensGroup") => Some("tokens"),
        Some("KTopItem::Grammar" | "KPubDecl::Grammar") => Some("grammar"),
        Some("KTopItem::Machine" | "KPubDecl::Machine" | "KMachineDecl::Machine") => Some("machine"),
        Some("KTopItem::Query" | "KPubDecl::Query") => Some("query"),
        Some("KTestDecl::Test") => Some("test"),
        _ => None,
    }
}

fn extract_kayo_symbols(src: LineText<'_>, cst: &GrammarCstResult) -> Vec<IdeSymbol> {
    let mut top = Vec::new();
    collect_kayo_top_items(cst, cst.arena.root, &mut top);
    let arena = &cst.arena;
    let mut out = Vec::new();

    for node in top {
        let Some(kind_label) = decl_kind_label_for_node(cst, node) else {
            // Also recover header outline symbols from error-wrapped declarations on half-typed files!
            if arena.node(node).kind == GRAMMAR_ERROR_KIND {
                let (ns, ne) = arena.node_trimmed_range(node);
                scan_error_headers(src, ns, ne, &mut out);
            }
            continue;
        };
        let (ns, ne) = arena.node_trimmed_range(node);
        let nd = arena.node(node);
        if nd.first_tok == kayo_lang_core::lang::syntax_tree::ARENA_NO_TOKEN {
            continue;
        }
        let mut saw_decl_kw = false;
        for idx in (nd.first_tok as usize)..=(nd.last_tok as usize) {
            let tid = kayo_lang_core::lang::syntax_tree::TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
            let txt = arena.token_text(tid);
            if !saw_decl_kw {
                if txt == kind_label {
                    saw_decl_kw = true;
                }
                continue;
            }
            if txt
                .as_bytes()
                .first()
                .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
            {
                let (ss, se) = arena.token_trimmed_range(tid);
                out.push(IdeSymbol {
                    name: txt.to_owned(),
                    kind: kind_label.to_owned(),
                    range: IdeRange::from_bytes(src, ns, ne),
                    selection_range: IdeRange::from_bytes(src, ss, se),
                });
                break;
            }
        }
    }
    out
}

/// Recovers `kw name` declaration headers line by line from the error-wrapped byte range
/// `ns..ne`; the selection is the exact name token right after the keyword.
fn scan_error_headers(src: LineText<'_>, ns: usize, ne: usize, out: &mut Vec<IdeSymbol>) {
    let Some(slice) = src.text.get(ns..ne) else {
        return;
    };
    let mut rel_off = 0usize;
    for line in slice.split_inclusive('\n') {
        let trimmed = line.trim_start();
        let lead_ws = line.len() - trimmed.len();
        let after_pub = trimmed.strip_prefix("pub ").map_or(trimmed, str::trim_start);
        let after_transparent = after_pub
            .strip_prefix("transparent ")
            .map_or(after_pub, str::trim_start);
        let after_partial = after_transparent
            .strip_prefix("partial ")
            .map_or(after_transparent, str::trim_start);
        for kw in [
            "fn", "struct", "enum", "const", "tapes", "effect", "law", "mapping", "tokens",
            "grammar", "machine", "query", "test", "abi", "refinement", "law_group", "relation",
            "premise",
        ] {
            if let Some(rest) = after_partial.strip_prefix(kw)
                && rest.starts_with(char::is_whitespace)
            {
                let rest_trim = rest.trim_start();
                let name_len = rest_trim.bytes().take_while(|b| is_ident_byte(*b)).count();
                if name_len > 0 && !rest_trim.as_bytes()[0].is_ascii_digit() {
                    let name = &rest_trim[..name_len];
                    let line_start = ns + rel_off + lead_ws;
                    let name_offset_in_line = line.len() - rest_trim.len();
                    let ss = ns + rel_off + name_offset_in_line;
                    let se = ss + name_len;
                    out.push(IdeSymbol {
                        name: name.to_owned(),
                        kind: kw.to_owned(),
                        range: IdeRange::from_bytes(src, line_start, ne),
                        selection_range: IdeRange::from_bytes(src, ss, se),
                    });
                }
                break;
            }
        }
        rel_off += line.len();
    }
}

/// Converts 1-based `(line, col)` to a byte offset in `src` (one-off; open documents use
/// their cached [`LineIndex`]).
#[must_use]
pub fn line_col_to_offset(src: &str, target_line: u32, target_col: u32) -> Option<usize> {
    LineIndex::new(src).offset(src, target_line, target_col)
}

const MAX_CST_CACHE_PER_DOC: usize = 4;
const MAX_CLOSED_CST_CACHE_DOCS: usize = 8;

#[derive(Debug, Clone)]
struct CachedCstParse {
    cst: Arc<GrammarCstResult>,
    tier0_diagnostics: Vec<IdeDiagnostic>,
    cst_symbols: Vec<IdeSymbol>,
    repaired_source: Option<String>,
    repaired_line_index: Option<LineIndex>,
    repaired_map: Option<RepairedOffsetMap>,
    blanked_healthy_source: Option<String>,
    blanked_line_index: Option<LineIndex>,
    healthy_slices: Vec<(usize, usize, String)>,
    has_parse_errors: bool,
}

/// Immutable per-document snapshot inside a [`GenericWorkspaceSnapshot`].
#[derive(Debug, Clone)]
pub struct GenericDocSnapshot {
    /// Deterministic document identifier assigned by [`GenericDslEngine`].
    pub doc_id: u32,
    /// Document URI.
    pub uri: String,
    /// Exact source text.
    pub text: String,
    /// BLAKE3 digest of `text`.
    pub text_hash: [u8; 32],
    /// Precomputed line index for `O(log lines)` byte/scalar/UTF-16 conversions.
    pub line_index: LineIndex,
    /// Cached lossless resilient CST (`None` in grammarless Archetype 3 mode).
    pub cst: Option<Arc<GrammarCstResult>>,
    /// Merged Tier-0 (parse/lint) + Tier-1 (semantic) diagnostics.
    pub diagnostics: Vec<IdeDiagnostic>,
    /// Document outline symbols (semantic symbols when provided, else CST nonterminals).
    pub symbols: Vec<IdeSymbol>,
    /// Directed use-to-definition reference edges attributed to this document.
    pub refs: Vec<IdeRef>,
    /// Declaration interface digests for generic early-cutoff change detection.
    pub interface_digests: BTreeMap<String, String>,
    /// Cached verification code lenses for this document.
    pub code_lenses: Vec<IdeCodeLens>,
    /// Cached verification or inferred-type inlay hints for this document.
    pub inlay_hints: Vec<IdeInlayHint>,
    /// Whether the most recent update of this document hit early cutoff.
    pub early_cutoff_hit: bool,
    repaired_source: Option<String>,
    repaired_line_index: Option<LineIndex>,
    repaired_map: Option<RepairedOffsetMap>,
    blanked_healthy_source: Option<String>,
    blanked_line_index: Option<LineIndex>,
    healthy_slices: Vec<(usize, usize, String)>,
    tier0_diagnostics: Vec<IdeDiagnostic>,
    cst_symbols: Vec<IdeSymbol>,
    has_parse_errors: bool,
}

impl GenericDocSnapshot {
    /// Converts a byte range of this document into an [`IdeRange`] in `O(log lines)`.
    #[must_use]
    pub fn range(&self, start: usize, end: usize) -> IdeRange {
        IdeRange::from_bytes(self, start, end)
    }

    /// Byte offset of the 1-based `(line, col)` position in this document.
    #[must_use]
    pub fn offset(&self, line: u32, col: u32) -> Option<usize> {
        self.line_index.offset(&self.text, line, col)
    }

    fn line_text(&self) -> LineText<'_> {
        LineText::indexed(&self.text, &self.line_index)
    }

    fn semantic_source(&self) -> &str {
        self.repaired_source
            .as_deref()
            .or(self.blanked_healthy_source.as_deref())
            .unwrap_or(self.text.as_str())
    }

    fn map_semantic_range_to_original(&self, range: IdeRange) -> IdeRange {
        if !self.has_parse_errors {
            return range;
        }
        if let (Some(rep_src), Some(rep_idx), Some(map)) = (
            self.repaired_source.as_deref(),
            self.repaired_line_index.as_ref(),
            self.repaired_map.as_ref(),
        ) {
            if map.is_identity() {
                return range;
            }
            let Some(rs) = rep_idx.offset(rep_src, range.start_line, range.start_col) else {
                return range;
            };
            let re = rep_idx
                .offset(rep_src, range.end_line, range.end_col)
                .unwrap_or(rs);
            let (os, oe) = map.map_repaired_range_to_original(rs, re);
            return self.range(os, oe);
        }
        if let (Some(blanked_src), Some(blanked_idx)) = (
            self.blanked_healthy_source.as_deref(),
            self.blanked_line_index.as_ref(),
        ) {
            let Some(bs) = blanked_idx.offset(blanked_src, range.start_line, range.start_col)
            else {
                return range;
            };
            let be = blanked_idx
                .offset(blanked_src, range.end_line, range.end_col)
                .unwrap_or(bs);
            return self.range(bs, be);
        }
        range
    }

    fn map_original_pos_to_semantic(&self, line: u32, col: u32) -> Option<(u32, u32)> {
        let orig_offset = self.line_index.offset(&self.text, line, col)?;
        if self.has_parse_errors {
            if let (Some(rep_src), Some(rep_idx), Some(map)) = (
                self.repaired_source.as_deref(),
                self.repaired_line_index.as_ref(),
                self.repaired_map.as_ref(),
            ) && !map.is_identity()
            {
                let rep_offset = map.map_original_to_repaired(orig_offset);
                return Some(rep_idx.line_col(rep_src, rep_offset));
            }
            if let (Some(blanked_src), Some(blanked_idx)) = (
                self.blanked_healthy_source.as_deref(),
                self.blanked_line_index.as_ref(),
            ) {
                return Some(blanked_idx.line_col(blanked_src, orig_offset));
            }
        }
        Some(self.line_index.line_col(&self.text, orig_offset))
    }
}

impl<'a> From<&'a GenericDocSnapshot> for LineText<'a> {
    fn from(doc: &'a GenericDocSnapshot) -> Self {
        Self::indexed(&doc.text, &doc.line_index)
    }
}

/// Immutable lock-free workspace snapshot published on every [`GenericDslEngine`] revision.
#[derive(Debug, Clone)]
pub struct GenericWorkspaceSnapshot {
    /// Monotonic workspace revision counter.
    pub revision: u64,
    /// Cooperative cancellation token invalidated when a newer snapshot supersedes this one.
    pub cancel: CancelToken,
    /// Declared capabilities for this workspace engine.
    pub capabilities: IdeCapabilities,
    /// Open documents keyed by URI.
    pub docs: BTreeMap<String, GenericDocSnapshot>,
    /// Deterministic URI → document ID table.
    pub uri_to_id: BTreeMap<String, u32>,
    /// Deterministic document ID → URI table.
    pub id_to_uri: BTreeMap<u32, String>,
    /// Merged Tier-0 + Tier-1 diagnostics keyed by URI.
    pub diagnostics: BTreeMap<String, Vec<IdeDiagnostic>>,
    /// Merged document symbols keyed by URI.
    pub symbols: BTreeMap<String, Vec<IdeSymbol>>,
    /// Normalized workspace-wide directed reference edges across all open documents.
    pub refs: Vec<IdeRef>,
    /// Cached declaration interface digests across all open documents.
    pub interface_digests: BTreeMap<String, String>,
}

impl GenericWorkspaceSnapshot {
    /// Returns the deterministic document ID assigned to `uri`, if known.
    #[must_use]
    pub fn doc_id(&self, uri: &str) -> Option<u32> {
        self.uri_to_id.get(uri).copied()
    }

    /// Returns the document URI assigned to `doc_id`, if known.
    #[must_use]
    pub fn uri_for_doc_id(&self, doc_id: u32) -> Option<&str> {
        self.id_to_uri.get(&doc_id).map(String::as_str)
    }

    /// Returns the open source text for `uri`, if open.
    #[must_use]
    pub fn source_text(&self, uri: &str) -> Option<&str> {
        self.docs.get(uri).map(|doc| doc.text.as_str())
    }

    /// Returns merged Tier-0 + Tier-1 diagnostics for `uri`, if open.
    #[must_use]
    pub fn diagnostics(&self, uri: &str) -> &[IdeDiagnostic] {
        self.docs
            .get(uri)
            .map_or(&[], |doc| doc.diagnostics.as_slice())
    }

    /// Returns document outline symbols for `uri`.
    #[must_use]
    pub fn document_symbols(&self, uri: &str) -> Vec<IdeSymbol> {
        self.docs
            .get(uri)
            .map_or_else(Vec::new, |doc| doc.symbols.clone())
    }

    /// Resolves go-to-definition at 1-based `(line, col)` in `uri` from workspace `refs`.
    #[must_use]
    pub fn goto_definition(&self, uri: &str, line: u32, col: u32) -> Option<IdeLocation> {
        let (def_uri, def_range, name, kind) = self.target_def_at(uri, line, col)?;
        Some(IdeLocation {
            uri: def_uri,
            range: def_range,
            name,
            kind,
        })
    }

    /// Resolves all workspace references to the symbol at 1-based `(line, col)` in `uri`.
    #[must_use]
    pub fn references(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        include_declaration: bool,
    ) -> Vec<IdeLocation> {
        let Some((def_uri, def_range, name, kind)) = self.target_def_at(uri, line, col) else {
            return Vec::new();
        };
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        if include_declaration
            && seen.insert((
                def_uri.clone(),
                def_range.start_line,
                def_range.start_col,
                def_range.end_line,
                def_range.end_col,
            ))
        {
            out.push(IdeLocation {
                uri: def_uri.clone(),
                range: def_range,
                name: name.clone(),
                kind: kind.clone(),
            });
        }
        for r in &self.refs {
            if r.def_uri.as_deref() != Some(def_uri.as_str()) || r.def_range != def_range {
                continue;
            }
            let use_uri = r.use_uri.as_deref().unwrap_or(def_uri.as_str());
            if !include_declaration && use_uri == def_uri && r.use_range == def_range {
                continue;
            }
            let key = (
                use_uri.to_owned(),
                r.use_range.start_line,
                r.use_range.start_col,
                r.use_range.end_line,
                r.use_range.end_col,
            );
            if seen.insert(key) {
                out.push(IdeLocation {
                    uri: use_uri.to_owned(),
                    range: r.use_range,
                    name: r.name.clone().unwrap_or_else(|| name.clone()),
                    kind: r.kind.clone().unwrap_or_else(|| kind.clone()),
                });
            }
        }
        out.sort_by(|a, b| {
            (
                a.uri.as_str(),
                a.range.start_line,
                a.range.start_col,
                a.range.end_line,
                a.range.end_col,
            )
                .cmp(&(
                    b.uri.as_str(),
                    b.range.start_line,
                    b.range.start_col,
                    b.range.end_line,
                    b.range.end_col,
                ))
        });
        out
    }

    /// Computes validated, identifier-narrowed workspace-wide rename edits for the symbol at
    /// 1-based `(line, col)` in `uri`.
    ///
    /// # Errors
    /// Returns an error and emits no edits if `new_name` is invalid, no renameable symbol exists
    /// at `(line, col)`, any affected document is unopened or has parse errors / CPCT+ repairs,
    /// any edit span fails to narrow to a unique whole-token match of the target symbol name,
    /// any narrowed ranges overlap, or (when `grammar` is `Some`) any edited document fails to
    /// parse cleanly.
    #[expect(clippy::too_many_lines, reason = "validates generic rename narrowing, overlaps, and grammar re-parse")]
    pub fn try_rename_edits(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        new_name: &str,
        grammar: Option<&CoreGrammar>,
    ) -> Result<BTreeMap<String, Vec<(IdeRange, String)>>, String> {
        if !is_valid_generic_rename_target(new_name) {
            return Err(format!("invalid rename target name `{new_name}`"));
        }
        let Some(origin_doc) = self.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        if origin_doc.has_parse_errors || origin_doc.repaired_map.is_some() {
            return Err(format!(
                "cannot safely rename: document `{uri}` has syntax errors or repairs"
            ));
        }
        let Some(cursor_offset) = origin_doc
            .line_index
            .offset(&origin_doc.text, line, col)
        else {
            return Err("no renameable symbol at position".to_owned());
        };
        let Some((def_uri, def_range, raw_name, _kind)) = self.target_def_at(uri, line, col) else {
            return Err("no renameable symbol at position".to_owned());
        };
        let old_name = if !raw_name.is_empty() {
            raw_name
        } else if let Some(sym_name) = self.docs.get(&def_uri).and_then(|d| {
            d.symbols
                .iter()
                .find(|s| {
                    s.kind != "nonterminal"
                        && !s.name.is_empty()
                        && (s.selection_range == def_range || s.range == def_range)
                })
                .map(|s| s.name.clone())
        }) {
            sym_name
        } else if let Some(tok) =
            extract_generic_token_at(&origin_doc.text, &origin_doc.line_index, line, col)
        {
            tok
        } else {
            return Err("cannot safely rename: unable to determine target symbol name".to_owned());
        };

        let locs = self.references(uri, line, col, true);
        if locs.is_empty() {
            return Err("no renameable symbol locations found".to_owned());
        }

        let mut raw_edits: BTreeMap<String, BTreeSet<(usize, usize)>> = BTreeMap::new();
        for loc in locs {
            let Some(target_doc) = self.docs.get(&loc.uri) else {
                return Err(format!(
                    "cannot safely rename `{old_name}`: referenced document `{}` is not open",
                    loc.uri
                ));
            };
            if target_doc.has_parse_errors || target_doc.repaired_map.is_some() {
                return Err(format!(
                    "cannot safely rename `{old_name}`: document `{}` has syntax errors or repairs",
                    loc.uri
                ));
            }
            let Some(rs) = target_doc
                .line_index
                .offset(&target_doc.text, loc.range.start_line, loc.range.start_col)
            else {
                return Err(format!(
                    "cannot safely rename `{old_name}`: invalid range start in `{}`",
                    loc.uri
                ));
            };
            let Some(re) = target_doc
                .line_index
                .offset(&target_doc.text, loc.range.end_line, loc.range.end_col)
            else {
                return Err(format!(
                    "cannot safely rename `{old_name}`: invalid range end in `{}`",
                    loc.uri
                ));
            };
            let (ns, ne) = find_unique_generic_token(&target_doc.text, rs, re, &old_name)
                .map_err(|reason| {
                    format!(
                        "cannot safely rename `{old_name}` in `{}`: {reason}",
                        loc.uri
                    )
                })?;
            raw_edits.entry(loc.uri).or_default().insert((ns, ne));
        }

        let cursor_in_origin_edit = raw_edits.get(uri).is_some_and(|spans| {
            spans
                .iter()
                .any(|&(s, e)| s <= cursor_offset && cursor_offset <= e)
        });
        if !cursor_in_origin_edit {
            return Err("no renameable symbol at position".to_owned());
        }

        let mut edits_by_uri: BTreeMap<String, Vec<(IdeRange, String)>> = BTreeMap::new();
        for (edit_uri, spans) in raw_edits {
            let mut prev_end: Option<usize> = None;
            for &(s, e) in &spans {
                if let Some(pe) = prev_end
                    && s < pe
                {
                    return Err(format!(
                        "cannot safely rename `{old_name}`: overlapping edit spans in `{edit_uri}`"
                    ));
                }
                prev_end = Some(e);
            }
            let target_doc = self
                .docs
                .get(&edit_uri)
                .ok_or_else(|| format!("document not open: {edit_uri}"))?;
            if let Some(g) = grammar {
                let mut candidate = target_doc.text.clone();
                for &(s, e) in spans.iter().rev() {
                    candidate.replace_range(s..e, new_name);
                }
                if !parse_grammar_cst_with_options(g, &candidate, false).is_ok() {
                    return Err(format!(
                        "cannot safely rename `{old_name}` to `{new_name}`: edited `{edit_uri}` fails grammar parse"
                    ));
                }
            }
            let list = spans
                .into_iter()
                .map(|(s, e)| (target_doc.range(s, e), new_name.to_owned()))
                .collect();
            edits_by_uri.insert(edit_uri, list);
        }
        Ok(edits_by_uri)
    }

    /// Computes workspace-wide rename edits for the symbol at 1-based `(line, col)` in `uri`,
    /// delegating to [`Self::try_rename_edits`] and returning an empty map on any refusal so no
    /// caller can ever corrupt code.
    #[must_use]
    pub fn rename_edits(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        new_name: &str,
    ) -> BTreeMap<String, Vec<(IdeRange, String)>> {
        self.try_rename_edits(uri, line, col, new_name, None)
            .unwrap_or_default()
    }

    /// Returns cached verification code lenses for `uri` (empty if cancelled or closed).
    #[must_use]
    pub fn code_lenses(&self, uri: &str) -> Vec<IdeCodeLens> {
        if self.cancel.is_cancelled() {
            return Vec::new();
        }
        self.docs
            .get(uri)
            .map_or_else(Vec::new, |doc| doc.code_lenses.clone())
    }

    /// Returns cached verification or type inlay hints for `uri` (empty if cancelled or closed).
    #[must_use]
    pub fn inlay_hints(&self, uri: &str) -> Vec<IdeInlayHint> {
        if self.cancel.is_cancelled() {
            return Vec::new();
        }
        self.docs
            .get(uri)
            .map_or_else(Vec::new, |doc| doc.inlay_hints.clone())
    }

    fn target_def_at(&self, uri: &str, line: u32, col: u32) -> Option<(String, IdeRange, String, String)> {
        type TargetRank = (bool, u8, (bool, u32, u32), u8);
        type TargetHit = (String, IdeRange, String, String);

        let doc = self.docs.get(uri)?;
        let cursor_tok = extract_generic_token_at(&doc.text, &doc.line_index, line, col);
        let mut best: Option<(TargetRank, TargetHit)> = None;
        let mut consider = |tier: u8,
                            range: IdeRange,
                            def_uri: String,
                            def_range: IdeRange,
                            name: String,
                            kind: String| {
            let name_mismatch = !cursor_tok
                .as_deref()
                .is_some_and(|tok| !name.is_empty() && name == tok);
            let rank = range_rank(range, line, col);
            let key = if name_mismatch {
                (true, tier, rank, 0)
            } else {
                (false, 0, rank, tier)
            };
            if best.as_ref().is_none_or(|(best_key, _)| key < *best_key) {
                best = Some((key, (def_uri, def_range, name, kind)));
            }
        };
        for r in &self.refs {
            if r.use_uri.as_deref() == Some(uri) && r.use_range.contains(line, col) {
                consider(
                    0,
                    r.use_range,
                    r.def_uri.clone().unwrap_or_else(|| uri.to_owned()),
                    r.def_range,
                    r.name.clone().unwrap_or_default(),
                    r.kind.clone().unwrap_or_else(|| "symbol".to_owned()),
                );
            }
            if r.def_uri.as_deref() == Some(uri) && r.def_range.contains(line, col) {
                consider(
                    1,
                    r.def_range,
                    r.def_uri.clone().unwrap_or_else(|| uri.to_owned()),
                    r.def_range,
                    r.name.clone().unwrap_or_default(),
                    r.kind.clone().unwrap_or_else(|| "symbol".to_owned()),
                );
            }
        }
        for sym in &doc.symbols {
            if sym.kind != "nonterminal" && sym.selection_range.contains(line, col) {
                consider(
                    2,
                    sym.selection_range,
                    uri.to_owned(),
                    sym.selection_range,
                    sym.name.clone(),
                    sym.kind.clone(),
                );
            }
        }
        best.map(|(_, hit)| hit)
    }
}

const fn is_generic_sigil_char(c: char) -> bool {
    matches!(c, '%' | '$' | '@' | '#')
}

const fn is_generic_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn is_valid_generic_rename_target(new_name: &str) -> bool {
    if new_name.is_empty()
        || new_name
            .chars()
            .any(|c| c.is_whitespace() || c.is_control())
    {
        return false;
    }
    let mut chars = new_name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if first.is_ascii_alphabetic() || first == '_' {
        chars.all(is_generic_ident_char)
    } else if is_generic_sigil_char(first) {
        let rest: &str = chars.as_str();
        !rest.is_empty() && rest.chars().all(is_generic_ident_char)
    } else {
        new_name.chars().all(|c| c.is_alphanumeric() || c == '_')
    }
}

fn extract_generic_token_at(text: &str, index: &LineIndex, line: u32, col: u32) -> Option<String> {
    let offset = index.offset(text, line, col)?;
    let bytes = text.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut pos = offset.min(bytes.len());
    if pos == bytes.len() || !(is_ident_byte(bytes[pos]) || is_generic_sigil_char(bytes[pos] as char))
    {
        if pos == 0 {
            return None;
        }
        pos -= 1;
    }
    if !(is_ident_byte(bytes[pos]) || is_generic_sigil_char(bytes[pos] as char)) {
        return None;
    }
    let mut start = pos;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    if start > 0 && is_generic_sigil_char(bytes[start - 1] as char) {
        start -= 1;
    }
    let mut end = pos + 1;
    while end < bytes.len() && is_ident_byte(bytes[end]) {
        end += 1;
    }
    let tok = text.get(start..end)?;
    (!tok.is_empty()).then(|| tok.to_owned())
}

fn find_unique_generic_token(
    text: &str,
    range_start: usize,
    range_end: usize,
    old_name: &str,
) -> Result<(usize, usize), String> {
    if old_name.is_empty() {
        return Err("empty target symbol name".to_owned());
    }
    if range_start >= range_end
        || range_end > text.len()
        || !text.is_char_boundary(range_start)
        || !text.is_char_boundary(range_end)
    {
        return Err("invalid byte range".to_owned());
    }
    let slice = &text[range_start..range_end];
    let starts_ident_or_sigil = old_name
        .chars()
        .next()
        .is_some_and(|c| is_generic_ident_char(c) || is_generic_sigil_char(c));
    let ends_ident = old_name.chars().next_back().is_some_and(is_generic_ident_char);

    let mut matched: Option<(usize, usize)> = None;
    let mut count = 0usize;
    for (rel_start, _) in slice.match_indices(old_name) {
        let abs_start = range_start + rel_start;
        let abs_end = abs_start + old_name.len();
        let left_ok = if starts_ident_or_sigil {
            text[..abs_start]
                .chars()
                .next_back()
                .is_none_or(|c| !(is_generic_ident_char(c) || is_generic_sigil_char(c)))
        } else {
            true
        };
        let right_ok = if ends_ident {
            text[abs_end..]
                .chars()
                .next()
                .is_none_or(|c| !is_generic_ident_char(c))
        } else {
            true
        };
        if left_ok && right_ok {
            count += 1;
            if count == 1 {
                matched = Some((abs_start, abs_end));
            }
        }
    }
    match count {
        1 => Ok(matched.expect("count == 1")),
        0 => Err(format!("no whole-token occurrence of `{old_name}` inside range")),
        n => Err(format!(
            "ambiguous range contains {n} whole-token occurrences of `{old_name}`"
        )),
    }
}

fn range_rank(range: IdeRange, line: u32, col: u32) -> (bool, u32, u32) {
    let at_end = (range.start_line, range.start_col) < (line, col)
        && (line, col) == (range.end_line, range.end_col);
    let line_span = range.end_line.saturating_sub(range.start_line);
    let col_span = if line_span == 0 {
        range.end_col.saturating_sub(range.start_col)
    } else {
        u32::MAX
    };
    (at_end, line_span, col_span)
}

fn rebase_range(range: IdeRange, base_line: u32, base_col: u32) -> IdeRange {
    let start_line = base_line.saturating_add(range.start_line.saturating_sub(1));
    let start_col = if range.start_line == 1 {
        base_col.saturating_add(range.start_col.saturating_sub(1))
    } else {
        range.start_col
    };
    let end_line = base_line.saturating_add(range.end_line.saturating_sub(1));
    let end_col = if range.end_line == 1 {
        base_col.saturating_add(range.end_col.saturating_sub(1))
    } else {
        range.end_col
    };
    IdeRange {
        start_line,
        start_col,
        end_line,
        end_col,
    }
}

fn rebase_semantic_output(
    mut output: IdeSemanticOutput,
    uri: &str,
    base_line: u32,
    base_col: u32,
) -> IdeSemanticOutput {
    for diag in &mut output.diagnostics {
        diag.range = rebase_range(diag.range, base_line, base_col);
        for rel in &mut diag.related {
            if rel.uri.is_none() || rel.uri.as_deref() == Some(uri) {
                rel.range = rebase_range(rel.range, base_line, base_col);
            }
        }
    }
    for sym in &mut output.symbols {
        sym.range = rebase_range(sym.range, base_line, base_col);
        sym.selection_range = rebase_range(sym.selection_range, base_line, base_col);
    }
    for r in &mut output.refs {
        if r.use_uri.is_none() || r.use_uri.as_deref() == Some(uri) {
            r.use_range = rebase_range(r.use_range, base_line, base_col);
        }
        if r.def_uri.is_none() || r.def_uri.as_deref() == Some(uri) {
            r.def_range = rebase_range(r.def_range, base_line, base_col);
        }
    }
    output
}

fn resolve_capabilities(
    grammar: Option<&CoreGrammar>,
    semantic: Option<&Arc<dyn IdeSemanticProvider>>,
) -> IdeCapabilities {
    if let Some(provider) = semantic {
        let mut caps = provider.capabilities();
        if let Some(g) = grammar {
            caps.has_grammar = true;
            if caps.grammar_name.is_none() {
                caps.grammar_name = Some(g.name.clone());
            }
        }
        return caps;
    }
    IdeCapabilities {
        spec_name: grammar.map_or_else(String::new, |g| g.name.clone()),
        world1_digest: String::new(),
        has_grammar: grammar.is_some(),
        grammar_name: grammar.map(|g| g.name.clone()),
        extensions: Vec::new(),
        has_diag: false,
        has_symbols: grammar.is_some(),
        has_refs: false,
        has_hover: false,
        law_count: 0,
        machine_count: 0,
    }
}

fn build_blanked_healthy_source(
    text: &str,
    healthy_slices: &[(usize, usize, String)],
) -> Option<String> {
    if healthy_slices.is_empty() {
        return None;
    }
    let src_bytes = text.as_bytes();
    let mut buf: Vec<u8> = src_bytes
        .iter()
        .map(|&b| if b == b'\n' { b'\n' } else { b' ' })
        .collect();
    for (start, end, _) in healthy_slices {
        let s = (*start).min(src_bytes.len());
        let e = (*end).min(src_bytes.len());
        if s < e && text.is_char_boundary(s) && text.is_char_boundary(e) {
            buf[s..e].copy_from_slice(&src_bytes[s..e]);
        }
    }
    String::from_utf8(buf).ok()
}

fn map_cross_doc_ranges_to_original(
    output: &mut IdeSemanticOutput,
    focused_uri: &str,
    all_docs: &BTreeMap<String, GenericDocSnapshot>,
) {
    let map_other = |target_uri: Option<&str>, range: IdeRange| -> IdeRange {
        match target_uri {
            Some(u) if u != focused_uri => all_docs
                .get(u)
                .map_or(range, |d| d.map_semantic_range_to_original(range)),
            _ => range,
        }
    };
    for diag in &mut output.diagnostics {
        for rel in &mut diag.related {
            rel.range = map_other(rel.uri.as_deref(), rel.range);
        }
    }
    for r in &mut output.refs {
        r.use_range = map_other(r.use_uri.as_deref(), r.use_range);
        r.def_range = map_other(r.def_uri.as_deref(), r.def_range);
    }
}

fn map_semantic_output_to_original(
    mut output: IdeSemanticOutput,
    doc: &GenericDocSnapshot,
    all_docs: &BTreeMap<String, GenericDocSnapshot>,
) -> IdeSemanticOutput {
    let map_for = |target_uri: Option<&str>, range: IdeRange| -> IdeRange {
        match target_uri {
            None => doc.map_semantic_range_to_original(range),
            Some(u) if u == doc.uri => doc.map_semantic_range_to_original(range),
            Some(u) => all_docs
                .get(u)
                .map_or(range, |d| d.map_semantic_range_to_original(range)),
        }
    };
    for diag in &mut output.diagnostics {
        diag.range = doc.map_semantic_range_to_original(diag.range);
        for rel in &mut diag.related {
            rel.range = map_for(rel.uri.as_deref(), rel.range);
        }
    }
    for sym in &mut output.symbols {
        sym.range = doc.map_semantic_range_to_original(sym.range);
        sym.selection_range = doc.map_semantic_range_to_original(sym.selection_range);
    }
    for r in &mut output.refs {
        r.use_range = map_for(r.use_uri.as_deref(), r.use_range);
        r.def_range = map_for(r.def_uri.as_deref(), r.def_range);
    }
    output
}

fn parse_tier0(grammar: &CoreGrammar, text: &str, index: &LineIndex) -> CachedCstParse {
    let parsed = parse_grammar_cst_resilient(grammar, text);
    let src = LineText::indexed(text, index);
    let cst_symbols = collect_generic_symbols(src, &parsed);
    if parsed.is_ok() {
        let rt = grammar.runtime_cache.runtime(grammar);
        let policy = kayo_lang_fmt::generic::cached_format_policy_for(grammar);
        let tier0_diagnostics =
            kayo_lang_fmt::generic::lint_arena_smashed_lines(&rt, &parsed, &policy, text)
                .into_iter()
                .map(|lint| IdeDiagnostic {
                    range: IdeRange::from_bytes(src, lint.start, lint.end),
                    severity: IdeSeverity::Warning,
                    code: Some("smashed-line".to_owned()),
                    message: lint.message,
                    hint: Some("Add a newline or trailing separator to expand cleanly".to_owned()),
                    fix: lint.fix,
                    related: Vec::new(),
                })
                .collect();
        return CachedCstParse {
            cst: Arc::new(parsed),
            tier0_diagnostics,
            cst_symbols,
            repaired_source: Some(text.to_owned()),
            repaired_line_index: None,
            repaired_map: None,
            blanked_healthy_source: None,
            blanked_line_index: None,
            healthy_slices: if text.is_empty() {
                Vec::new()
            } else {
                vec![(0, text.len(), text.to_owned())]
            },
            has_parse_errors: false,
        };
    }

    let view = extract_resilient_source_view_from_parsed(grammar, text, &parsed);
    let tier0_diagnostics = view
        .parse_diagnostics
        .iter()
        .map(|d| IdeDiagnostic {
            range: IdeRange::from_bytes(src, d.span.start, d.span.end),
            severity: IdeSeverity::Error,
            code: Some("cpct-recovery".to_owned()),
            message: d.message.clone(),
            hint: Some(format!("CPCT+ repair: {}", d.repair)),
            fix: None,
            related: Vec::new(),
        })
        .collect();
    let repaired_line_index = view.repaired_source.as_deref().map(LineIndex::new);
    let blanked_healthy_source = if view.repaired_source.is_none() {
        build_blanked_healthy_source(text, &view.healthy_slices)
            .filter(|blanked| parse_grammar_cst_resilient(grammar, blanked).is_ok())
    } else {
        None
    };
    let blanked_line_index = blanked_healthy_source.as_deref().map(LineIndex::new);
    CachedCstParse {
        cst: Arc::new(parsed),
        tier0_diagnostics,
        cst_symbols,
        repaired_source: view.repaired_source,
        repaired_line_index,
        repaired_map: view.repaired_map,
        blanked_healthy_source,
        blanked_line_index,
        healthy_slices: view.healthy_slices,
        has_parse_errors: true,
    }
}

/// Generic incremental IDE / LSP engine for any Kayo specification (`kayo lsp --spec mylang.kayo`),
/// supporting grammar-backed (Archetypes 1 & 2) and grammarless (Archetype 3) semantic &
/// verification-overlay providers over immutable lock-free [`GenericWorkspaceSnapshot`] revisions.
#[derive(Clone)]
pub struct GenericDslEngine {
    grammar: Option<CoreGrammar>,
    semantic: Option<Arc<dyn IdeSemanticProvider>>,
    verify: Option<Arc<dyn IdeVerifyOverlayProvider>>,
    uri_to_id: BTreeMap<String, u32>,
    id_to_uri: BTreeMap<u32, String>,
    next_doc_id: u32,
    cst_cache: BTreeMap<u32, VecDeque<([u8; 32], CachedCstParse)>>,
    closed_cache_order: VecDeque<u32>,
    cst_parse_count: usize,
    snapshot: Arc<GenericWorkspaceSnapshot>,
}

impl std::fmt::Debug for GenericDslEngine {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let total_cached: usize = self.cst_cache.values().map(VecDeque::len).sum();
        f.debug_struct("GenericDslEngine")
            .field("grammar", &self.grammar.as_ref().map(|g| &g.name))
            .field("has_semantic_provider", &self.semantic.is_some())
            .field("has_verify_provider", &self.verify.is_some())
            .field("open_docs", &self.snapshot.docs.len())
            .field("cst_cache_entries", &total_cached)
            .field("cst_parse_count", &self.cst_parse_count)
            .field("revision", &self.snapshot.revision)
            .finish_non_exhaustive()
    }
}

impl GenericDslEngine {
    /// Creates a new generic DSL engine driven by `grammar` (Tier-0 CST, formatting, and
    /// completion without semantic/verify providers).
    #[must_use]
    pub fn new(grammar: CoreGrammar) -> Self {
        Self::with_providers(Some(grammar), None, None)
    }

    /// Creates a grammarless (Archetype 3) engine with no target grammar or providers.
    #[must_use]
    pub fn new_grammarless() -> Self {
        Self::with_providers(None, None, None)
    }

    /// Creates a generic DSL engine with optional target grammar, semantic provider, and
    /// verification-overlay provider.
    #[must_use]
    pub fn with_providers(
        grammar: Option<CoreGrammar>,
        semantic: Option<Arc<dyn IdeSemanticProvider>>,
        verify: Option<Arc<dyn IdeVerifyOverlayProvider>>,
    ) -> Self {
        let capabilities = resolve_capabilities(grammar.as_ref(), semantic.as_ref());
        let snapshot = Arc::new(GenericWorkspaceSnapshot {
            revision: 0,
            cancel: CancelToken::new(),
            capabilities,
            docs: BTreeMap::new(),
            uri_to_id: BTreeMap::new(),
            id_to_uri: BTreeMap::new(),
            diagnostics: BTreeMap::new(),
            symbols: BTreeMap::new(),
            refs: Vec::new(),
            interface_digests: BTreeMap::new(),
        });
        Self {
            grammar,
            semantic,
            verify,
            uri_to_id: BTreeMap::new(),
            id_to_uri: BTreeMap::new(),
            next_doc_id: 0,
            cst_cache: BTreeMap::new(),
            closed_cache_order: VecDeque::new(),
            cst_parse_count: 0,
            snapshot,
        }
    }

    /// Returns the current immutable lock-free workspace snapshot.
    #[must_use]
    pub fn snapshot(&self) -> Arc<GenericWorkspaceSnapshot> {
        Arc::clone(&self.snapshot)
    }

    /// Returns the advertised IDE capabilities for this engine.
    #[must_use]
    pub fn capabilities(&self) -> IdeCapabilities {
        self.snapshot.capabilities.clone()
    }

    /// Returns the active snapshot's cooperative [`CancelToken`].
    #[must_use]
    pub fn cancel_token(&self) -> CancelToken {
        self.snapshot.cancel.clone()
    }

    /// Returns the deterministic document ID assigned to `uri`, if known.
    #[must_use]
    pub fn doc_id(&self, uri: &str) -> Option<u32> {
        self.uri_to_id.get(uri).copied()
    }

    /// Returns the document URI assigned to `doc_id`, if known.
    #[must_use]
    pub fn uri_for_doc_id(&self, doc_id: u32) -> Option<&str> {
        self.id_to_uri.get(&doc_id).map(String::as_str)
    }

    /// Returns the total number of grammar CST parses performed (excluding cache hits).
    #[must_use]
    pub const fn cst_parse_count(&self) -> usize {
        self.cst_parse_count
    }

    /// Updates a document using resilient CPCT+ parsing (cached by `(doc_id, BLAKE3)`),
    /// host-side resilient feeding into the semantic provider, `interface_digests` early cutoff
    /// for dependent overlays, and publishes a new immutable [`GenericWorkspaceSnapshot`].
    pub fn update_document(&mut self, uri: &str, text: String) -> Vec<IdeDiagnostic> {
        self.update_document_with_cancel(uri, text, CancelToken::new())
    }

    /// Like [`Self::update_document`], binding the published snapshot and provider invocations
    /// to an externally supplied [`CancelToken`].
    #[expect(clippy::too_many_lines, reason = "coordinates bounded CST cache, resilient provider feeding, early cutoff, and cancel-safe snapshot publish")]
    pub fn update_document_with_cancel(
        &mut self,
        uri: &str,
        text: String,
        cancel: CancelToken,
    ) -> Vec<IdeDiagnostic> {
        self.snapshot.cancel.cancel();

        let doc_id = self.intern_doc_id(uri);
        self.closed_cache_order.retain(|&id| id != doc_id);
        let text_hash = *blake3::hash(text.as_bytes()).as_bytes();
        let line_index = LineIndex::new(&text);

        let (
            cst,
            tier0_diagnostics,
            cst_symbols,
            repaired_source,
            repaired_line_index,
            repaired_map,
            blanked_healthy_source,
            blanked_line_index,
            healthy_slices,
            has_parse_errors,
        ) = if let Some(grammar) = &self.grammar {
            let entries = self.cst_cache.entry(doc_id).or_default();
            let cached = if let Some(pos) = entries.iter().position(|(h, _)| *h == text_hash) {
                if let Some((h, hit)) = entries.remove(pos) {
                    let cloned = hit.clone();
                    entries.push_back((h, hit));
                    cloned
                } else {
                    self.cst_parse_count += 1;
                    let parsed = parse_tier0(grammar, &text, &line_index);
                    entries.push_back((text_hash, parsed.clone()));
                    parsed
                }
            } else {
                self.cst_parse_count += 1;
                let parsed = parse_tier0(grammar, &text, &line_index);
                entries.push_back((text_hash, parsed.clone()));
                while entries.len() > MAX_CST_CACHE_PER_DOC {
                    let _ = entries.pop_front();
                }
                parsed
            };
            (
                Some(cached.cst),
                cached.tier0_diagnostics,
                cached.cst_symbols,
                cached.repaired_source,
                cached.repaired_line_index,
                cached.repaired_map,
                cached.blanked_healthy_source,
                cached.blanked_line_index,
                cached.healthy_slices,
                cached.has_parse_errors,
            )
        } else {
            (
                None,
                Vec::new(),
                Vec::new(),
                Some(text.clone()),
                None,
                None,
                None,
                None,
                Vec::new(),
                false,
            )
        };

        let prev_doc = self.snapshot.docs.get(uri).cloned();
        let mut next_docs = self.snapshot.docs.clone();
        let mut draft = GenericDocSnapshot {
            doc_id,
            uri: uri.to_owned(),
            text,
            text_hash,
            line_index,
            cst,
            diagnostics: tier0_diagnostics.clone(),
            symbols: cst_symbols.clone(),
            refs: Vec::new(),
            interface_digests: BTreeMap::new(),
            code_lenses: Vec::new(),
            inlay_hints: Vec::new(),
            early_cutoff_hit: false,
            repaired_source,
            repaired_line_index,
            repaired_map,
            blanked_healthy_source,
            blanked_line_index,
            healthy_slices,
            tier0_diagnostics,
            cst_symbols,
            has_parse_errors,
        };

        let mut docs_for_semantic: BTreeMap<String, String> = next_docs
            .iter()
            .filter(|(u, _)| u.as_str() != uri)
            .map(|(u, d)| (u.clone(), d.semantic_source().to_owned()))
            .collect();
        docs_for_semantic.insert(uri.to_owned(), draft.semantic_source().to_owned());

        let caps = self.snapshot.capabilities.clone();
        self.populate_doc_providers(&mut draft, &next_docs, &docs_for_semantic, &caps, &cancel);

        let same_symbol_positions = |prev: &GenericDocSnapshot, cur: &GenericDocSnapshot| {
            prev.symbols.len() == cur.symbols.len()
                && prev.symbols.iter().zip(&cur.symbols).all(|(a, b)| {
                    a.name == b.name
                        && a.kind == b.kind
                        && a.selection_range == b.selection_range
                })
        };
        let early_cutoff_hit = !cancel.is_cancelled()
            && prev_doc.as_ref().is_some_and(|prev| {
                !prev.interface_digests.is_empty()
                    && prev.interface_digests == draft.interface_digests
                    && same_symbol_positions(prev, &draft)
            });
        draft.early_cutoff_hit = early_cutoff_hit;

        let returned = draft.diagnostics.clone();
        next_docs.insert(uri.to_owned(), draft);

        let mut cancelled_during_refresh = cancel.is_cancelled();
        if !early_cutoff_hit && !cancelled_during_refresh {
            let dependent_uris: Vec<String> = next_docs
                .keys()
                .filter(|u| u.as_str() != uri)
                .cloned()
                .collect();
            let snapshot_for_mapping = next_docs.clone();
            for dep_uri in dependent_uris {
                if cancel.is_cancelled() {
                    cancelled_during_refresh = true;
                    break;
                }
                if let Some(dep_doc) = next_docs.get_mut(&dep_uri) {
                    self.populate_doc_providers(
                        dep_doc,
                        &snapshot_for_mapping,
                        &docs_for_semantic,
                        &caps,
                        &cancel,
                    );
                    dep_doc.early_cutoff_hit = false;
                }
            }
        }
        if cancel.is_cancelled() {
            cancelled_during_refresh = true;
        }

        let published_cancel = if cancelled_during_refresh {
            // Never publish an already-cancelled token, and clear `interface_digests` so the next
            // edit cannot hit early cutoff against a partially-refreshed baseline.
            for doc in next_docs.values_mut() {
                doc.interface_digests.clear();
                doc.early_cutoff_hit = false;
            }
            CancelToken::new()
        } else {
            cancel
        };

        self.publish_snapshot(next_docs, published_cancel);
        returned
    }

    /// Returns merged Tier-0 + Tier-1 diagnostics for `uri`, if open.
    #[must_use]
    pub fn diagnostics(&self, uri: &str) -> &[IdeDiagnostic] {
        self.snapshot.diagnostics(uri)
    }

    /// Returns outline symbols for `uri` (semantic symbols when provided, else CST nonterminals).
    #[must_use]
    pub fn document_symbols(&self, uri: &str) -> Vec<IdeSymbol> {
        self.snapshot.document_symbols(uri)
    }

    /// Removes a closed document, trims its cached CST history, and refreshes remaining open
    /// documents.
    pub fn close_document(&mut self, uri: &str) {
        if !self.snapshot.docs.contains_key(uri) {
            return;
        }
        if let Some(&doc_id) = self.uri_to_id.get(uri) {
            if let Some(entries) = self.cst_cache.get_mut(&doc_id) {
                while entries.len() > 1 {
                    let _ = entries.pop_front();
                }
            }
            self.closed_cache_order.retain(|&id| id != doc_id);
            self.closed_cache_order.push_back(doc_id);
            while self.closed_cache_order.len() > MAX_CLOSED_CST_CACHE_DOCS {
                if let Some(evicted) = self.closed_cache_order.pop_front() {
                    self.cst_cache.remove(&evicted);
                }
            }
        }
        self.snapshot.cancel.cancel();
        let cancel = CancelToken::new();
        let mut next_docs = self.snapshot.docs.clone();
        next_docs.remove(uri);

        let docs_for_semantic: BTreeMap<String, String> = next_docs
            .iter()
            .map(|(u, d)| (u.clone(), d.semantic_source().to_owned()))
            .collect();
        let snapshot_for_mapping = next_docs.clone();
        let caps = self.snapshot.capabilities.clone();
        let remaining_uris: Vec<String> = next_docs.keys().cloned().collect();
        for rem_uri in remaining_uris {
            if cancel.is_cancelled() {
                break;
            }
            if let Some(rem_doc) = next_docs.get_mut(&rem_uri) {
                self.populate_doc_providers(
                    rem_doc,
                    &snapshot_for_mapping,
                    &docs_for_semantic,
                    &caps,
                    &cancel,
                );
                rem_doc.early_cutoff_hit = false;
            }
        }
        self.publish_snapshot(next_docs, cancel);
    }

    /// Returns the open source text for `uri`, if open.
    #[must_use]
    pub fn source_text(&self, uri: &str) -> Option<&str> {
        self.snapshot.source_text(uri)
    }

    /// Converts a 0-based LSP 3.17 `(line, UTF-16 column)` in `uri` into 1-based scalar
    /// `(line, col)` using the document's cached [`LineIndex`].
    #[must_use]
    pub fn utf16_to_line_col(&self, uri: &str, line: u32, utf16_col: u32) -> Option<(u32, u32)> {
        let doc = self.snapshot.docs.get(uri)?;
        doc.line_index.utf16_to_line_col(&doc.text, line, utf16_col)
    }

    /// Resolves hover markdown at 1-based `(line, col)` in `uri`, normalizing coordinates via
    /// [`LineIndex`], mapping across CPCT+ repairs when present, and delegating to the active
    /// [`IdeSemanticProvider`] with a fresh cancellation token.
    #[must_use]
    pub fn hover(&self, uri: &str, line: u32, col: u32) -> Option<IdeHover> {
        self.hover_with_cancel(uri, line, col, &CancelToken::new())
    }

    /// Resolves hover markdown at 1-based `(line, col)` in `uri` using a caller-supplied
    /// [`CancelToken`] for per-request cancellation.
    #[must_use]
    pub fn hover_with_cancel(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        cancel: &CancelToken,
    ) -> Option<IdeHover> {
        if cancel.is_cancelled() || self.snapshot.cancel.is_cancelled() {
            return None;
        }
        let semantic = self.semantic.as_ref()?;
        let doc = self.snapshot.docs.get(uri)?;
        let (sem_line, sem_col) = doc.map_original_pos_to_semantic(line, col)?;
        let docs_map: BTreeMap<String, String> = self
            .snapshot
            .docs
            .iter()
            .map(|(u, d)| (u.clone(), d.semantic_source().to_owned()))
            .collect();
        let mut hov = semantic
            .hover(&docs_map, uri, sem_line, sem_col, cancel)
            .ok()
            .flatten()?;
        hov.range = doc.map_semantic_range_to_original(hov.range);
        Some(hov)
    }

    /// Resolves hover markdown at 0-based LSP 3.17 `(line, UTF-16 column)` in `uri`.
    #[must_use]
    pub fn hover_utf16(&self, uri: &str, line: u32, utf16_col: u32) -> Option<IdeHover> {
        self.hover_utf16_with_cancel(uri, line, utf16_col, &CancelToken::new())
    }

    /// Resolves hover markdown at 0-based LSP 3.17 `(line, UTF-16 column)` in `uri` using a
    /// caller-supplied [`CancelToken`].
    #[must_use]
    pub fn hover_utf16_with_cancel(
        &self,
        uri: &str,
        line: u32,
        utf16_col: u32,
        cancel: &CancelToken,
    ) -> Option<IdeHover> {
        if cancel.is_cancelled() || self.snapshot.cancel.is_cancelled() {
            return None;
        }
        let (line1, col1) = self.utf16_to_line_col(uri, line, utf16_col)?;
        self.hover_with_cancel(uri, line1, col1, cancel)
    }

    /// Resolves go-to-definition at 1-based `(line, col)` in `uri` from the workspace `refs`.
    #[must_use]
    pub fn goto_definition(&self, uri: &str, line: u32, col: u32) -> Option<IdeLocation> {
        self.snapshot.goto_definition(uri, line, col)
    }

    /// Resolves all references to the symbol at 1-based `(line, col)` in `uri` across all open
    /// workspace documents.
    #[must_use]
    pub fn references(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        include_declaration: bool,
    ) -> Vec<IdeLocation> {
        self.snapshot
            .references(uri, line, col, include_declaration)
    }

    /// Computes validated, identifier-narrowed workspace-wide rename edits for the symbol at
    /// 1-based `(line, col)` in `uri`, including in-memory grammar re-parse validation when a
    /// target grammar is configured.
    ///
    /// # Errors
    /// Returns an error and emits no edits if `new_name` is invalid, any affected document is
    /// unopened or has parse errors / repairs, any edit span fails unique whole-token narrowing,
    /// any narrowed ranges overlap, or any edited document fails grammar re-parsing.
    pub fn try_rename_edits(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        new_name: &str,
    ) -> Result<BTreeMap<String, Vec<(IdeRange, String)>>, String> {
        self.snapshot
            .try_rename_edits(uri, line, col, new_name, self.grammar.as_ref())
    }

    /// Computes workspace-wide rename edits for the symbol at 1-based `(line, col)` in `uri`,
    /// delegating to [`Self::try_rename_edits`] and returning an empty map on any refusal so no
    /// caller can ever corrupt code.
    #[must_use]
    pub fn rename_edits(
        &self,
        uri: &str,
        line: u32,
        col: u32,
        new_name: &str,
    ) -> BTreeMap<String, Vec<(IdeRange, String)>> {
        self.try_rename_edits(uri, line, col, new_name)
            .unwrap_or_default()
    }

    /// Computes completion candidates at 1-based `(line, col)` in `uri`, merging LR-state-valid
    /// terminals (when a target grammar is active) with in-scope semantic symbols across open
    /// workspace documents (including grammarless Archetype 3 specs).
    #[must_use]
    pub fn completion(&self, uri: &str, line: u32, col: u32) -> Vec<CompletionCandidate> {
        let Some(doc) = self.snapshot.docs.get(uri) else {
            return Vec::new();
        };
        let Some(byte_offset) = doc.line_index.offset(&doc.text, line, col) else {
            return Vec::new();
        };
        let mut by_label: BTreeMap<String, CompletionCandidate> = BTreeMap::new();
        if let Some(grammar) = &self.grammar {
            for cand in expected_terminals_at(grammar, &doc.text, byte_offset) {
                by_label.insert(cand.label.clone(), cand);
            }
        }
        for syms in self.snapshot.symbols.values() {
            for sym in syms {
                if sym.kind == "nonterminal" || sym.name.is_empty() {
                    continue;
                }
                by_label
                    .entry(sym.name.clone())
                    .or_insert_with(|| CompletionCandidate {
                        label: sym.name.clone(),
                        kind: sym.kind.clone(),
                        insert_text: sym.name.clone(),
                    });
            }
        }
        by_label.into_values().collect()
    }

    /// Returns verification code lenses for `uri` (cached per snapshot with early cutoff).
    #[must_use]
    pub fn code_lenses(&self, uri: &str) -> Vec<IdeCodeLens> {
        self.snapshot.code_lenses(uri)
    }

    /// Returns verification or type inlay hints for `uri` (cached per snapshot with early cutoff).
    #[must_use]
    pub fn inlay_hints(&self, uri: &str) -> Vec<IdeInlayHint> {
        self.snapshot.inlay_hints(uri)
    }

    /// Evaluates a named World-2 query via the configured [`IdeSemanticProvider`].
    ///
    /// # Errors
    /// Returns [`IdeProviderError`] if no semantic provider is attached or evaluation fails.
    pub fn eval_query(
        &self,
        query_name: &str,
        args: &[serde_json::Value],
    ) -> Result<serde_json::Value, IdeProviderError> {
        let Some(semantic) = &self.semantic else {
            return Err(IdeProviderError::Unsupported(
                "no semantic provider configured".to_owned(),
            ));
        };
        semantic.eval_query(query_name, args, &self.snapshot.cancel)
    }

    /// Checks an ad-hoc `law` expression via the configured [`IdeVerifyOverlayProvider`].
    ///
    /// # Errors
    /// Returns [`IdeProviderError`] if no verification overlay provider is attached or checking fails.
    pub fn try_law(&self, request: &TryLawRequest) -> Result<TryLawVerdict, IdeProviderError> {
        let Some(verify) = &self.verify else {
            return Err(IdeProviderError::Unsupported(
                "no verification overlay provider configured".to_owned(),
            ));
        };
        verify.try_law(request, &self.snapshot.cancel)
    }

    /// Resiliently formats `uri` reusing the cached [`GrammarCstResult`] (zero re-parse on open
    /// documents, preserves CPCT+ error subtrees verbatim — `FMT-28b`).
    ///
    /// # Errors
    /// Returns an error description if `uri` is not open or no target grammar is active.
    pub fn format_document(&self, uri: &str) -> Result<String, String> {
        let Some(grammar) = &self.grammar else {
            return Err("document formatting requires a target grammar".to_owned());
        };
        let Some(doc) = self.snapshot.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        let Some(cst) = &doc.cst else {
            return Err("document formatting requires a parsed CST".to_owned());
        };
        let rt = grammar.runtime_cache.runtime(grammar);
        let policy = kayo_lang_fmt::generic::cached_format_policy_for(grammar);
        Ok(
            kayo_lang_fmt::generic::format_resilient_from_parsed(&rt, &policy, &doc.text, cst)
                .formatted,
        )
    }

    /// Range-formats `uri` reusing the cached [`GrammarCstResult`] (`FMT-28b`).
    ///
    /// # Errors
    /// Returns an error description if `uri` is not open or no target grammar is active.
    pub fn format_range(
        &self,
        uri: &str,
        start_line: u32,
        start_col: u32,
        end_line: u32,
        end_col: u32,
    ) -> Result<Option<(IdeRange, String)>, String> {
        let Some(grammar) = &self.grammar else {
            return Err("range formatting requires a target grammar".to_owned());
        };
        let Some(doc) = self.snapshot.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        let Some(cst) = &doc.cst else {
            return Err("range formatting requires a parsed CST".to_owned());
        };
        let start_byte = doc
            .line_index
            .offset(&doc.text, start_line, start_col)
            .unwrap_or(0);
        let end_byte = doc
            .line_index
            .offset(&doc.text, end_line, end_col)
            .unwrap_or(doc.text.len());
        let rt = grammar.runtime_cache.runtime(grammar);
        let policy = kayo_lang_fmt::generic::cached_format_policy_for(grammar);
        let Some((es, ee, new_text)) = kayo_lang_fmt::generic::format_range_from_parsed(
            &rt, &policy, &doc.text, cst, start_byte, end_byte,
        ) else {
            return Ok(None);
        };
        Ok(Some((IdeRange::from_bytes(doc.line_text(), es, ee), new_text)))
    }

    fn intern_doc_id(&mut self, uri: &str) -> u32 {
        if let Some(&id) = self.uri_to_id.get(uri) {
            return id;
        }
        let id = self.next_doc_id;
        self.next_doc_id = self.next_doc_id.saturating_add(1);
        self.uri_to_id.insert(uri.to_owned(), id);
        self.id_to_uri.insert(id, uri.to_owned());
        id
    }

    fn populate_doc_providers(
        &self,
        doc: &mut GenericDocSnapshot,
        all_docs: &BTreeMap<String, GenericDocSnapshot>,
        docs_for_semantic: &BTreeMap<String, String>,
        caps: &IdeCapabilities,
        cancel: &CancelToken,
    ) {
        let mut merged_diags = doc.tier0_diagnostics.clone();
        let mut symbols = doc.cst_symbols.clone();
        let mut refs = Vec::new();
        let mut interface_digests = BTreeMap::new();

        if let Some(semantic) = &self.semantic
            && !cancel.is_cancelled()
        {
            let sem_result = self.run_semantic_for_doc(
                semantic.as_ref(),
                doc,
                all_docs,
                docs_for_semantic,
                cancel,
            );
            let provider_error = |code: &str, message| IdeDiagnostic {
                range: IdeRange {
                    start_line: 1,
                    start_col: 1,
                    end_line: 1,
                    end_col: 1,
                },
                severity: IdeSeverity::Error,
                code: Some(code.to_owned()),
                message,
                hint: None,
                fix: None,
                related: Vec::new(),
            };
            match sem_result {
                Ok(output) => {
                    merged_diags.extend(output.diagnostics);
                    if !output.symbols.is_empty()
                        || (caps.has_symbols && !doc.has_parse_errors && self.grammar.is_none())
                        || (caps.has_symbols && !doc.has_parse_errors && doc.cst_symbols.is_empty())
                    {
                        symbols = output.symbols;
                    }
                    refs = output.refs;
                    interface_digests = output.interface_digests;
                }
                Err(IdeProviderError::Cancelled) => {}
                Err(IdeProviderError::BudgetExceeded(msg)) => {
                    merged_diags.push(IdeDiagnostic {
                        range: IdeRange {
                            start_line: 1,
                            start_col: 1,
                            end_line: 1,
                            end_col: 1,
                        },
                        severity: IdeSeverity::Warning,
                        code: Some("ide-budget-exceeded".to_owned()),
                        message: msg,
                        hint: None,
                        fix: None,
                        related: Vec::new(),
                    });
                }
                Err(IdeProviderError::SpecError(msg) | IdeProviderError::Unsupported(msg)) => {
                    merged_diags.push(provider_error("ide-spec-error", msg));
                }
                Err(IdeProviderError::SoundnessFault(msg)) => {
                    merged_diags.push(provider_error("ide-soundness-fault", msg));
                }
            }
        }

        let (code_lenses, inlay_hints) = if let Some(verify) = &self.verify
            && !cancel.is_cancelled()
        {
            let lenses = verify
                .code_lenses(&doc.uri, &doc.text, cancel)
                .unwrap_or_default();
            let hints = if cancel.is_cancelled() {
                Vec::new()
            } else {
                verify
                    .inlay_hints(&doc.uri, &doc.text, cancel)
                    .unwrap_or_default()
            };
            (lenses, hints)
        } else {
            (Vec::new(), Vec::new())
        };

        doc.diagnostics = merged_diags;
        doc.symbols = symbols;
        doc.refs = refs;
        doc.interface_digests = interface_digests;
        doc.code_lenses = code_lenses;
        doc.inlay_hints = inlay_hints;
    }

    fn run_semantic_for_doc(
        &self,
        semantic: &dyn IdeSemanticProvider,
        doc: &GenericDocSnapshot,
        all_docs: &BTreeMap<String, GenericDocSnapshot>,
        docs_for_semantic: &BTreeMap<String, String>,
        cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError> {
        if !doc.has_parse_errors
            || doc.repaired_source.is_some()
            || doc.blanked_healthy_source.is_some()
            || self.grammar.is_none()
        {
            let out = semantic.analyze(docs_for_semantic, Some(&doc.uri), cancel)?;
            return Ok(map_semantic_output_to_original(out, doc, all_docs));
        }
        if doc.healthy_slices.is_empty() {
            return Ok(IdeSemanticOutput::default());
        }
        let mut combined = IdeSemanticOutput::default();
        for (start_byte, _end_byte, slice_text) in &doc.healthy_slices {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            let mut slice_docs = docs_for_semantic.clone();
            slice_docs.insert(doc.uri.clone(), slice_text.clone());
            match semantic.analyze(&slice_docs, Some(&doc.uri), cancel) {
                Ok(out) => {
                    let (base_line, base_col) = doc.line_index.line_col(&doc.text, *start_byte);
                    let mut rebased = rebase_semantic_output(out, &doc.uri, base_line, base_col);
                    map_cross_doc_ranges_to_original(&mut rebased, &doc.uri, all_docs);
                    // Suppress invented undefined-name errors emitted solely because an isolated
                    // healthy slice cannot see declarations from sibling slices.
                    rebased
                        .diagnostics
                        .retain(|d| d.severity != IdeSeverity::Error);
                    combined.diagnostics.extend(rebased.diagnostics);
                    combined.symbols.extend(rebased.symbols);
                    combined.refs.extend(rebased.refs);
                    combined.interface_digests.extend(rebased.interface_digests);
                }
                Err(IdeProviderError::Cancelled) => return Err(IdeProviderError::Cancelled),
                Err(IdeProviderError::Unsupported(msg)) => {
                    return Err(IdeProviderError::Unsupported(msg));
                }
                Err(_) => {}
            }
        }
        Ok(combined)
    }

    fn publish_snapshot(
        &mut self,
        mut docs: BTreeMap<String, GenericDocSnapshot>,
        cancel: CancelToken,
    ) {
        let cancel = if cancel.is_cancelled() {
            for doc in docs.values_mut() {
                doc.interface_digests.clear();
                doc.early_cutoff_hit = false;
            }
            CancelToken::new()
        } else {
            cancel
        };
        let mut diagnostics = BTreeMap::new();
        let mut symbols = BTreeMap::new();
        let mut refs = Vec::new();
        let mut seen_refs = BTreeSet::new();
        let mut interface_digests = BTreeMap::new();

        for (uri, doc) in &docs {
            diagnostics.insert(uri.clone(), doc.diagnostics.clone());
            symbols.insert(uri.clone(), doc.symbols.clone());
            for (decl, digest) in &doc.interface_digests {
                interface_digests.insert(decl.clone(), digest.clone());
            }
            for r in &doc.refs {
                let use_uri = r.use_uri.clone().unwrap_or_else(|| uri.clone());
                let def_uri = r.def_uri.clone().unwrap_or_else(|| uri.clone());
                let key = (
                    use_uri.clone(),
                    r.use_range.start_line,
                    r.use_range.start_col,
                    r.use_range.end_line,
                    r.use_range.end_col,
                    def_uri.clone(),
                    r.def_range.start_line,
                    r.def_range.start_col,
                    r.def_range.end_line,
                    r.def_range.end_col,
                );
                if seen_refs.insert(key) {
                    refs.push(IdeRef {
                        use_uri: Some(use_uri),
                        use_range: r.use_range,
                        def_uri: Some(def_uri),
                        def_range: r.def_range,
                        name: r.name.clone(),
                        kind: r.kind.clone(),
                    });
                }
            }
        }

        let next_revision = self.snapshot.revision.saturating_add(1);
        let capabilities = self.snapshot.capabilities.clone();
        let (final_cancel, final_digests) = if cancel.is_cancelled() {
            for doc in docs.values_mut() {
                doc.interface_digests.clear();
                doc.early_cutoff_hit = false;
            }
            (CancelToken::new(), BTreeMap::new())
        } else {
            (cancel, interface_digests)
        };
        self.snapshot = Arc::new(GenericWorkspaceSnapshot {
            revision: next_revision,
            cancel: final_cancel,
            capabilities,
            docs,
            uri_to_id: self.uri_to_id.clone(),
            id_to_uri: self.id_to_uri.clone(),
            diagnostics,
            symbols,
            refs,
            interface_digests: final_digests,
        });
    }
}

/// Pre-order outline of every user nonterminal node, walked with an explicit stack so deeply
/// nested (e.g. long right-recursive) trees cannot overflow the call stack.
fn collect_generic_symbols(src: LineText<'_>, res: &GrammarCstResult) -> Vec<IdeSymbol> {
    let mut out = Vec::new();
    let mut stack = vec![res.arena.root];
    while let Some(node) = stack.pop() {
        let k = res.arena.node(node).kind;
        if k != GRAMMAR_ROOT_KIND && k != GRAMMAR_ERROR_KIND && k.0 >= GRAMMAR_NT_BASE {
            let name = res.kind_name(k);
            if !name.starts_with("__") {
                let (s, e) = res.arena.node_trimmed_range(node);
                let range = IdeRange::from_bytes(src, s, e);
                out.push(IdeSymbol {
                    name,
                    kind: "nonterminal".to_owned(),
                    range,
                    selection_range: range,
                });
            }
        }
        stack.extend(
            res.arena
                .node_children(node)
                .iter()
                .rev()
                .filter_map(|ch| ch.as_node()),
        );
    }
    out
}

/// Decodes a `file:` URI (RFC 8089 / RFC 3986 percent-encoding) into a local path.
///
/// Accepts `file:///abs`, `file://localhost/abs`, and `file:/abs`; a non-`localhost`
/// authority is read as the leading segment of a relative path (what `kayo inspect` emits for
/// relative CLI paths). Query and fragment are dropped. Returns `None` for other schemes,
/// malformed `%` escapes, embedded NUL bytes, and (off Unix) non-UTF-8 paths.
#[must_use]
pub fn uri_to_local_path(uri: &str) -> Option<PathBuf> {
    if !uri.get(..5)?.eq_ignore_ascii_case("file:") {
        return None;
    }
    let rest = uri.get(5..)?;
    let rest = rest.split(['?', '#']).next().unwrap_or_default();
    let path_part = match rest.strip_prefix("//") {
        None => rest,
        Some(after) => match after.find('/') {
            Some(i) if after.get(..i).is_some_and(|a| a.eq_ignore_ascii_case("localhost")) => {
                &after[i..]
            }
            _ => after,
        },
    };
    if path_part.is_empty() {
        return None;
    }
    let bytes = percent_decode(path_part)?;
    if bytes.contains(&0) {
        return None;
    }
    path_from_bytes(bytes)
}

fn percent_decode(s: &str) -> Option<Vec<u8>> {
    let hex = |b: u8| char::from(b).to_digit(16).and_then(|d| u8::try_from(d).ok());
    let mut out = Vec::with_capacity(s.len());
    let mut bytes = s.bytes();
    while let Some(b) = bytes.next() {
        if b == b'%' {
            let hi = hex(bytes.next()?)?;
            let lo = hex(bytes.next()?)?;
            out.push((hi << 4) | lo);
        } else {
            out.push(b);
        }
    }
    Some(out)
}

#[cfg(unix)]
#[expect(
    clippy::unnecessary_wraps,
    reason = "matches the non-unix signature, which returns None on invalid UTF-8"
)]
fn path_from_bytes(bytes: Vec<u8>) -> Option<PathBuf> {
    use std::os::unix::ffi::OsStringExt as _;
    Some(PathBuf::from(std::ffi::OsString::from_vec(bytes)))
}

#[cfg(not(unix))]
fn path_from_bytes(bytes: Vec<u8>) -> Option<PathBuf> {
    let s = String::from_utf8(bytes).ok()?;
    let drive = s.as_bytes().get(..3).is_some_and(|p| {
        p[0] == b'/' && p[1].is_ascii_alphabetic() && p[2] == b':'
    });
    Some(PathBuf::from(if drive { &s[1..] } else { s.as_str() }))
}

/// Encodes a local path as a `file://` URI, percent-encoding every byte outside the RFC 3986
/// unreserved set plus `/` and `:` (inverse of [`uri_to_local_path`]).
#[must_use]
pub fn file_uri_from_path(path: &Path) -> String {
    #[cfg(unix)]
    let raw: Vec<u8> = {
        use std::os::unix::ffi::OsStrExt as _;
        path.as_os_str().as_bytes().to_vec()
    };
    #[cfg(not(unix))]
    let raw: Vec<u8> = path.to_string_lossy().replace('\\', "/").into_bytes();
    let mut out = String::from("file://");
    if !raw.starts_with(b"/") {
        out.push('/');
    }
    for b in raw {
        if b.is_ascii_alphanumeric() || b"-._~/:".contains(&b) {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workspace_engine_recovers_symbols_diagnostics_hover_and_early_cutoff() {
        let mut engine = WorkspaceEngine::new();
        let uri = "file:///demo.kayo";
        let v1 = "pub fn helper(x: Int) -> Int {\n    x + 1\n}\n\npub fn caller(y: Int) -> Int {\n    helper(y)\n}\n";
        let snap1 = engine.update_document(uri, v1.to_owned());
        assert!(snap1.diagnostics.is_empty(), "{:?}", snap1.diagnostics);
        assert_eq!(snap1.symbols.len(), 2);

        // Hover over `helper` on line 6 col 6 -> shows signature + DefDigest.
        let hov = engine.hover(uri, 6, 6, false, None).expect("hover helper");
        assert!(hov.markdown.contains("fn helper"), "{}", hov.markdown);
        assert!(hov.markdown.contains("DefDigest"), "{}", hov.markdown);

        // Go-to-definition from call site `helper(y)` jumps to line 1!
        let def = engine.goto_definition(uri, 6, 6).expect("goto def");
        assert_eq!(def.name, "helper");
        assert_eq!(def.range.start_line, 1);

        // Blast radius of `helper` includes `caller` in reverse_cone!
        let br = engine.blast_radius_of(uri, "helper").expect("blast radius");
        assert!(br.reverse_cone.iter().any(|d| d.ends_with("::caller")), "{:?}", br.reverse_cone);

        // Body-only edit to `helper` triggers early cutoff (`interface_changed` is empty!).
        let v2 = "pub fn helper(x: Int) -> Int {\n    x + 2\n}\n\npub fn caller(y: Int) -> Int {\n    helper(y)\n}\n";
        let snap2 = engine.update_document(uri, v2.to_owned());
        assert!(snap2.cutoff.early_cutoff_hit, "body edit must hit early cutoff: {:?}", snap2.cutoff);
        assert!(snap2.cutoff.semantic_changed.iter().any(|d| d.ends_with("::helper")));
    }

    #[test]
    fn outline_labels_interface_and_refinement_items() {
        let src = "pub abi Bus { fn step(x: Int) -> Int; }\n\
                   refinement Ref: Impl => Spec { observes = { cycle }; }\n\
                   law_group ring @ \"1.0.0\" { law add: forall x: Int. x == x; }\n\
                   #[proof_only] relation near(a: Int, b: Int);\n\
                   premise assumed: forall x: Int. x == x;\n\
                   law plain: forall x: Int. x == x;\n\
                   pub transparent fn id(x: Int) -> Int { x }\n";
        let expected = [
            ("Bus", "abi"),
            ("Ref", "refinement"),
            ("ring", "law_group"),
            ("near", "relation"),
            ("assumed", "premise"),
            ("plain", "law"),
            ("id", "fn"),
        ];
        for text in [src.to_owned(), format!("{src}fn broken( {{\n")] {
            let mut engine = WorkspaceEngine::new();
            let snapshot = engine.update_document("file:///v2.kayo", text);
            let got: Vec<_> = snapshot
                .symbols
                .iter()
                .map(|s| (s.name.as_str(), s.kind.as_str()))
                .collect();
            for item in expected {
                assert!(got.contains(&item), "{item:?} missing in {got:?}");
            }
        }
    }

    #[test]
    fn workspace_engine_resolves_locals_synthesized_grammars_and_mappings() {
        let mut engine = WorkspaceEngine::new();
        let uri = "file:///scoped.kayo";
        let src = "\
enum Atom { Num(Int) }
grammar Mini : Str <-> Atom {
    token NUM: Int = \"[0-9]+\";
    NUM(n) <-> Atom::Num(n);
}
mapping code : U8 <-> Atom {
    bits![1:2, v:6] <-> Atom::Num(v),
}
fn demo(x: Int) -> Int {
    let y = x + 1;
    let z = Mini_parse_str(\"1\");
    let _ = code_decode(64);
    let _ = z;
    y + x
}
";
        engine.update_document(uri, src.to_owned());
        // Line 14: `y + x` -> `y` resolves to local `let y` on line 10, `x` to param `x` on line 9.
        let def_y = engine.goto_definition(uri, 14, 5).expect("local y def");
        assert_eq!(def_y.kind, "local");
        assert_eq!(def_y.name, "y");
        assert_eq!(def_y.range.start_line, 10);

        let def_x = engine.goto_definition(uri, 14, 9).expect("param x def");
        assert_eq!(def_x.kind, "local");
        assert_eq!(def_x.name, "x");
        assert_eq!(def_x.range.start_line, 9);

        // References to `x` at line 14 col 9 find both uses (line 10 and line 14).
        let refs_x = engine.references(uri, 14, 9);
        assert_eq!(refs_x.len(), 2, "expected 2 references to x: {refs_x:?}");

        // Synthesized `Mini_parse_str` on line 11 resolves directly to `grammar Mini` on line 2.
        let def_g = engine.goto_definition(uri, 11, 14).expect("grammar def");
        assert_eq!(def_g.name, "Mini");
        assert_eq!(def_g.kind, "grammar");
        assert_eq!(def_g.range.start_line, 2);

        // Synthesized `code_decode` on line 12 resolves directly to `mapping code` on line 6.
        let def_m = engine.goto_definition(uri, 12, 14).expect("mapping def");
        assert_eq!(def_m.name, "code");
        assert_eq!(def_m.kind, "mapping");
        assert_eq!(def_m.range.start_line, 6);
    }

    #[test]
    fn workspace_engine_keeps_outline_and_diagnostics_alive_on_half_typed_file() {
        let mut engine = WorkspaceEngine::new();
        let uri = "file:///broken.kayo";
        let broken = "fn a() -> Int {\n    1\n}\n\nfn b(x: Int) -> Int {\n    Result::Err(\n}\n\nfn c() -> Int {\n    2\n}\n";
        let snap = engine.update_document(uri, broken.to_owned());
        assert!(!snap.diagnostics.is_empty(), "broken fn b must emit diagnostic");
        assert_eq!(snap.symbols.len(), 3, "CST outline must still list a, b, c");
        assert!(snap.core.is_some(), "healthy fns a & c must still elaborate!");
    }

    fn reference_offset(src: &str, target_line: u32, target_col: u32) -> Option<usize> {
        if target_line == 0 || target_col == 0 {
            return None;
        }
        let mut line = 1u32;
        let mut col = 1u32;
        for (idx, ch) in src.char_indices() {
            if line == target_line && col == target_col {
                return Some(idx);
            }
            if ch == '\n' {
                if line == target_line {
                    return Some(idx);
                }
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }
        (line == target_line).then_some(src.len())
    }

    #[test]
    fn line_index_agrees_with_linear_conversions_on_every_offset() {
        use kayo_lang_core::lang::syntax_tree::{offset_to_line_col, offset_to_utf16_line_col};
        for text in [
            "",
            "abc",
            "a\nb\n",
            "fn f() {}\r\nenum e { A }\r\n",
            "let é = \"😀x\";\n  ü\n\n😀😀\nlast",
        ] {
            let index = LineIndex::new(text);
            for offset in 0..=text.len() + 2 {
                assert_eq!(
                    index.line_col(text, offset),
                    offset_to_line_col(text, offset),
                    "scalar position of {offset} in {text:?}"
                );
                assert_eq!(
                    index.utf16_line_col(text, offset),
                    offset_to_utf16_line_col(text, offset),
                    "UTF-16 position of {offset} in {text:?}"
                );
            }
            let lines = u32::try_from(index.line_count()).unwrap_or(u32::MAX);
            for line in 0..=lines + 1 {
                for col in 0..12 {
                    assert_eq!(
                        index.offset(text, line, col),
                        reference_offset(text, line, col),
                        "offset of {line}:{col} in {text:?}"
                    );
                }
            }
            let r = IdeRange::from_bytes(text, 0, text.len());
            assert_eq!(
                r.to_lsp_utf16(LineText::indexed(text, &index)),
                r.to_lsp_utf16(text),
                "indexed and throwaway-index LSP conversions agree"
            );
        }
    }

    #[test]
    fn file_uris_are_percent_decoded_and_round_trip() {
        assert_eq!(uri_to_local_path("untitled:Untitled-1"), None);
        assert_eq!(uri_to_local_path("https://example.com/a.kayo"), None);
        assert_eq!(uri_to_local_path("file:///bad%2"), None, "truncated escape");
        assert_eq!(uri_to_local_path("file:///bad%zz"), None, "non-hex escape");
        assert_eq!(uri_to_local_path("file:///a%00b"), None, "embedded NUL");
        assert_eq!(uri_to_local_path("file://"), None);
        #[cfg(unix)]
        {
            assert_eq!(
                uri_to_local_path("file:///tmp/a%20b/c%C3%A9.kayo"),
                Some(PathBuf::from("/tmp/a b/cé.kayo"))
            );
            assert_eq!(
                uri_to_local_path("FILE://localhost/x%23y.kayo?query#frag"),
                Some(PathBuf::from("/x#y.kayo"))
            );
            assert_eq!(uri_to_local_path("file:/abs.kayo"), Some(PathBuf::from("/abs.kayo")));
            assert_eq!(
                uri_to_local_path("file://rel/dir/m.kayo"),
                Some(PathBuf::from("rel/dir/m.kayo"))
            );
            let tricky = Path::new("/tmp/kayo ws/ü%#?.kayo");
            let uri = file_uri_from_path(tricky);
            assert!(!uri.contains(' ') && !uri.contains('#') && !uri.contains('?'), "{uri}");
            assert_eq!(uri_to_local_path(&uri).as_deref(), Some(tricky));
        }
    }

    #[test]
    fn declaration_names_get_exact_token_spans() {
        let src = "  fn f(x: Int) -> Int {\n  enum e { A }\n  pub partial fn fn_x() -> Int {\n";
        let mut out = Vec::new();
        let index = LineIndex::new(src);
        let text = LineText::indexed(src, &index);
        scan_error_headers(text, 0, src.len(), &mut out);
        let sel = |name: &str| {
            out.iter()
                .find(|s| s.name == name)
                .map(|s| (s.kind.as_str(), s.selection_range.start_line, s.selection_range.start_col))
        };
        assert_eq!(sel("f"), Some(("fn", 1, 6)), "`f` must not match inside `fn`: {out:?}");
        assert_eq!(sel("e"), Some(("enum", 2, 8)), "`e` must not match inside `enum`: {out:?}");
        assert_eq!(sel("fn_x"), Some(("fn", 3, 18)), "{out:?}");
        for sym in &out {
            assert_eq!(
                sym.selection_range.end_col - sym.selection_range.start_col,
                u32::try_from(sym.name.len()).unwrap_or(0)
            );
        }

        assert_eq!(
            ident_span("fn f(x) {}", Span::new(0, 10, 1, 1), "f"),
            Some((3, 4)),
            "declared identifier, not the `f` inside `fn`"
        );
        assert_eq!(ident_span("enum e {}", Span::new(0, 9, 1, 1), "e"), Some((5, 6)));
        assert_eq!(ident_span("fn ff() {}", Span::new(0, 10, 1, 1), "f"), None);
    }

    #[test]
    fn cursor_just_past_an_identifier_still_resolves_it() {
        let mut engine = WorkspaceEngine::new();
        let uri = "file:///inclusive.kayo";
        let src = "fn helper(x: Int) -> Int {\n    x\n}\n\nfn caller(y: Int) -> Int {\n    helper(y)\n}\n";
        engine.update_document(uri, src.to_owned());
        let at_end = engine.goto_definition(uri, 6, 11).expect("cursor right after `helper`");
        assert_eq!((at_end.name.as_str(), at_end.range.start_line), ("helper", 1));
        assert_eq!(at_end.range.start_col, 4, "selection is the declared name, not the item");
        let on_y = engine.goto_definition(uri, 6, 12).expect("`y` wins over `helper` ending here");
        assert_eq!((on_y.name.as_str(), on_y.kind.as_str()), ("y", "local"));
        let hover = engine.hover(uri, 1, 10, false, None).expect("hover on the declared name");
        assert!(hover.markdown.contains("fn helper"), "{}", hover.markdown);
        assert!(engine.hover(uri, 4, 1, false, None).is_none(), "blank line resolves nothing");
    }

    struct TempWorkspace(PathBuf);

    impl TempWorkspace {
        fn new(tag: &str) -> Self {
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let dir = std::env::temp_dir().join(format!(
                "kayo ide {tag} {}-{nanos}",
                std::process::id()
            ));
            std::fs::create_dir_all(&dir).expect("create temp workspace");
            Self(canonical_or_raw(&dir))
        }

        fn write(&self, name: &str, text: &str) -> PathBuf {
            let path = self.0.join(name);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent).expect("create parent dir");
            }
            std::fs::write(&path, text).expect("write module");
            path
        }
    }

    impl Drop for TempWorkspace {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn has_error(engine: &WorkspaceEngine, uri: &str) -> bool {
        engine
            .snapshot(uri)
            .is_some_and(|s| s.diagnostics.iter().any(|d| d.severity == IdeSeverity::Error))
    }

    #[test]
    fn open_buffers_feed_multi_file_elaboration_and_refresh_dependents() {
        let ws = TempWorkspace::new("linked");
        let util_disk = "pub fn helper(x: Int) -> Int {\n    x + 1\n}\n";
        let util_path = ws.write("util.kayo", util_disk);
        let main_path = ws.write("main.kayo", "");
        let main_uri = file_uri_from_path(&main_path);
        let util_uri = file_uri_from_path(&util_path);
        assert!(main_uri.contains("%20"), "workspace path exercises percent-encoding: {main_uri}");
        let main_src = "import util::{helper};\n\nfn caller(y: Int) -> Int {\n    helper(y)\n}\n";

        let mut engine = WorkspaceEngine::new();
        let main = engine.update_document(&main_uri, main_src.to_owned());
        assert!(main.diagnostics.is_empty(), "linked main checks cleanly: {:?}", main.diagnostics);
        assert!(main.core.is_some() && main.linked_program.is_some());
        assert_eq!(main.link.path.as_deref(), Some(main_path.as_path()));
        assert_eq!(main.link.module_files.get("util"), Some(&util_path));

        let def = engine.goto_definition(&main_uri, 4, 5).expect("imported helper resolves");
        assert_eq!(def.uri, util_uri, "definition lives in the (unopened) defining file");
        assert_eq!((def.range.start_line, def.range.start_col), (1, 8));
        assert_eq!(def.kind, "fn");
        let hover = engine.hover(&main_uri, 4, 5, false, None).expect("hover imported helper");
        assert!(hover.markdown.contains("fn helper"), "{}", hover.markdown);

        // An unsaved rename in the util buffer (disk still has `helper`) breaks main at once.
        let renamed = "pub fn helper2(x: Int) -> Int {\n    x + 1\n}\n";
        engine.update_document(&util_uri, renamed.to_owned());
        assert!(has_error(&engine, &main_uri), "dependent main must be re-checked on util edit");

        // Restoring the buffer re-checks main against the buffer again.
        engine.update_document(&util_uri, util_disk.to_owned());
        assert!(!has_error(&engine, &main_uri), "{:?}", engine.snapshot(&main_uri).map(|s| &s.diagnostics));

        // References from the declaration in util reach the call site in main.
        let refs = engine.references(&util_uri, 1, 8);
        assert!(
            refs.iter().any(|r| r.uri == main_uri && r.range.start_line == 4),
            "workspace references must include main's call: {refs:?}"
        );
        let def = engine.goto_definition(&main_uri, 4, 5).expect("helper resolves to open util");
        assert_eq!(def.uri, util_uri);

        // Closing a broken util buffer falls back to disk and re-checks main.
        engine.update_document(&util_uri, renamed.to_owned());
        assert!(has_error(&engine, &main_uri));
        engine.close_document(&util_uri);
        assert!(!has_error(&engine, &main_uri), "closing util must refresh main against disk");
    }

    #[test]
    fn load_errors_are_reported_at_the_import_instead_of_falling_back() {
        let ws = TempWorkspace::new("missing");
        let main_path = ws.write("main.kayo", "");
        let uri = file_uri_from_path(&main_path);
        let src = "import nope::{x};\n\nfn f() -> Int {\n    1\n}\n";
        let mut engine = WorkspaceEngine::new();
        let snap = engine.update_document(&uri, src.to_owned());
        assert!(snap.core.is_none(), "no silent single-file fallback");
        let diag = snap
            .diagnostics
            .iter()
            .find(|d| d.severity == IdeSeverity::Error)
            .expect("missing module is surfaced");
        assert_eq!(diag.range.start_line, 1, "anchored at the import: {diag:?}");
        assert!(diag.message.contains("nope"), "{}", diag.message);

        // Creating the module as an open buffer re-checks the importer.
        let nope_uri = file_uri_from_path(&ws.0.join("nope.kayo"));
        engine.update_document(&nope_uri, "pub fn x() -> Int {\n    2\n}\n".to_owned());
        let snap = engine.snapshot(&uri).expect("main still open");
        assert!(snap.core.is_some(), "{:?}", snap.diagnostics);
    }

    fn arith_grammar() -> CoreGrammar {
        let spec = r#"
enum Expr { Lit(Int), Add(Expr, Expr), Mul(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar Arith: Lex <-> Expr {
    Num(n) <-> Expr::Lit(n);
    a "+" b <-> Expr::Add(a, b);
    a "*" b <-> Expr::Mul(a, b);
    "(" e ")" <-> e;
    precedence {
        left Expr::Mul;
        left Expr::Add;
    }
}
"#;
        kayo_lang_core::lang::elaborate_spec(spec)
            .expect("elaborate arith grammar")
            .into_data()
            .grammars
            .into_iter()
            .next()
            .expect("Arith grammar")
    }

    fn recursive_outline(src: &str, res: &GrammarCstResult, node: NodeId, out: &mut Vec<IdeSymbol>) {
        let k = res.arena.node(node).kind;
        if k != GRAMMAR_ROOT_KIND && k != GRAMMAR_ERROR_KIND && k.0 >= GRAMMAR_NT_BASE {
            let name = res.kind_name(k);
            if !name.starts_with("__") {
                let (s, e) = res.arena.node_trimmed_range(node);
                let range = IdeRange::from_bytes(src, s, e);
                out.push(IdeSymbol {
                    name,
                    kind: "nonterminal".to_owned(),
                    range,
                    selection_range: range,
                });
            }
        }
        for &ch in res.arena.node_children(node) {
            if let Some(child) = ch.as_node() {
                recursive_outline(src, res, child, out);
            }
        }
    }

    #[test]
    fn generic_outline_is_iterative_preorder() {
        let g = arith_grammar();
        let mut engine = GenericDslEngine::new(g.clone());
        let small = "1 + 2 * (3 + 4)\n";
        engine.update_document("mem://small", small.to_owned());
        let parsed = parse_grammar_cst_resilient(&g, small);
        let mut expected = Vec::new();
        recursive_outline(small, &parsed, parsed.arena.root, &mut expected);
        assert!(!expected.is_empty());
        assert_eq!(engine.document_symbols("mem://small"), expected);

        let deep = format!("1{}\n", " + 1".repeat(1000));
        engine.update_document("mem://deep", deep);
        let syms = engine.document_symbols("mem://deep");
        assert!(syms.len() >= 1000, "every nested node is listed: {}", syms.len());
        assert!(
            syms.windows(2).all(|w| (w[0].range.start_line, w[0].range.start_col)
                <= (w[1].range.start_line, w[1].range.start_col)),
            "pre-order keeps start positions non-decreasing"
        );
    }

    #[test]
    fn line_index_utf16_reverse_round_trips_every_char_boundary() {
        for text in [
            "",
            "abc",
            "a\nb\n",
            "let é = \"😀x\";\n  ü\n\n😀😀\nlast",
        ] {
            let index = LineIndex::new(text);
            for (offset, _) in text.char_indices() {
                let (line0, utf16_col) = index.utf16_line_col(text, offset);
                assert_eq!(
                    index.offset_from_utf16(text, line0, utf16_col),
                    Some(offset),
                    "UTF-16 round-trip for offset {offset} in {text:?}"
                );
                assert_eq!(
                    index.utf16_to_line_col(text, line0, utf16_col),
                    Some(index.line_col(text, offset)),
                    "UTF-16 to 1-based scalar for offset {offset} in {text:?}"
                );
            }
            assert_eq!(index.offset_from_utf16(text, 999, 0), None);
        }
    }

    struct MockWorkspaceProviders {
        analyses: std::sync::Mutex<Vec<(String, String)>>,
        hovers: std::sync::Mutex<Vec<(String, u32, u32)>>,
        lenses: std::sync::Mutex<BTreeMap<String, usize>>,
        hints: std::sync::Mutex<BTreeMap<String, usize>>,
    }

    impl MockWorkspaceProviders {
        fn new() -> Arc<Self> {
            Arc::new(Self {
                analyses: std::sync::Mutex::new(Vec::new()),
                hovers: std::sync::Mutex::new(Vec::new()),
                lenses: std::sync::Mutex::new(BTreeMap::new()),
                hints: std::sync::Mutex::new(BTreeMap::new()),
            })
        }

        fn analyze_count_for(&self, uri: &str) -> usize {
            self.analyses
                .lock()
                .expect("lock analyses")
                .iter()
                .filter(|(u, _)| u == uri)
                .count()
        }

        fn lens_count_for(&self, uri: &str) -> usize {
            self.lenses
                .lock()
                .expect("lock lenses")
                .get(uri)
                .copied()
                .unwrap_or(0)
        }

        fn hint_count_for(&self, uri: &str) -> usize {
            self.hints
                .lock()
                .expect("lock hints")
                .get(uri)
                .copied()
                .unwrap_or(0)
        }

        fn bump(map: &std::sync::Mutex<BTreeMap<String, usize>>, uri: &str) -> usize {
            let mut guard = map.lock().expect("lock counter map");
            let entry = guard.entry(uri.to_owned()).or_insert(0);
            *entry += 1;
            let count = *entry;
            drop(guard);
            count
        }
    }

    fn range_1(sl: u32, sc: u32, el: u32, ec: u32) -> IdeRange {
        IdeRange {
            start_line: sl,
            start_col: sc,
            end_line: el,
            end_col: ec,
        }
    }

    /// Parses toy `def <name> : <sig> = <body>` and `use <name>` lines across open docs so mock
    /// tests exercise realistic cross-file refs, interface digests, hover, and overlays.
    impl IdeSemanticProvider for MockWorkspaceProviders {
        fn capabilities(&self) -> IdeCapabilities {
            IdeCapabilities {
                spec_name: "mock-archetype3".to_owned(),
                world1_digest: "cafebabe".to_owned(),
                has_grammar: false,
                grammar_name: None,
                extensions: vec!["dsl".to_owned()],
                has_diag: true,
                has_symbols: true,
                has_refs: true,
                has_hover: true,
                law_count: 1,
                machine_count: 0,
            }
        }

        fn analyze(
            &self,
            docs: &BTreeMap<String, String>,
            focus_uri: Option<&str>,
            cancel: &CancelToken,
        ) -> Result<IdeSemanticOutput, IdeProviderError> {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            let uri = focus_uri.unwrap_or_default();
            let text = docs.get(uri).map_or("", String::as_str);
            self.analyses
                .lock()
                .expect("lock analyses")
                .push((uri.to_owned(), text.to_owned()));

            // Collect definitions across all open docs: `def <name> : <sig> = <body>`.
            let mut defs: BTreeMap<String, (String, IdeRange, String)> = BTreeMap::new();
            for (doc_uri, doc_text) in docs {
                for (idx, line) in doc_text.lines().enumerate() {
                    let line_no = u32::try_from(idx + 1).unwrap_or(1);
                    if let Some(rest) = line.strip_prefix("def ") {
                        let name = rest.split_whitespace().next().unwrap_or("");
                        let sig = rest.split('=').next().unwrap_or(rest).trim().to_owned();
                        let end_col = u32::try_from(5 + name.len()).unwrap_or(5);
                        defs.insert(
                            name.to_owned(),
                            (doc_uri.clone(), range_1(line_no, 5, line_no, end_col), sig),
                        );
                    }
                }
            }

            let mut out = IdeSemanticOutput::default();
            for (idx, line) in text.lines().enumerate() {
                let line_no = u32::try_from(idx + 1).unwrap_or(1);
                if let Some(rest) = line.strip_prefix("def ") {
                    let name = rest.split_whitespace().next().unwrap_or("");
                    let sig = rest.split('=').next().unwrap_or(rest).trim();
                    let end_col = u32::try_from(5 + name.len()).unwrap_or(5);
                    let sel = range_1(line_no, 5, line_no, end_col);
                    out.symbols.push(IdeSymbol {
                        name: name.to_owned(),
                        kind: "fn".to_owned(),
                        range: range_1(
                            line_no,
                            1,
                            line_no,
                            u32::try_from(line.len() + 1).unwrap_or(1),
                        ),
                        selection_range: sel,
                    });
                    out.interface_digests.insert(
                        format!("{uri}::{name}"),
                        blake3::hash(sig.as_bytes()).to_hex().to_string(),
                    );
                } else if let Some(rest) = line.strip_prefix("use ") {
                    let name = rest.trim();
                    let end_col = u32::try_from(5 + name.len()).unwrap_or(5);
                    let use_range = range_1(line_no, 5, line_no, end_col);
                    if let Some((def_uri, def_range, _)) = defs.get(name) {
                        out.refs.push(IdeRef {
                            use_uri: None,
                            use_range,
                            def_uri: Some(def_uri.clone()),
                            def_range: *def_range,
                            name: Some(name.to_owned()),
                            kind: Some("fn".to_owned()),
                        });
                    } else {
                        out.diagnostics.push(IdeDiagnostic {
                            range: use_range,
                            severity: IdeSeverity::Error,
                            code: Some("unknown-symbol".to_owned()),
                            message: format!("unknown symbol `{name}`"),
                            hint: Some("declare it with `def`".to_owned()),
                            fix: None,
                            related: vec![IdeRelatedInfo {
                                uri: Some(uri.to_owned()),
                                range: use_range,
                                message: "unresolved reference site".to_owned(),
                            }],
                        });
                    }
                }
            }
            Ok(out)
        }

        fn hover(
            &self,
            docs: &BTreeMap<String, String>,
            uri: &str,
            line: u32,
            col: u32,
            cancel: &CancelToken,
        ) -> Result<Option<IdeHover>, IdeProviderError> {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            self.hovers
                .lock()
                .expect("lock hovers")
                .push((uri.to_owned(), line, col));
            let Some(text) = docs.get(uri) else {
                return Ok(None);
            };
            let line_text = text.lines().nth(usize::try_from(line.saturating_sub(1)).unwrap_or(0));
            Ok(line_text.map(|l| IdeHover {
                markdown: format!("hover({line}:{col}): `{l}`"),
                range: range_1(line, col, line, col.saturating_add(1)),
            }))
        }

        fn eval_query(
            &self,
            query_name: &str,
            args: &[serde_json::Value],
            cancel: &CancelToken,
        ) -> Result<serde_json::Value, IdeProviderError> {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            Ok(serde_json::json!({ "query": query_name, "argc": args.len() }))
        }
    }

    impl IdeVerifyOverlayProvider for MockWorkspaceProviders {
        fn code_lenses(
            &self,
            uri: &str,
            text: &str,
            cancel: &CancelToken,
        ) -> Result<Vec<IdeCodeLens>, IdeProviderError> {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            let count = Self::bump(&self.lenses, uri);
            Ok(text
                .lines()
                .enumerate()
                .filter(|(_, l)| l.starts_with("def "))
                .map(|(idx, l)| {
                    let line_no = u32::try_from(idx + 1).unwrap_or(1);
                    IdeCodeLens {
                        range: range_1(line_no, 1, line_no, 4),
                        title: format!("Proved (#{count}): {l}"),
                        command: Some("kayo.showProof".to_owned()),
                        arguments: vec![uri.to_owned()],
                    }
                })
                .collect())
        }

        fn inlay_hints(
            &self,
            uri: &str,
            text: &str,
            cancel: &CancelToken,
        ) -> Result<Vec<IdeInlayHint>, IdeProviderError> {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            let count = Self::bump(&self.hints, uri);
            Ok(text
                .lines()
                .enumerate()
                .filter(|(_, l)| l.starts_with("use "))
                .map(|(idx, _)| IdeInlayHint {
                    line: u32::try_from(idx + 1).unwrap_or(1),
                    col: 5,
                    label: format!(": Fn (#{count})"),
                    kind: "type".to_owned(),
                })
                .collect())
        }

        fn try_law(
            &self,
            request: &TryLawRequest,
            cancel: &CancelToken,
        ) -> Result<TryLawVerdict, IdeProviderError> {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            Ok(TryLawVerdict {
                status: "proved".to_owned(),
                detail: Some(request.law_expr.clone()),
                counterexample: None,
            })
        }
    }

    #[test]
    fn generic_dsl_engine_archetype3_grammarless_providers_and_queries() {
        let bare = GenericDslEngine::new_grammarless();
        assert!(!bare.capabilities().has_grammar);
        assert!(bare.format_document("file:///x.dsl").is_err());

        let mock = MockWorkspaceProviders::new();
        let mut engine = GenericDslEngine::with_providers(
            None,
            Some(Arc::clone(&mock) as Arc<dyn IdeSemanticProvider>),
            Some(Arc::clone(&mock) as Arc<dyn IdeVerifyOverlayProvider>),
        );
        let caps = engine.capabilities();
        assert!(!caps.has_grammar);
        assert!(caps.has_diag && caps.has_symbols && caps.has_refs && caps.has_hover);
        assert_eq!(caps.spec_name, "mock-archetype3");

        let uri = "file:///emoji.dsl";
        let src = "def alpha : Int = \"😀\"\nuse missing\n";
        let diags = engine.update_document(uri, src.to_owned());
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code.as_deref(), Some("unknown-symbol"));
        assert_eq!(diags[0].related.len(), 1);
        assert_eq!(engine.diagnostics(uri), diags.as_slice());

        let syms = engine.document_symbols(uri);
        assert_eq!(syms.len(), 1);
        assert_eq!(syms[0].name, "alpha");

        // Hover at 1-based scalar and 0-based UTF-16 position after surrogate-pair emoji `😀`.
        let hov = engine.hover(uri, 1, 21).expect("hover scalar");
        assert!(hov.markdown.contains("hover(1:21)"), "{}", hov.markdown);
        // Line 0: `def alpha : Int = "😀"` -> 19 ASCII chars + 2 UTF-16 units for 😀 = UTF-16 col 21 is `"` (scalar col 21).
        let hov_u16 = engine.hover_utf16(uri, 0, 21).expect("hover utf16");
        assert!(hov_u16.markdown.contains("hover(1:21)"), "{}", hov_u16.markdown);

        assert_eq!(engine.code_lenses(uri).len(), 1);
        assert_eq!(engine.inlay_hints(uri).len(), 1);
        assert!(bare.completion(uri, 1, 1).is_empty());
        let a3_comps = engine.completion(uri, 1, 1);
        assert!(
            a3_comps.iter().any(|c| c.label == "alpha" && c.kind == "fn"),
            "Archetype 3 grammarless completion must include in-scope semantic symbols: {a3_comps:?}"
        );
        assert!(engine.format_document(uri).is_err());
        assert!(engine.format_range(uri, 1, 1, 1, 5).is_err());

        let q = engine
            .eval_query("ping", &[serde_json::json!(42)])
            .expect("eval_query");
        assert_eq!(q["query"], "ping");
        assert_eq!(q["argc"], 1);
        let verdict = engine
            .try_law(&TryLawRequest {
                law_expr: "forall x: Int. x == x".to_owned(),
                rlimit: None,
            })
            .expect("try_law");
        assert_eq!(verdict.status, "proved");

        // Lock-free snapshot remains immutable after subsequent edits.
        let snap1 = engine.snapshot();
        engine.update_document(uri, "def beta : Int = 2\n".to_owned());
        assert_eq!(snap1.symbols[uri][0].name, "alpha");
        assert_eq!(engine.document_symbols(uri)[0].name, "beta");
    }

    #[test]
    fn generic_dsl_engine_cross_file_definition_references_and_rename() {
        let mock = MockWorkspaceProviders::new();
        let mut engine = GenericDslEngine::with_providers(
            None,
            Some(Arc::clone(&mock) as Arc<dyn IdeSemanticProvider>),
            Some(Arc::clone(&mock) as Arc<dyn IdeVerifyOverlayProvider>),
        );
        let defs_uri = "file:///defs.dsl";
        let uses_uri = "file:///uses.dsl";
        engine.update_document(defs_uri, "def foo : Int = 1\nuse foo\n".to_owned());
        engine.update_document(uses_uri, "use foo\n".to_owned());

        // Go-to-definition from `use foo` in uses.dsl resolves to `def foo` in defs.dsl!
        let def = engine
            .goto_definition(uses_uri, 1, 6)
            .expect("cross-file goto_definition");
        assert_eq!(def.uri, defs_uri);
        assert_eq!(def.name, "foo");
        assert_eq!(def.range, range_1(1, 5, 1, 8));

        // References with include_declaration=false returns only the 2 use sites.
        let uses_only = engine.references(defs_uri, 1, 6, false);
        assert_eq!(uses_only.len(), 2, "{uses_only:?}");
        assert!(uses_only.iter().any(|r| r.uri == defs_uri && r.range == range_1(2, 5, 2, 8)));
        assert!(uses_only.iter().any(|r| r.uri == uses_uri && r.range == range_1(1, 5, 1, 8)));

        // References with include_declaration=true returns def + both uses.
        let with_def = engine.references(uses_uri, 1, 6, true);
        assert_eq!(with_def.len(), 3, "{with_def:?}");

        // Rename edits across both open documents.
        let edits = engine.rename_edits(uses_uri, 1, 6, "bar");
        assert_eq!(edits.len(), 2);
        assert_eq!(
            edits[defs_uri],
            vec![
                (range_1(1, 5, 1, 8), "bar".to_owned()),
                (range_1(2, 5, 2, 8), "bar".to_owned()),
            ]
        );
        assert_eq!(edits[uses_uri], vec![(range_1(1, 5, 1, 8), "bar".to_owned())]);
    }

    #[test]
    fn generic_dsl_engine_early_cutoff_skips_dependent_overlays() {
        let mock = MockWorkspaceProviders::new();
        let mut engine = GenericDslEngine::with_providers(
            None,
            Some(Arc::clone(&mock) as Arc<dyn IdeSemanticProvider>),
            Some(Arc::clone(&mock) as Arc<dyn IdeVerifyOverlayProvider>),
        );
        let a_uri = "file:///a.dsl";
        let b_uri = "file:///b.dsl";
        engine.update_document(a_uri, "def foo : Int = 1\n".to_owned());
        engine.update_document(b_uri, "def bar : Int = 2\nuse foo\n".to_owned());

        let b_analyze_before = mock.analyze_count_for(b_uri);
        let b_lens_calls_before = mock.lens_count_for(b_uri);
        let b_hint_calls_before = mock.hint_count_for(b_uri);
        let cached_lenses = engine.code_lenses(b_uri);
        let cached_hints = engine.inlay_hints(b_uri);

        // Body-only edit to `a.dsl` preserves `interface_digests` -> early cutoff hits!
        engine.update_document(a_uri, "def foo : Int = 999\n".to_owned());
        let snap_cutoff = engine.snapshot();
        assert!(snap_cutoff.docs[a_uri].early_cutoff_hit);
        assert_eq!(mock.analyze_count_for(b_uri), b_analyze_before);
        assert_eq!(mock.lens_count_for(b_uri), b_lens_calls_before);
        assert_eq!(mock.hint_count_for(b_uri), b_hint_calls_before);
        assert_eq!(engine.code_lenses(b_uri), cached_lenses);
        assert_eq!(engine.inlay_hints(b_uri), cached_hints);

        // Signature edit to `a.dsl` changes `interface_digests` -> dependent `b.dsl` recomputes!
        engine.update_document(a_uri, "def foo : Str = \"ok\"\n".to_owned());
        let snap_changed = engine.snapshot();
        assert!(!snap_changed.docs[a_uri].early_cutoff_hit);
        assert_eq!(mock.analyze_count_for(b_uri), b_analyze_before + 1);
        assert_eq!(mock.lens_count_for(b_uri), b_lens_calls_before + 1);
        assert_eq!(mock.hint_count_for(b_uri), b_hint_calls_before + 1);
        assert_ne!(engine.code_lenses(b_uri), cached_lenses);
        assert_ne!(engine.inlay_hints(b_uri), cached_hints);
    }

    #[test]
    fn generic_dsl_engine_blake3_cst_cache_doc_ids_and_completion() {
        let g = arith_grammar();
        let mut engine = GenericDslEngine::new(g);
        let a = "mem://a.arith";
        let b = "mem://b.arith";

        engine.update_document(a, "1 + 2".to_owned());
        assert_eq!(engine.cst_parse_count(), 1);
        let id_a = engine.doc_id(a).expect("doc_id for a");
        assert_eq!(engine.uri_for_doc_id(id_a), Some(a));

        // Same text never double-parses!
        engine.update_document(a, "1 + 2".to_owned());
        assert_eq!(engine.cst_parse_count(), 1);

        // Edit parses once, then undo back to `"1 + 2"` hits BLAKE3 cache!
        engine.update_document(a, "1 + 3".to_owned());
        assert_eq!(engine.cst_parse_count(), 2);
        engine.update_document(a, "1 + 2".to_owned());
        assert_eq!(engine.cst_parse_count(), 2);

        // Close and reopen with cached text keeps deterministic doc_id and hits cache!
        engine.close_document(a);
        engine.update_document(a, "1 + 2".to_owned());
        assert_eq!(engine.doc_id(a), Some(id_a));
        assert_eq!(engine.cst_parse_count(), 2);

        // Completion delegates to `expected_terminals_at`.
        engine.update_document(b, "(1 + 2 ".to_owned());
        let id_b = engine.doc_id(b).expect("doc_id for b");
        assert_ne!(id_a, id_b);
        let comps = engine.completion(b, 1, 8);
        assert!(
            comps.iter().any(|c| c.label == ")"),
            "expected closing paren completion: {comps:?}"
        );
    }

    struct ResilientProbeProvider {
        seen_inputs: std::sync::Mutex<Vec<String>>,
    }

    impl ResilientProbeProvider {
        fn new() -> Arc<Self> {
            Arc::new(Self {
                seen_inputs: std::sync::Mutex::new(Vec::new()),
            })
        }
    }

    impl IdeSemanticProvider for ResilientProbeProvider {
        fn capabilities(&self) -> IdeCapabilities {
            IdeCapabilities {
                spec_name: "resilient-probe".to_owned(),
                world1_digest: "1234".to_owned(),
                has_grammar: true,
                grammar_name: Some("Arith".to_owned()),
                extensions: vec!["arith".to_owned()],
                has_diag: true,
                has_symbols: true,
                has_refs: false,
                has_hover: false,
                law_count: 0,
                machine_count: 0,
            }
        }

        fn analyze(
            &self,
            docs: &BTreeMap<String, String>,
            focus_uri: Option<&str>,
            cancel: &CancelToken,
        ) -> Result<IdeSemanticOutput, IdeProviderError> {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            let text = focus_uri
                .and_then(|u| docs.get(u))
                .map_or("", String::as_str);
            self.seen_inputs
                .lock()
                .expect("lock seen_inputs")
                .push(text.to_owned());
            let mut out = IdeSemanticOutput::default();
            if text.contains('9') {
                out.diagnostics.push(IdeDiagnostic {
                    range: range_1(1, 1, 1, 2),
                    severity: IdeSeverity::Warning,
                    code: Some("forbidden-nine".to_owned()),
                    message: "semantic warning: digit 9".to_owned(),
                    hint: None,
                    fix: None,
                    related: Vec::new(),
                });
            }
            out.symbols.push(IdeSymbol {
                name: format!("expr:{text}"),
                kind: "expr".to_owned(),
                range: range_1(1, 1, 1, u32::try_from(text.len() + 1).unwrap_or(1)),
                selection_range: range_1(1, 1, 1, 2),
            });
            Ok(out)
        }

        fn hover(
            &self,
            _docs: &BTreeMap<String, String>,
            _uri: &str,
            _line: u32,
            _col: u32,
            _cancel: &CancelToken,
        ) -> Result<Option<IdeHover>, IdeProviderError> {
            Ok(None)
        }

        fn eval_query(
            &self,
            _query_name: &str,
            _args: &[serde_json::Value],
            _cancel: &CancelToken,
        ) -> Result<serde_json::Value, IdeProviderError> {
            Err(IdeProviderError::Unsupported("eval_query".to_owned()))
        }
    }

    fn stmt_list_grammar() -> CoreGrammar {
        let spec = r#"
enum StmtList { List(List<Stmt>) }
enum Stmt { Val(Str, Int) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
    Num: Int = "[0-9]+",
}
grammar Stmts: Lex <-> StmtList {
    StmtList {
        items:Stmt* <-> StmtList::List(items);
    }
    Stmt {
        "val" Ident(name) "=" Num(val) ";" <-> Stmt::Val(name, val);
    }
}
"#;
        kayo_lang_core::lang::elaborate_spec(spec)
            .expect("elaborate stmt list grammar")
            .into_data()
            .grammars
            .into_iter()
            .next()
            .expect("Stmts grammar")
    }

    #[test]
    fn generic_dsl_engine_host_resilient_feeding_repaired_and_healthy_slices() {
        // Case A: CPCT+ repairs `(9 + 2` -> `(9 + 2)` and feeds repaired source to semantic provider.
        let probe = ResilientProbeProvider::new();
        let mut engine = GenericDslEngine::with_providers(
            Some(arith_grammar()),
            Some(Arc::clone(&probe) as Arc<dyn IdeSemanticProvider>),
            None,
        );
        let uri = "mem://broken.arith";
        let diags = engine.update_document(uri, "(9 + 2".to_owned());
        assert!(
            diags.iter().any(|d| d.code.as_deref() == Some("cpct-recovery")),
            "Tier-0 CPCT+ diagnostic must be emitted: {diags:?}"
        );
        assert!(
            diags.iter().any(|d| d.code.as_deref() == Some("forbidden-nine")),
            "Tier-1 semantic diagnostic must still run on repaired source: {diags:?}"
        );
        let seen = probe.seen_inputs.lock().expect("lock seen_inputs");
        assert!(
            seen.iter().any(|s| s == "(9 + 2)"),
            "host must feed CPCT+-repaired source to semantic provider: {seen:?}"
        );
        drop(seen);
        let syms = engine.document_symbols(uri);
        assert!(
            syms.iter().any(|s| s.name == "expr:(9 + 2)"),
            "semantic symbols must be produced from repaired source: {syms:?}"
        );

        // Case B: Multi-declaration file with broken middle decl -> healthy sibling still yields
        // Tier-1 semantic diagnostics & symbols alongside Tier-0 CPCT+ diagnostics.
        let probe2 = ResilientProbeProvider::new();
        let mut engine2 = GenericDslEngine::with_providers(
            Some(stmt_list_grammar()),
            Some(Arc::clone(&probe2) as Arc<dyn IdeSemanticProvider>),
            None,
        );
        let uri2 = "mem://mixed.stmts";
        let mixed = "val a = 1;\nval b = @ @ @ @;\nval c = 9;\n";
        let diags2 = engine2.update_document(uri2, mixed.to_owned());
        assert!(
            diags2.iter().any(|d| d.code.as_deref() == Some("cpct-recovery")),
            "broken line 2 emits CPCT+ diagnostic: {diags2:?}"
        );
        assert!(
            diags2.iter().any(|d| d.code.as_deref() == Some("forbidden-nine")),
            "healthy sibling on line 3 must still yield Tier-1 semantic diagnostic: {diags2:?}"
        );
        let syms2 = engine2.document_symbols(uri2);
        assert!(
            syms2.iter().any(|s| s.name.contains("val c = 9;")),
            "healthy sibling must yield semantic symbol: {syms2:?}"
        );

        // Verify healthy-slice range rebasing preserves exact original 1-based line/col offsets.
        let rebased = rebase_semantic_output(
            IdeSemanticOutput {
                diagnostics: vec![IdeDiagnostic {
                    range: range_1(1, 5, 1, 9),
                    severity: IdeSeverity::Warning,
                    code: Some("slice-diag".to_owned()),
                    message: "slice".to_owned(),
                    hint: None,
                    fix: None,
                    related: vec![IdeRelatedInfo {
                        uri: Some("mem://other.stmts".to_owned()),
                        range: range_1(1, 1, 1, 4),
                        message: "other file".to_owned(),
                    }],
                }],
                symbols: vec![IdeSymbol {
                    name: "c".to_owned(),
                    kind: "val".to_owned(),
                    range: range_1(1, 1, 2, 3),
                    selection_range: range_1(1, 5, 1, 6),
                }],
                refs: Vec::new(),
                interface_digests: BTreeMap::new(),
            },
            uri2,
            3,
            1,
        );
        assert_eq!(rebased.diagnostics[0].range, range_1(3, 5, 3, 9));
        assert_eq!(
            rebased.diagnostics[0].related[0].range,
            range_1(1, 1, 1, 4),
            "related locations in other URIs must not be shifted"
        );
        assert_eq!(rebased.symbols[0].range, range_1(3, 1, 4, 3));
        assert_eq!(rebased.symbols[0].selection_range, range_1(3, 5, 3, 6));
    }

    #[test]
    fn generic_dsl_engine_cancel_token_invalidation_and_cancellation() {
        let mock = MockWorkspaceProviders::new();
        let mut engine = GenericDslEngine::with_providers(
            None,
            Some(Arc::clone(&mock) as Arc<dyn IdeSemanticProvider>),
            Some(Arc::clone(&mock) as Arc<dyn IdeVerifyOverlayProvider>),
        );
        let uri = "file:///cancel.dsl";
        engine.update_document(uri, "def a : Int = 1\nuse a\n".to_owned());
        let snap1 = engine.snapshot();
        assert!(!snap1.cancel.is_cancelled());
        assert_eq!(snap1.code_lenses(uri).len(), 1);

        // Next update cancels the previous snapshot's CancelToken and mints a fresh one.
        engine.update_document(uri, "def a : Int = 2\nuse a\n".to_owned());
        assert!(snap1.cancel.is_cancelled());
        assert!(snap1.code_lenses(uri).is_empty());
        let snap2 = engine.snapshot();
        assert!(!snap2.cancel.is_cancelled());

        // Cancelling the active token aborts hover/lenses/hints.
        engine.cancel_token().cancel();
        assert!(engine.hover(uri, 1, 5).is_none());
        assert!(engine.code_lenses(uri).is_empty());
        assert!(engine.inlay_hints(uri).is_empty());

        // Pre-cancelled token skips provider work during update_document_with_cancel, never
        // publishes an already-cancelled snapshot token, and clears `interface_digests`.
        let calls_before = mock.analyze_count_for(uri);
        let pre_cancelled = CancelToken::new();
        pre_cancelled.cancel();
        engine.update_document_with_cancel(uri, "def b : Int = 3\n".to_owned(), pre_cancelled);
        assert_eq!(mock.analyze_count_for(uri), calls_before);
        let post_snap = engine.snapshot();
        assert!(
            !post_snap.cancel.is_cancelled(),
            "published snapshot must never carry an already-cancelled token"
        );
        assert!(
            post_snap.docs[uri].interface_digests.is_empty(),
            "cancelled update must clear interface_digests to prevent stale early cutoff"
        );
    }

    fn apply_edits(src: &str, edits: &[(IdeRange, String)]) -> String {
        let index = LineIndex::new(src);
        let mut byte_edits: Vec<(usize, usize, &str)> = edits
            .iter()
            .map(|(r, rep)| {
                let s = index.offset(src, r.start_line, r.start_col).expect("start offset");
                let e = index.offset(src, r.end_line, r.end_col).expect("end offset");
                (s, e, rep.as_str())
            })
            .collect();
        byte_edits.sort_by_key(|a| std::cmp::Reverse(a.0));
        let mut out = src.to_owned();
        for (s, e, rep) in byte_edits {
            out.replace_range(s..e, rep);
        }
        out
    }

    #[test]
    fn workspace_engine_rename_edits_narrows_spans_and_refuses_unsafe_occurrences() {
        let mut engine = WorkspaceEngine::new();
        let uri = "file:///rename_safe.kayo";
        let src = "\
pub fn helper(x: Int) -> Int {
    x + 1
}

pub fn caller(y: Int) -> Int {
    helper(helper(y))
}
";
        engine.update_document(uri, src.to_owned());

        // Rename `helper` -> `bump`: includes definition AND both call sites, NEVER deleting `(y)`!
        let edits = engine
            .rename_edits(uri, 6, 6, "bump")
            .expect("safe fn rename");
        assert_eq!(edits[uri].len(), 3, "def + 2 calls: {:?}", edits[uri]);
        let rewritten = apply_edits(src, &edits[uri]);
        assert!(
            rewritten.contains("pub fn bump(x: Int) -> Int"),
            "definition renamed: {rewritten}"
        );
        assert!(
            rewritten.contains("bump(bump(y))"),
            "call arguments must be preserved intact: {rewritten}"
        );
        assert!(
            parse_program(&rewritten).is_ok(),
            "renamed program must parse cleanly: {rewritten}"
        );

        // Rename local param `x` -> `n`: includes param binder and body use without losing `: Int`.
        let local_edits = engine
            .rename_edits(uri, 2, 5, "n")
            .expect("safe local rename");
        let rewritten_local = apply_edits(src, &local_edits[uri]);
        assert!(
            rewritten_local.contains("pub fn helper(n: Int) -> Int {\n    n + 1\n}"),
            "local rename must preserve type annotation: {rewritten_local}"
        );

        // Synthesized `Mini_parse_str` cannot be narrowed to `Mini` -> refuse cleanly!
        let syn_uri = "file:///rename_syn.kayo";
        let syn_src = "\
enum Atom { Num(Int) }
grammar Mini : Str <-> Atom {
    token NUM: Int = \"[0-9]+\";
    NUM(n) <-> Atom::Num(n);
}
fn demo() -> Option<Atom> {
    Mini_parse_str(\"1\")
}
";
        engine.update_document(syn_uri, syn_src.to_owned());
        assert!(
            engine.rename_edits(syn_uri, 2, 10, "Big").is_err(),
            "synthesized Mini_parse_str must cause rename_edits from grammar def to refuse cleanly"
        );
        assert!(
            engine.rename_edits(syn_uri, 7, 10, "Big").is_err(),
            "synthesized Mini_parse_str must cause rename_edits from call site to refuse cleanly"
        );

        // Struct type recorded on parameter name `x` (`fn f(x: Foo)`) cannot be narrowed to `Foo` -> refuse cleanly!
        let ty_uri = "file:///rename_ty.kayo";
        let ty_src = "\
struct Foo { a: Int }
fn use_foo(x: Foo) -> Int {
    x.a
}
";
        engine.update_document(ty_uri, ty_src.to_owned());
        assert!(
            engine.rename_edits(ty_uri, 1, 8, "Bar").is_err(),
            "parameter type span without `Foo` identifier must refuse rename cleanly"
        );

        // Invalid target identifier is refused.
        assert!(engine.rename_edits(uri, 6, 6, "").is_err());
        assert!(engine.rename_edits(uri, 6, 6, "1bad").is_err());
    }

    #[test]
    fn generic_rename_refuses_cst_nonterminals_and_repaired_documents() {
        // 1. CST nonterminals must never be targeted by goto_definition, references, or rename.
        let mut grammar_only = GenericDslEngine::new(arith_grammar());
        let uri = "mem://expr.arith";
        grammar_only.update_document(uri, "1 + 2\n".to_owned());
        assert!(
            grammar_only
                .document_symbols(uri)
                .iter()
                .any(|s| s.kind == "nonterminal"),
            "outline includes CST nonterminals"
        );
        assert!(grammar_only.goto_definition(uri, 1, 1).is_none());
        assert!(grammar_only.references(uri, 1, 1, true).is_empty());
        assert!(grammar_only.rename_edits(uri, 1, 1, "renamed").is_empty());

        // 2. Any involved document with CPCT+ syntax errors refuses rename_edits cleanly.
        let probe = ResilientProbeProvider::new();
        let mut engine = GenericDslEngine::with_providers(
            Some(arith_grammar()),
            Some(Arc::clone(&probe) as Arc<dyn IdeSemanticProvider>),
            None,
        );
        let broken_uri = "mem://broken_rename.arith";
        engine.update_document(broken_uri, "(9 + 2".to_owned());
        assert!(
            engine.snapshot().docs[broken_uri].has_parse_errors,
            "broken doc must record has_parse_errors"
        );
        assert!(
            engine.rename_edits(broken_uri, 1, 1, "x").is_empty(),
            "rename_edits must return empty when doc had CPCT+ repairs"
        );
    }

    struct RepairedCoordProvider {
        seen_hover_pos: std::sync::Mutex<Vec<(u32, u32)>>,
    }

    impl RepairedCoordProvider {
        fn new() -> Arc<Self> {
            Arc::new(Self {
                seen_hover_pos: std::sync::Mutex::new(Vec::new()),
            })
        }
    }

    impl IdeSemanticProvider for RepairedCoordProvider {
        fn capabilities(&self) -> IdeCapabilities {
            IdeCapabilities {
                spec_name: "repaired-coord".to_owned(),
                world1_digest: "abcd".to_owned(),
                has_grammar: true,
                grammar_name: Some("Arith".to_owned()),
                extensions: vec!["arith".to_owned()],
                has_diag: true,
                has_symbols: true,
                has_refs: false,
                has_hover: true,
                law_count: 0,
                machine_count: 0,
            }
        }

        fn analyze(
            &self,
            docs: &BTreeMap<String, String>,
            focus_uri: Option<&str>,
            _cancel: &CancelToken,
        ) -> Result<IdeSemanticOutput, IdeProviderError> {
            let text = focus_uri
                .and_then(|u| docs.get(u))
                .map_or("", String::as_str);
            let mut out = IdeSemanticOutput::default();
            if let Some(pos) = text.find('9') {
                let idx = LineIndex::new(text);
                let range = IdeRange::from_bytes(LineText::indexed(text, &idx), pos, pos + 1);
                out.diagnostics.push(IdeDiagnostic {
                    range,
                    severity: IdeSeverity::Warning,
                    code: Some("nine-at".to_owned()),
                    message: "digit 9".to_owned(),
                    hint: None,
                    fix: None,
                    related: Vec::new(),
                });
                out.symbols.push(IdeSymbol {
                    name: "nine".to_owned(),
                    kind: "lit".to_owned(),
                    range,
                    selection_range: range,
                });
            }
            Ok(out)
        }

        fn hover(
            &self,
            docs: &BTreeMap<String, String>,
            uri: &str,
            line: u32,
            col: u32,
            _cancel: &CancelToken,
        ) -> Result<Option<IdeHover>, IdeProviderError> {
            self.seen_hover_pos
                .lock()
                .expect("lock hover pos")
                .push((line, col));
            let Some(text) = docs.get(uri) else {
                return Ok(None);
            };
            let idx = LineIndex::new(text);
            let Some(off) = idx.offset(text, line, col) else {
                return Ok(None);
            };
            if text.as_bytes().get(off) == Some(&b'9') {
                return Ok(Some(IdeHover {
                    markdown: "literal nine".to_owned(),
                    range: IdeRange::from_bytes(LineText::indexed(text, &idx), off, off + 1),
                }));
            }
            Ok(None)
        }

        fn eval_query(
            &self,
            _query_name: &str,
            _args: &[serde_json::Value],
            _cancel: &CancelToken,
        ) -> Result<serde_json::Value, IdeProviderError> {
            Err(IdeProviderError::Unsupported("eval_query".to_owned()))
        }
    }

    #[test]
    fn generic_dsl_engine_maps_repaired_coords_for_diagnostics_symbols_and_hover() {
        let provider = RepairedCoordProvider::new();
        let mut engine = GenericDslEngine::with_providers(
            Some(arith_grammar()),
            Some(Arc::clone(&provider) as Arc<dyn IdeSemanticProvider>),
            None,
        );
        let uri = "mem://shifted.arith";
        // Original: `"1 + @ 9\n"` -> `9` is at 1-based col 7..8; CPCT+ deletes `@ `, shifting
        // `9` in repaired source (`"1 + 9\n"`) to col 5..6!
        let diags = engine.update_document(uri, "1 + @ 9\n".to_owned());
        let nine_diag = diags
            .iter()
            .find(|d| d.code.as_deref() == Some("nine-at"))
            .expect("semantic diagnostic for `9`");
        assert_eq!(
            nine_diag.range,
            range_1(1, 7, 1, 8),
            "repaired diagnostic range must map back to original col 7..8"
        );
        let syms = engine.document_symbols(uri);
        assert_eq!(
            syms[0].selection_range,
            range_1(1, 7, 1, 8),
            "repaired symbol selection_range must map back to original col 7..8"
        );

        // Hover at ORIGINAL col 7 maps forward into repaired col 5, and maps returned range back
        // to ORIGINAL col 7..8!
        let hov = engine.hover(uri, 1, 7).expect("hover on original `9`");
        assert_eq!(hov.markdown, "literal nine");
        assert_eq!(hov.range, range_1(1, 7, 1, 8));
        assert_eq!(
            provider.seen_hover_pos.lock().expect("lock").as_slice(),
            &[(1, 5)],
            "hover cursor must map forward into repaired source coordinates"
        );

        // Completion merges in-scope semantic symbols (`nine`) alongside LR expected terminals!
        let comps = engine.completion(uri, 1, 1);
        assert!(
            comps.iter().any(|c| c.label == "nine" && c.kind == "lit"),
            "grammar-backed completion must include semantic symbols: {comps:?}"
        );
        assert!(
            comps.iter().any(|c| c.label == "("),
            "grammar-backed completion must retain LR terminals: {comps:?}"
        );
    }

    #[test]
    fn generic_dsl_engine_early_cutoff_refreshes_on_symbol_shift_and_hover_with_cancel() {
        let mock = MockWorkspaceProviders::new();
        let mut engine = GenericDslEngine::with_providers(
            None,
            Some(Arc::clone(&mock) as Arc<dyn IdeSemanticProvider>),
            Some(Arc::clone(&mock) as Arc<dyn IdeVerifyOverlayProvider>),
        );
        let a_uri = "file:///shift_a.dsl";
        let b_uri = "file:///shift_b.dsl";
        engine.update_document(a_uri, "def foo : Int = 1\n".to_owned());
        engine.update_document(b_uri, "use foo\n".to_owned());
        assert_eq!(
            engine.goto_definition(b_uri, 1, 6).expect("def line 1").range.start_line,
            1
        );

        // Inserting a leading blank line keeps `interface_digests` identical but shifts `foo`'s
        // `selection_range` from line 1 to line 2 -> must NOT cut off dependent `b_uri`!
        engine.update_document(a_uri, "\ndef foo : Int = 1\n".to_owned());
        assert!(!engine.snapshot().docs[a_uri].early_cutoff_hit);
        assert_eq!(
            engine.goto_definition(b_uri, 1, 6).expect("def line 2").range.start_line,
            2,
            "dependent goto_definition must reflect shifted line 2"
        );

        // Per-request `hover_with_cancel` and `hover_utf16_with_cancel` honour request token
        // without cancelling the engine's snapshot token.
        let req_cancel = CancelToken::new();
        req_cancel.cancel();
        assert!(engine.hover_with_cancel(a_uri, 2, 5, &req_cancel).is_none());
        assert!(engine.hover_utf16_with_cancel(a_uri, 1, 4, &req_cancel).is_none());
        assert!(
            engine.hover(a_uri, 2, 5).is_some(),
            "cancelling one hover request must not cancel subsequent hovers"
        );
    }

    #[test]
    fn generic_dsl_engine_cst_cache_is_bounded_per_doc_and_across_closed_docs() {
        let mut engine = GenericDslEngine::new(arith_grammar());
        let uri = "mem://bounded.arith";
        // 5 distinct versions exceed MAX_CST_CACHE_PER_DOC (4), evicting v1 (`"1 + 1"`).
        for i in 1..=5 {
            engine.update_document(uri, format!("1 + {i}"));
        }
        assert_eq!(engine.cst_parse_count(), 5);
        assert_eq!(engine.cst_cache[&engine.doc_id(uri).expect("id")].len(), 4);

        // Reverting to v2 (`"1 + 2"`) hits cache; reverting to evicted v1 (`"1 + 1"`) re-parses.
        engine.update_document(uri, "1 + 2".to_owned());
        assert_eq!(engine.cst_parse_count(), 5);
        engine.update_document(uri, "1 + 1".to_owned());
        assert_eq!(engine.cst_parse_count(), 6);

        // Closing > MAX_CLOSED_CST_CACHE_DOCS distinct documents evicts old closed caches.
        for i in 0..16 {
            let u = format!("mem://temp_{i}.arith");
            engine.update_document(&u, format!("{i} + 1"));
            engine.close_document(&u);
        }
        assert!(
            engine.cst_cache.len() <= MAX_CLOSED_CST_CACHE_DOCS + 1,
            "closed doc caches must be bounded: {}",
            engine.cst_cache.len()
        );
    }

    #[test]
    fn workspace_engine_tracks_transitive_imports_and_use_law_group() {
        let ws = TempWorkspace::new("transitive");
        let leaf_path = ws.write("leaf.kayo", "pub fn broken_leaf() -> Int { 1 + }\n");
        let mid_path = ws.write(
            "mid.kayo",
            "import leaf::{broken_leaf};\npub fn mid_fn() -> Int { broken_leaf() }\n",
        );
        let main_path = ws.write(
            "main.kayo",
            "import mid::{mid_fn};\npub fn entry() -> Int { mid_fn() }\n",
        );
        let leaf_uri = file_uri_from_path(&leaf_path);
        let main_uri = file_uri_from_path(&main_path);
        let _ = mid_path;

        let mut engine = WorkspaceEngine::new();
        let snap = engine.update_document(
            &main_uri,
            "import mid::{mid_fn};\npub fn entry() -> Int { mid_fn() }\n".to_owned(),
        );
        assert!(snap.core.is_none(), "broken transitive leaf must fail main");
        assert!(
            snap.link.module_files.values().any(|p| p == &leaf_path),
            "transitive failing error_origin must be tracked in main.link.module_files: {:?}",
            snap.link.module_files
        );

        // Fixing `leaf.kayo` as an open buffer refreshes `main.kayo` automatically!
        engine.update_document(
            &leaf_uri,
            "pub fn broken_leaf() -> Int {\n    42\n}\n".to_owned(),
        );
        let refreshed = engine.snapshot(&main_uri).expect("main still open");
        assert!(
            refreshed.core.is_some(),
            "fixing transitive leaf must refresh main: {:?}",
            refreshed.diagnostics
        );

        // `use law_group` module dependency is also tracked and refreshed on edit.
        let lg_path = ws.write(
            "laws.kayo",
            "pub law_group ring @ \"1.0.0\" {\n    law refl: forall x: Int. x == x;\n}\n",
        );
        let user_path = ws.write("lg_user.kayo", "");
        let lg_uri = file_uri_from_path(&lg_path);
        let user_uri = file_uri_from_path(&user_path);
        let user_src = "use law_group laws::ring @ \"1.0.0\";\npub fn ok() -> Int { 1 }\n";
        let user_snap = engine.update_document(&user_uri, user_src.to_owned());
        assert!(user_snap.core.is_some(), "{:?}", user_snap.diagnostics);
        assert!(
            user_snap.link.module_files.values().any(|p| p == &lg_path),
            "use law_group module must be tracked: {:?}",
            user_snap.link.module_files
        );
        engine.update_document(&lg_uri, "pub law_group ring @ \"1.0.0\" { broken\n".to_owned());
        assert!(
            has_error(&engine, &user_uri),
            "breaking laws.kayo must refresh lg_user.kayo"
        );
    }

    fn toy_stmt_grammar() -> CoreGrammar {
        let src = r#"
pub enum ToyStmt {
    Let(Str, Int),
    Eval(Str),
}
pub enum ToyProg {
    Seq(List<ToyStmt>),
}
tokens ToyStmtLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
pub grammar ToyStmtLang: ToyStmtLex <-> ToyProg {
    ToyProg {
        stmts:ToyStmt* <-> ToyProg::Seq(stmts);
    }
    ToyStmt {
        "let" Ident(n) "=" Num(v) ";" <-> ToyStmt::Let(n, v);
        "eval" Ident(n) ";" <-> ToyStmt::Eval(n);
    }
}
"#;
        let prog = parse_program(src).expect("parse toy_stmt grammar");
        let core = check_and_elaborate(&prog).expect("elaborate toy_stmt grammar");
        core.grammars[0].clone()
    }

    fn toy_ir_grammar() -> CoreGrammar {
        let src = r#"
pub enum IrInst {
    Const(Str, Int),
    Add(Str, Str, Str),
    Ret(Str),
}
pub enum IrBlock {
    Block(Str, List<IrInst>),
}
tokens IrLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Reg: Str = "%[a-zA-Z_][a-zA-Z0-9_]*",
    Label: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
pub grammar ToyIr: IrLex <-> IrBlock {
    IrBlock {
        "block" Label(name) "{" insts:IrInst* "}" <-> IrBlock::Block(name, insts);
    }
    IrInst {
        Reg(d) "=" "const" Num(n) ";" <-> IrInst::Const(d, n);
        Reg(d) "=" "add" Reg(a) "," Reg(b) ";" <-> IrInst::Add(d, a, b);
        "ret" Reg(v) ";" <-> IrInst::Ret(v);
    }
}
"#;
        let prog = parse_program(src).expect("parse toy_ir grammar");
        let core = check_and_elaborate(&prog).expect("elaborate toy_ir grammar");
        core.grammars[0].clone()
    }

    struct StatementSpanRefProvider {
        refs: Vec<IdeRef>,
    }

    impl IdeSemanticProvider for StatementSpanRefProvider {
        fn capabilities(&self) -> IdeCapabilities {
            IdeCapabilities {
                spec_name: "stmt-span-refs".to_owned(),
                world1_digest: "stmt01".to_owned(),
                has_grammar: true,
                grammar_name: Some("Stmt".to_owned()),
                extensions: vec!["toy".to_owned()],
                has_diag: true,
                has_symbols: false,
                has_refs: true,
                has_hover: false,
                law_count: 0,
                machine_count: 0,
            }
        }

        fn analyze(
            &self,
            _docs: &BTreeMap<String, String>,
            _focus_uri: Option<&str>,
            _cancel: &CancelToken,
        ) -> Result<IdeSemanticOutput, IdeProviderError> {
            Ok(IdeSemanticOutput {
                refs: self.refs.clone(),
                ..IdeSemanticOutput::default()
            })
        }

        fn hover(
            &self,
            _docs: &BTreeMap<String, String>,
            _uri: &str,
            _line: u32,
            _col: u32,
            _cancel: &CancelToken,
        ) -> Result<Option<IdeHover>, IdeProviderError> {
            Ok(None)
        }

        fn eval_query(
            &self,
            _query_name: &str,
            _args: &[serde_json::Value],
            _cancel: &CancelToken,
        ) -> Result<serde_json::Value, IdeProviderError> {
            Err(IdeProviderError::Unsupported("eval_query".to_owned()))
        }
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "one scenario per refused and accepted rename")]
    fn generic_rename_narrows_statement_spans_handles_sigils_and_refuses_unsafe_cases() {
        // 1. Ordinary identifier with statement-level `def_range` / `use_range` (`let x = 1; eval x;`).
        let uri = "file:///prog.toy";
        let src = "let x = 1;\neval x;\n";
        let provider = Arc::new(StatementSpanRefProvider {
            refs: vec![IdeRef {
                use_uri: Some(uri.to_owned()),
                use_range: range_1(2, 1, 2, 8),
                def_uri: Some(uri.to_owned()),
                def_range: range_1(1, 1, 1, 11),
                name: Some("x".to_owned()),
                kind: Some("var".to_owned()),
            }],
        });
        let mut engine = GenericDslEngine::with_providers(
            Some(toy_stmt_grammar()),
            Some(provider),
            None,
        );
        engine.update_document(uri, src.to_owned());

        let edits = engine
            .try_rename_edits(uri, 2, 6, "y")
            .expect("statement-level rename narrows to identifier x");
        let rewritten = apply_edits(src, &edits[uri]);
        assert_eq!(rewritten, "let y = 1;\neval y;\n");

        // Sigil token `%bad` passes generic token syntax check, but fails ToyStmt grammar re-parse -> refused!
        assert!(
            engine.try_rename_edits(uri, 2, 6, "%bad").is_err(),
            "new_name violating ToyStmt grammar must refuse rename via re-parse validation"
        );
        assert!(
            engine.rename_edits(uri, 2, 6, "%bad").is_empty(),
            "non-Result rename_edits must return empty on refusal"
        );
        // Whitespace / empty / invalid token -> refused!
        assert!(engine.try_rename_edits(uri, 2, 6, "").is_err());
        assert!(engine.try_rename_edits(uri, 2, 6, "a b").is_err());
        assert!(engine.try_rename_edits(uri, 2, 6, "a;eval a").is_err());

        // 2. Sigil-prefixed register names (`%b = add %a, %c; ret %b;`) with whole-instruction spans!
        let ir_uri = "file:///prog.tir";
        let ir_src = "block entry {\n  %a = const 1;\n  %b = add %a, %c;\n  ret %b;\n}\n";
        let ir_provider = Arc::new(StatementSpanRefProvider {
            refs: vec![IdeRef {
                use_uri: Some(ir_uri.to_owned()),
                use_range: range_1(4, 3, 4, 10),
                def_uri: Some(ir_uri.to_owned()),
                def_range: range_1(3, 3, 3, 19),
                name: Some("%b".to_owned()),
                kind: Some("reg".to_owned()),
            }],
        });
        let mut ir_engine = GenericDslEngine::with_providers(
            Some(toy_ir_grammar()),
            Some(ir_provider),
            None,
        );
        ir_engine.update_document(ir_uri, ir_src.to_owned());

        let ir_edits = ir_engine
            .try_rename_edits(ir_uri, 4, 7, "%res")
            .expect("sigil register rename narrows cleanly");
        let ir_rewritten = apply_edits(ir_src, &ir_edits[ir_uri]);
        assert_eq!(
            ir_rewritten,
            "block entry {\n  %a = const 1;\n  %res = add %a, %c;\n  ret %res;\n}\n"
        );

        // Renaming `%b` to `res` (missing `%` sigil) fails grammar re-parse -> refused!
        assert!(
            ir_engine.try_rename_edits(ir_uri, 4, 7, "res").is_err(),
            "new_name violating REG token grammar must be refused by re-parse validation"
        );

        // 3. Ambiguous range (`%a` appears TWICE inside `%b = add %a, %a;`) -> refused!
        let amb_uri = "file:///amb.tir";
        let amb_src = "block entry {\n  %a = const 1;\n  %b = add %a, %a;\n  ret %b;\n}\n";
        let amb_provider = Arc::new(StatementSpanRefProvider {
            refs: vec![IdeRef {
                use_uri: Some(amb_uri.to_owned()),
                use_range: range_1(3, 3, 3, 19),
                def_uri: Some(amb_uri.to_owned()),
                def_range: range_1(2, 3, 2, 16),
                name: Some("%a".to_owned()),
                kind: Some("reg".to_owned()),
            }],
        });
        let mut amb_engine = GenericDslEngine::with_providers(
            Some(toy_ir_grammar()),
            Some(amb_provider),
            None,
        );
        amb_engine.update_document(amb_uri, amb_src.to_owned());
        assert!(
            amb_engine.try_rename_edits(amb_uri, 3, 12, "%x").is_err(),
            "ambiguous range containing target name twice must refuse rename"
        );
        assert!(amb_engine.rename_edits(amb_uri, 3, 12, "%x").is_empty());

        // 4. Unopened target document (`def_uri` not open in engine) -> refused!
        let unopened_provider = Arc::new(StatementSpanRefProvider {
            refs: vec![IdeRef {
                use_uri: Some(uri.to_owned()),
                use_range: range_1(2, 1, 2, 8),
                def_uri: Some("file:///not_open.toy".to_owned()),
                def_range: range_1(1, 1, 1, 11),
                name: Some("x".to_owned()),
                kind: Some("var".to_owned()),
            }],
        });
        let mut unopened_engine = GenericDslEngine::with_providers(
            Some(toy_stmt_grammar()),
            Some(unopened_provider),
            None,
        );
        unopened_engine.update_document(uri, src.to_owned());
        assert!(
            unopened_engine.try_rename_edits(uri, 2, 6, "y").is_err(),
            "rename referencing an unopened document must refuse"
        );
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "one scenario per renamed syntax form")]
    fn workspace_engine_rename_edits_handles_shorthand_imports_or_pats_fold_variants_and_refusals() {
        // (a) Field shorthand in struct literals AND struct patterns (`new P { x }` and `P { x }`).
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///shorthand.kayo";
            let src = "\
struct P {
    x: Int,
}

fn roundtrip(p: P) -> P {
    let P { x } = p;
    let q = new P { x };
    let r = new P { x: x };
    match q {
        P { x } => new P { x },
    }
}
";
            engine.update_document(uri, src.to_owned());
            // Rename first `x` (bound by `let P { x } = p;`, used in `new P { x }` and `new P { x: x }`)
            let edits1 = engine
                .rename_edits(uri, 7, 21, "a")
                .expect("field shorthand rename in let + struct lit");
            let rewritten1 = apply_edits(src, &edits1[uri]);
            assert!(
                rewritten1.contains("let P { x: a } = p;"),
                "pattern shorthand must expand to `x: a`: {rewritten1}"
            );
            assert!(
                rewritten1.contains("let q = new P { x: a };"),
                "struct lit shorthand must expand to `x: a`: {rewritten1}"
            );
            assert!(
                rewritten1.contains("let r = new P { x: a };"),
                "explicit `x: x` must rename value only to `x: a`: {rewritten1}"
            );
            assert!(
                parse_program(&rewritten1).is_ok(),
                "rewritten shorthand program must parse: {rewritten1}"
            );

            // Rename inner match arm's `x` (line 10 `P { x } => new P { x }`).
            let edits2 = engine
                .rename_edits(uri, 10, 28, "b")
                .expect("match pattern + lit shorthand rename");
            let rewritten2 = apply_edits(src, &edits2[uri]);
            assert!(
                rewritten2.contains("P { x: b } => new P { x: b },"),
                "match shorthand must expand both binder and literal: {rewritten2}"
            );
            assert!(parse_program(&rewritten2).is_ok());
        }

        // (b) Imports (`import a::{helper};` AND `import helper::{helper};`).
        {
            let ws = TempWorkspace::new("rename_import");
            let a_src = "pub fn helper(x: Int) -> Int {\n    x + 1\n}\n";
            let b_src = "import a::{helper};\n\npub fn caller(y: Int) -> Int {\n    helper(y)\n}\n";
            let a_path = ws.write("a.kayo", a_src);
            let b_path = ws.write("b.kayo", b_src);
            let a_uri = file_uri_from_path(&a_path);
            let b_uri = file_uri_from_path(&b_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&a_uri, a_src.to_owned());
            engine.update_document(&b_uri, b_src.to_owned());

            let edits = engine
                .rename_edits(&a_uri, 1, 9, "bump")
                .expect("cross-file rename updates import");
            let a_new = apply_edits(a_src, &edits[&a_uri]);
            let b_new = apply_edits(b_src, &edits[&b_uri]);
            assert_eq!(a_new, "pub fn bump(x: Int) -> Int {\n    x + 1\n}\n");
            assert_eq!(
                b_new,
                "import a::{bump};\n\npub fn caller(y: Int) -> Int {\n    bump(y)\n}\n"
            );

            // Module name identical to item name (`import helper::{helper};`).
            let m_src = "pub fn helper(x: Int) -> Int {\n    x + 1\n}\n";
            let u_src = "import helper::{helper};\n\npub fn run(y: Int) -> Int {\n    helper(y)\n}\n";
            let m_path = ws.write("helper.kayo", m_src);
            let u_path = ws.write("use_helper.kayo", u_src);
            let m_uri = file_uri_from_path(&m_path);
            let u_uri = file_uri_from_path(&u_path);
            let mut eng2 = WorkspaceEngine::new();
            eng2.update_document(&m_uri, m_src.to_owned());
            eng2.update_document(&u_uri, u_src.to_owned());
            let edits_same = eng2
                .rename_edits(&u_uri, 1, 18, "bump")
                .expect("import with same module & item name");
            let u_new = apply_edits(u_src, &edits_same[&u_uri]);
            assert_eq!(
                u_new,
                "import helper::{bump};\n\npub fn run(y: Int) -> Int {\n    bump(y)\n}\n"
            );
        }

        // (c) Or-patterns (`E::A(x) | E::B(x) => x`).
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///orpat.kayo";
            let src = "\
enum E {
    A(Int),
    B(Int),
}

fn unwrap_e(e: E) -> Int {
    match e {
        E::A(x) | E::B(x) => x,
    }
}
";
            engine.update_document(uri, src.to_owned());
            let edits = engine
                .rename_edits(uri, 8, 30, "v")
                .expect("or-pattern rename updates all branches");
            let rewritten = apply_edits(src, &edits[uri]);
            assert!(
                rewritten.contains("E::A(v) | E::B(v) => v,"),
                "all or-pattern binders and body must rename: {rewritten}"
            );
            assert!(parse_program(&rewritten).is_ok());
        }

        // (d) Fold accumulator (`List::fold(xs, acc, |acc, x| acc + x)`).
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///fold.kayo";
            let src = "\
fn total(xs: List<Int>, acc: Int) -> Int {
    List::fold(xs, acc, |acc, x| acc + x)
}
";
            engine.update_document(uri, src.to_owned());
            // Cursor on inner `acc` inside body (`acc + x` at col 34).
            let inner_edits = engine
                .rename_edits(uri, 2, 34, "sum")
                .expect("rename inner fold accumulator");
            let inner_rewritten = apply_edits(src, &inner_edits[uri]);
            assert!(
                inner_rewritten.contains("List::fold(xs, acc, |sum, x| sum + x)"),
                "inner fold acc rename must NOT touch init arg `acc`: {inner_rewritten}"
            );

            // Cursor on outer `acc` (init arg at col 20).
            let outer_edits = engine
                .rename_edits(uri, 2, 20, "init")
                .expect("rename outer acc parameter");
            let outer_rewritten = apply_edits(src, &outer_edits[uri]);
            assert!(
                outer_rewritten.contains("fn total(xs: List<Int>, init: Int) -> Int {\n    List::fold(xs, init, |acc, x| acc + x)\n}"),
                "outer acc rename must NOT touch inner lambda param `acc`: {outer_rewritten}"
            );
        }

        // (e) Repeated return type (`fn mk() -> (Foo, Foo)`) refuses instead of partial rename!
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///ret_dup.kayo";
            let src = "\
struct Foo {
    a: Int,
}

fn mk() -> (Foo, Foo) {
    (new Foo { a: 1 }, new Foo { a: 2 })
}
";
            engine.update_document(uri, src.to_owned());
            assert!(
                engine.rename_edits(uri, 1, 8, "Bar").is_err(),
                "repeated return type with whole-fn span must strictly refuse rename"
            );
        }

        // (f) Variant named like its payload (`enum Shape { Circle(Circle) }`).
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///variant_payload.kayo";
            let src = "\
struct Circle {
    r: Int,
}

enum Shape {
    Circle(Circle),
}
";
            engine.update_document(uri, src.to_owned());
            let edits = engine
                .rename_edits(uri, 1, 8, "Ball")
                .expect("rename struct Circle without touching variant name Circle");
            let rewritten = apply_edits(src, &edits[uri]);
            assert!(
                rewritten.contains("struct Ball {\n    r: Int,\n}"),
                "struct renamed: {rewritten}"
            );
            assert!(
                rewritten.contains("Circle(Ball),"),
                "variant name must stay `Circle` while payload type becomes `Ball`: {rewritten}"
            );
            assert!(parse_program(&rewritten).is_ok());

            // Ambiguous repeated payload (`Pair(Circle, Circle)`) refuses cleanly!
            let dup_uri = "file:///variant_dup_payload.kayo";
            let dup_src = "\
struct Circle {
    r: Int,
}

enum Shape {
    Pair(Circle, Circle),
}
";
            engine.update_document(dup_uri, dup_src.to_owned());
            assert!(
                engine.rename_edits(dup_uri, 1, 8, "Ball").is_err(),
                "repeated payload type inside tuple variant must refuse"
            );
        }

        // (g) Broken documents (origin file OR open dependent with syntax error) refuse!
        {
            let mut engine = WorkspaceEngine::new();
            let broken_uri = "file:///broken_origin.kayo";
            let broken_src = "\
fn helper(x: Int) -> Int {
    x + 1
}

fn broken() -> Int {
    helper(
}
";
            engine.update_document(broken_uri, broken_src.to_owned());
            assert!(
                engine.rename_edits(broken_uri, 1, 5, "bump").is_err(),
                "broken origin document must refuse rename"
            );

            let ws = TempWorkspace::new("broken_dep");
            let a_src = "pub fn helper(x: Int) -> Int {\n    x + 1\n}\n";
            let b_broken = "import a::{helper};\n\npub fn caller() -> Int {\n    helper(\n}\n";
            let a_path = ws.write("a.kayo", a_src);
            let b_path = ws.write("b.kayo", b_broken);
            let a_uri = file_uri_from_path(&a_path);
            let b_uri = file_uri_from_path(&b_path);
            let mut dep_engine = WorkspaceEngine::new();
            dep_engine.update_document(&a_uri, a_src.to_owned());
            dep_engine.update_document(&b_uri, b_broken.to_owned());
            assert!(
                dep_engine.rename_edits(&a_uri, 1, 9, "bump").is_err(),
                "broken open dependent must refuse cross-file rename"
            );
        }

        // Keyword `new_name` refusal.
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///kw_refusal.kayo";
            let src = "fn helper(x: Int) -> Int {\n    x + 1\n}\n";
            engine.update_document(uri, src.to_owned());
            for kw in ["fn", "let", "struct", "enum", "true", "false", "_", "match", "new"] {
                assert!(
                    engine.rename_edits(uri, 1, 5, kw).is_err(),
                    "keyword `{kw}` must be rejected as rename target"
                );
            }
        }
    }

    #[test]
    fn generic_engine_surfaces_unsupported_hook_error_while_keeping_unconfigured_clean() {
        struct UnsupportedHookProvider {
            unsupported_msg: Option<&'static str>,
        }

        impl IdeSemanticProvider for UnsupportedHookProvider {
            fn capabilities(&self) -> IdeCapabilities {
                IdeCapabilities {
                    spec_name: "hook-sig-test".to_owned(),
                    world1_digest: "hk01".to_owned(),
                    has_grammar: false,
                    grammar_name: None,
                    extensions: vec!["dsl".to_owned()],
                    has_diag: self.unsupported_msg.is_some(),
                    has_symbols: false,
                    has_refs: false,
                    has_hover: false,
                    law_count: 0,
                    machine_count: 0,
                }
            }

            fn analyze(
                &self,
                _docs: &BTreeMap<String, String>,
                _focus_uri: Option<&str>,
                _cancel: &CancelToken,
            ) -> Result<IdeSemanticOutput, IdeProviderError> {
                if let Some(msg) = self.unsupported_msg {
                    return Err(IdeProviderError::Unsupported(msg.to_owned()));
                }
                Ok(IdeSemanticOutput::default())
            }

            fn hover(
                &self,
                _docs: &BTreeMap<String, String>,
                _uri: &str,
                _line: u32,
                _col: u32,
                _cancel: &CancelToken,
            ) -> Result<Option<IdeHover>, IdeProviderError> {
                Ok(None)
            }

            fn eval_query(
                &self,
                _query_name: &str,
                _args: &[serde_json::Value],
                _cancel: &CancelToken,
            ) -> Result<serde_json::Value, IdeProviderError> {
                Err(IdeProviderError::Unsupported("eval_query".to_owned()))
            }
        }

        // Misconfigured hook returning `Unsupported` surfaces as an error diagnostic!
        let mut bad_engine = GenericDslEngine::with_providers(
            None,
            Some(Arc::new(UnsupportedHookProvider {
                unsupported_msg: Some("unsupported parameter signature for IDE hook `bad_diag`"),
            })),
            None,
        );
        let diags = bad_engine.update_document("mem://a.dsl", "hello".to_owned());
        assert!(
            diags.iter().any(|d| d.severity == IdeSeverity::Error
                && d.code.as_deref() == Some("ide-spec-error")
                && d.message.contains("bad_diag")),
            "Unsupported hook signature must surface as error diagnostic: {diags:?}"
        );

        // Unconfigured hook slot returns `Ok(default)` cleanly with zero diagnostics.
        let mut clean_engine = GenericDslEngine::with_providers(
            None,
            Some(Arc::new(UnsupportedHookProvider {
                unsupported_msg: None,
            })),
            None,
        );
        let clean_diags = clean_engine.update_document("mem://b.dsl", "hello".to_owned());
        assert!(clean_diags.is_empty(), "unconfigured hook must remain clean: {clean_diags:?}");
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "one scenario per repaired document shape")]
    fn blanked_source_utf8_preserves_original_columns_and_healthy_slice_maps_cross_doc_repaired_ranges() {
        // 1. Blanked-source UTF-8 column preservation: `λ` (2 UTF-8 bytes, 1 char) in blanked
        // region on the same line before healthy slice `1 + 2` must NOT shift columns!
        let orig_text = "λ! 1 + 2";
        let healthy_start = orig_text.find("1 + 2").expect("slice start");
        let healthy_end = orig_text.len();
        let blanked = build_blanked_healthy_source(
            orig_text,
            &[(healthy_start, healthy_end, "1 + 2".to_owned())],
        )
        .expect("blanked source");
        assert_eq!(blanked, "    1 + 2");

        let doc = GenericDocSnapshot {
            doc_id: 0,
            uri: "mem://utf8.arith".to_owned(),
            text: orig_text.to_owned(),
            text_hash: [0u8; 32],
            line_index: LineIndex::new(orig_text),
            cst: None,
            diagnostics: Vec::new(),
            symbols: Vec::new(),
            refs: Vec::new(),
            interface_digests: BTreeMap::new(),
            code_lenses: Vec::new(),
            inlay_hints: Vec::new(),
            early_cutoff_hit: false,
            repaired_source: None,
            repaired_line_index: None,
            repaired_map: None,
            blanked_healthy_source: Some(blanked.clone()),
            blanked_line_index: Some(LineIndex::new(&blanked)),
            healthy_slices: vec![(healthy_start, healthy_end, "1 + 2".to_owned())],
            tier0_diagnostics: Vec::new(),
            cst_symbols: Vec::new(),
            has_parse_errors: true,
        };

        // In `blanked` (`"    1 + 2"`), `"1 + 2"` is at cols 5..10 (1-based).
        // In `orig_text` (`"λ! 1 + 2"`), `"1 + 2"` is at cols 4..9 (1-based)!
        let mapped = doc.map_semantic_range_to_original(range_1(1, 5, 1, 10));
        assert_eq!(
            mapped,
            range_1(1, 4, 1, 9),
            "multi-byte UTF-8 char in blanked prefix must not shift columns"
        );
        // Hover position mapping in reverse direction: original col 4 (`'1'`) -> blanked col 5!
        assert_eq!(doc.map_original_pos_to_semantic(1, 4), Some((1, 5)));

        // 2. Cross-document repaired ranges in healthy-slice path (`map_cross_doc_ranges_to_original`).
        let mut all_docs = BTreeMap::new();
        all_docs.insert(doc.uri.clone(), doc);
        let mut out = IdeSemanticOutput {
            diagnostics: vec![IdeDiagnostic {
                range: range_1(1, 1, 1, 2),
                severity: IdeSeverity::Warning,
                code: None,
                message: "warn".to_owned(),
                hint: None,
                fix: None,
                related: vec![IdeRelatedInfo {
                    uri: Some("mem://utf8.arith".to_owned()),
                    range: range_1(1, 5, 1, 10),
                    message: "related in other repaired doc".to_owned(),
                }],
            }],
            refs: vec![IdeRef {
                use_uri: Some("mem://slice.arith".to_owned()),
                use_range: range_1(1, 1, 1, 2),
                def_uri: Some("mem://utf8.arith".to_owned()),
                def_range: range_1(1, 5, 1, 10),
                name: Some("x".to_owned()),
                kind: None,
            }],
            ..IdeSemanticOutput::default()
        };
        map_cross_doc_ranges_to_original(&mut out, "mem://slice.arith", &all_docs);
        assert_eq!(out.diagnostics[0].related[0].range, range_1(1, 4, 1, 9));
        assert_eq!(out.refs[0].def_range, range_1(1, 4, 1, 9));
        // Focused doc's own range is untouched by cross-doc mapper.
        assert_eq!(out.refs[0].use_range, range_1(1, 1, 1, 2));

        // 3. Late cancel guard in `publish_snapshot`: a cancelled token is never published and
        // `interface_digests` are cleared.
        let mut engine = GenericDslEngine::new_grammarless();
        let late_cancel = CancelToken::new();
        late_cancel.cancel();
        let mut docs_map = BTreeMap::new();
        let mut d = GenericDocSnapshot {
            doc_id: 0,
            uri: "mem://c.dsl".to_owned(),
            text: "x".to_owned(),
            text_hash: [0u8; 32],
            line_index: LineIndex::new("x"),
            cst: None,
            diagnostics: Vec::new(),
            symbols: Vec::new(),
            refs: Vec::new(),
            interface_digests: BTreeMap::from([("f".to_owned(), "deadbeef".to_owned())]),
            code_lenses: Vec::new(),
            inlay_hints: Vec::new(),
            early_cutoff_hit: true,
            repaired_source: None,
            repaired_line_index: None,
            repaired_map: None,
            blanked_healthy_source: None,
            blanked_line_index: None,
            healthy_slices: Vec::new(),
            tier0_diagnostics: Vec::new(),
            cst_symbols: Vec::new(),
            has_parse_errors: false,
        };
        d.early_cutoff_hit = true;
        docs_map.insert(d.uri.clone(), d);
        engine.publish_snapshot(docs_map, late_cancel);
        let snap = engine.snapshot();
        assert!(
            !snap.cancel.is_cancelled(),
            "published snapshot must never hold a cancelled token"
        );
        assert!(
            snap.interface_digests.is_empty(),
            "late cancel must clear interface_digests to prevent stale early cutoff"
        );
        assert!(!snap.docs["mem://c.dsl"].early_cutoff_hit);
    }

    #[test]
    fn native_rename_refuses_non_cursor_token_machine_tape_and_law_group() {
        // 1. Native: cursor on `b` in `helper(p.b)` refuses (must NOT rename `helper`).
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///cursor_contain.kayo";
            let src = "struct P { b: Int }\nfn helper(x: Int) -> Int { x + 1 }\nfn caller(p: P) -> Int { helper(p.b) }\n";
            engine.update_document(uri, src.to_owned());
            let col_b = u32::try_from(
                src.lines()
                    .nth(2)
                    .expect("line 3")
                    .find("p.b")
                    .expect("p.b")
                    + 3,
            )
            .expect("col");
            assert!(
                engine.rename_edits(uri, 3, col_b, "width").is_err(),
                "renaming with cursor on `b` in `helper(p.b)` must refuse instead of renaming `helper`"
            );
            let col_helper = u32::try_from(
                src.lines()
                    .nth(2)
                    .expect("line 3")
                    .find("helper")
                    .expect("helper")
                    + 1,
            )
            .expect("col");
            let ok = engine
                .rename_edits(uri, 3, col_helper, "renamed_helper")
                .expect("renaming directly on `helper` succeeds");
            assert_eq!(ok[uri].len(), 2);
        }

        // 2. Native: renaming a machine tape field refuses cleanly.
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///machine_tape.kayo";
            let src = "machine Counter {\n    tapes { n: Int, limit: Int }\n    rule step { n: v => v + 1, } where { requires v < limit; }\n}\ntest t { let r = Counter::run({ n: 0, limit: 3 }); r.last.tapes.limit == 3 }\n";
            engine.update_document(uri, src.to_owned());
            let col_limit_req = u32::try_from(
                src.lines()
                    .nth(2)
                    .expect("line 3")
                    .find("limit")
                    .expect("limit")
                    + 1,
            )
            .expect("col");
            assert!(
                engine.rename_edits(uri, 3, col_limit_req, "max").is_err(),
                "renaming a machine tape from a requires clause must refuse cleanly"
            );
        }

        // 3. Native: renaming a `law_group` refuses cleanly.
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///law_group_rename.kayo";
            let src = "fn inc(x: Int) -> Int { x + 1 }\nlaw_group arith@\"1.0.0\" {\n    law inc_gt: forall x: Int. inc(x) > x;\n}\nlaw uses: forall x: Int. inc(x) >= x using arith@\"1.0.0\";\n";
            engine.update_document(uri, src.to_owned());
            let col_arith = u32::try_from(
                src.lines()
                    .nth(1)
                    .expect("line 2")
                    .find("arith")
                    .expect("arith")
                    + 1,
            )
            .expect("col");
            assert!(
                engine.rename_edits(uri, 2, col_arith, "math").is_err(),
                "renaming a law_group must refuse cleanly"
            );
        }
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "one scenario per cursor position")]
    fn generic_rename_prefers_cursor_token_and_refuses_keyword() {
        struct ToyIrLikeProvider;

        impl IdeSemanticProvider for ToyIrLikeProvider {
            fn capabilities(&self) -> IdeCapabilities {
                IdeCapabilities {
                    spec_name: "toy-ir-like".to_owned(),
                    world1_digest: "tir1".to_owned(),
                    has_grammar: false,
                    grammar_name: None,
                    extensions: vec!["tir".to_owned()],
                    has_diag: false,
                    has_symbols: true,
                    has_refs: true,
                    has_hover: false,
                    law_count: 0,
                    machine_count: 0,
                }
            }

            fn analyze(
                &self,
                docs: &BTreeMap<String, String>,
                _focus_uri: Option<&str>,
                _cancel: &CancelToken,
            ) -> Result<IdeSemanticOutput, IdeProviderError> {
                let uri = docs.keys().next().cloned().unwrap_or_default();
                let def_a = range_1(2, 3, 2, 16);
                let def_b = range_1(3, 3, 3, 16);
                let def_c = range_1(4, 3, 4, 19);
                let use_ret = range_1(5, 3, 5, 10);
                let sym = |name: &str, range: IdeRange| IdeSymbol {
                    name: name.to_owned(),
                    kind: "register".to_owned(),
                    range,
                    selection_range: range,
                };
                let r = |use_range: IdeRange, def_range: IdeRange, name: &str| IdeRef {
                    use_uri: Some(uri.clone()),
                    use_range,
                    def_uri: Some(uri.clone()),
                    def_range,
                    name: Some(name.to_owned()),
                    kind: Some("register".to_owned()),
                };
                Ok(IdeSemanticOutput {
                    symbols: vec![sym("%a", def_a), sym("%b", def_b), sym("%c", def_c)],
                    refs: vec![
                        r(def_c, def_a, "%a"),
                        r(def_c, def_b, "%b"),
                        r(use_ret, def_c, "%c"),
                    ],
                    ..IdeSemanticOutput::default()
                })
            }

            fn hover(
                &self,
                _docs: &BTreeMap<String, String>,
                _uri: &str,
                _line: u32,
                _col: u32,
                _cancel: &CancelToken,
            ) -> Result<Option<IdeHover>, IdeProviderError> {
                Ok(None)
            }

            fn eval_query(
                &self,
                _query_name: &str,
                _args: &[serde_json::Value],
                _cancel: &CancelToken,
            ) -> Result<serde_json::Value, IdeProviderError> {
                Err(IdeProviderError::Unsupported("eval_query".to_owned()))
            }
        }

        let mut engine =
            GenericDslEngine::with_providers(None, Some(Arc::new(ToyIrLikeProvider)), None);
        let uri = "mem://ir.tir";
        let src = "block entry {\n  %a = const 1;\n  %b = const 2;\n  %c = add %a, %b;\n  ret %c;\n}\n";
        engine.update_document(uri, src.to_owned());

        let apply_edits = |edits: &[(IdeRange, String)]| {
            let mut out = src.to_owned();
            let idx = LineIndex::new(src);
            for (r, rep) in edits.iter().rev() {
                let s = idx.offset(src, r.start_line, r.start_col).expect("start");
                let e = idx.offset(src, r.end_line, r.end_col).expect("end");
                out.replace_range(s..e, rep);
            }
            out
        };

        let add_line = src.lines().nth(3).expect("add line");
        let col_b = u32::try_from(add_line.find("%b").expect("%b") + 1).expect("col");
        let edits_b = engine
            .try_rename_edits(uri, 4, col_b, "%y")
            .expect("renaming %b on add line succeeds");
        assert_eq!(
            apply_edits(&edits_b[uri]),
            "block entry {\n  %a = const 1;\n  %y = const 2;\n  %c = add %a, %y;\n  ret %c;\n}\n"
        );

        let col_c = u32::try_from(add_line.find("%c").expect("%c") + 1).expect("col");
        let edits_c = engine
            .try_rename_edits(uri, 4, col_c, "%sum")
            .expect("renaming %c at its definition on add line succeeds");
        assert_eq!(
            apply_edits(&edits_c[uri]),
            "block entry {\n  %a = const 1;\n  %b = const 2;\n  %sum = add %a, %b;\n  ret %sum;\n}\n"
        );

        assert!(
            engine.try_rename_edits(uri, 5, 4, "%z").is_err(),
            "renaming with cursor on `ret` keyword must refuse"
        );
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "covers capture, shadowing, duplicate, generated-name, and closed-file rename checks")]
    fn workspace_engine_rename_edits_refuses_capture_shadowing_and_collisions() {
        // Bug A: match-pattern capture (`fn f(x: U8, b: U8) -> U8 { match b { a => x } }`)
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///bug_a_match.kayo";
            let src = "fn f(x: U8, b: U8) -> U8 { match b { a => x } }\n";
            engine.update_document(uri, src.to_owned());

            let col_x_param = u32::try_from(src.find("x: U8").expect("x param") + 1).expect("col");
            let col_x_use = u32::try_from(src.rfind('x').expect("x use") + 1).expect("col");
            let col_a_pat = u32::try_from(src.find("a =>").expect("a pat") + 1).expect("col");

            assert!(
                engine.rename_edits(uri, 1, col_x_param, "a").is_err(),
                "renaming `x` -> `a` from param must refuse match-pattern capture"
            );
            assert!(
                engine.rename_edits(uri, 1, col_x_use, "a").is_err(),
                "renaming `x` -> `a` from use must refuse match-pattern capture"
            );
            assert!(
                engine.rename_edits(uri, 1, col_a_pat, "x").is_err(),
                "renaming match binder `a` -> `x` must refuse capturing outer `x`"
            );

            let ok = engine
                .rename_edits(uri, 1, col_x_use, "z")
                .expect("non-capturing rename `x` -> `z` succeeds");
            assert_eq!(
                apply_edits(src, &ok[uri]),
                "fn f(z: U8, b: U8) -> U8 { match b { a => z } }\n"
            );
        }

        // Local capture variants: `let`, unused params, unused tuple binders, fold lambda, shorthand.
        {
            let mut engine = WorkspaceEngine::new();

            let let_uri = "file:///bug_a_let.kayo";
            let let_src = "fn f(x: U8) -> U8 {\n    let a = 1;\n    x + a\n}\n";
            engine.update_document(let_uri, let_src.to_owned());
            assert!(
                engine.rename_edits(let_uri, 1, 6, "a").is_err(),
                "renaming param `x` -> `a` must refuse capture by `let a`"
            );
            assert!(
                engine.rename_edits(let_uri, 2, 9, "x").is_err(),
                "renaming `let a` -> `x` must refuse capturing param `x`"
            );

            let unused_uri = "file:///bug_a_unused_params.kayo";
            let unused_src = "fn f(x: U8, y: U8) -> U8 { 1 }\n";
            engine.update_document(unused_uri, unused_src.to_owned());
            assert!(
                engine.rename_edits(unused_uri, 1, 6, "y").is_err(),
                "renaming unused param `x` -> `y` must refuse duplicate param"
            );

            let pat_uri = "file:///bug_a_unused_pat.kayo";
            let pat_src = "fn f(p: (U8, U8)) -> U8 { let (x, y) = p; 1 }\n";
            engine.update_document(pat_uri, pat_src.to_owned());
            let col_x = u32::try_from(pat_src.find("(x,").expect("x") + 2).expect("col");
            assert!(
                engine.rename_edits(pat_uri, 1, col_x, "y").is_err(),
                "renaming unused tuple binder `x` -> `y` must refuse duplicate pattern binder"
            );

            let fold_uri = "file:///bug_a_fold.kayo";
            let fold_src = "fn total(xs: List<Int>, y: Int) -> Int {\n    List::fold(xs, 0, |acc, x| acc + x + y)\n}\n";
            engine.update_document(fold_uri, fold_src.to_owned());
            let col_y = u32::try_from(
                fold_src.lines().nth(1).expect("line 2").rfind('y').expect("y") + 1,
            )
            .expect("col");
            let col_x = u32::try_from(
                fold_src.lines().nth(1).expect("line 2").find("|acc, x|").expect("x") + 7,
            )
            .expect("col");
            assert!(
                engine.rename_edits(fold_uri, 2, col_y, "x").is_err(),
                "renaming outer `y` -> `x` must refuse capture by fold lambda param `x`"
            );
            assert!(
                engine.rename_edits(fold_uri, 2, col_x, "y").is_err(),
                "renaming fold param `x` -> `y` must refuse capturing outer `y`"
            );

            let sh_uri = "file:///bug_a_shorthand.kayo";
            let sh_src = "struct P { x: Int, y: Int }\nfn f(p: P, y: Int) -> Int {\n    let P { x } = p;\n    x + y\n}\n";
            engine.update_document(sh_uri, sh_src.to_owned());
            assert!(
                engine.rename_edits(sh_uri, 4, 5, "y").is_err(),
                "renaming shorthand `x` -> `y` must refuse capturing param `y`"
            );
            assert!(
                engine.rename_edits(sh_uri, 4, 9, "x").is_err(),
                "renaming param `y` -> `x` must refuse capture by shorthand `let P {{ x }}`"
            );
        }

        // Bug B: param/local shadowing top-level function / pipe / const.
        {
            let mut engine = WorkspaceEngine::new();

            let call_uri = "file:///bug_b_param.kayo";
            let call_src = "fn f(x: U8) -> U8 { x }\nfn g(h: U8) -> U8 { f(h) }\n";
            engine.update_document(call_uri, call_src.to_owned());
            assert!(
                engine.rename_edits(call_uri, 1, 4, "h").is_err(),
                "renaming `fn f` -> `h` must refuse when caller has param `h` producing `h(h)`"
            );

            let let_call_uri = "file:///bug_b_let.kayo";
            let let_call_src = "fn f(x: U8) -> U8 { x }\nfn g(x: U8) -> U8 { let h = x; f(h) }\n";
            engine.update_document(let_call_uri, let_call_src.to_owned());
            assert!(
                engine.rename_edits(let_call_uri, 1, 4, "h").is_err(),
                "renaming `fn f` -> `h` must refuse when local `let h` is in scope at `f(h)`"
            );

            let pipe_uri = "file:///bug_b_pipe.kayo";
            let pipe_src = "fn f(x: U8) -> U8 { x }\nfn g(h: U8) -> U8 { h |> f }\n";
            engine.update_document(pipe_uri, pipe_src.to_owned());
            assert!(
                engine.rename_edits(pipe_uri, 1, 4, "h").is_err(),
                "renaming `fn f` -> `h` must refuse when piped `h |> f` has param `h` in scope"
            );

            let rev_uri = "file:///bug_b_reverse.kayo";
            let rev_src = "fn h(x: U8) -> U8 { x }\nfn g(a: U8) -> U8 { h(a) }\n";
            engine.update_document(rev_uri, rev_src.to_owned());
            assert!(
                engine.rename_edits(rev_uri, 2, 6, "h").is_err(),
                "renaming param `a` -> `h` must refuse shadowing call `h(a)`"
            );

            let const_uri = "file:///bug_b_const.kayo";
            let const_src = "const C: U8 = 1;\nfn g(h: U8) -> U8 { C + h }\n";
            engine.update_document(const_uri, const_src.to_owned());
            assert!(
                engine.rename_edits(const_uri, 1, 7, "h").is_err(),
                "renaming `const C` -> `h` must refuse capture by param `h`"
            );
            assert!(
                engine.rename_edits(const_uri, 2, 6, "C").is_err(),
                "renaming param `h` -> `C` must refuse capturing `const C`"
            );
        }

        // Bug C: duplicate declarations, cross-namespace collisions, and reserved names.
        {
            let mut engine = WorkspaceEngine::new();

            let dup_uri = "file:///bug_c_dup.kayo";
            let dup_src = "fn f(x: U8) -> U8 { x }\nfn g(x: U8) -> U8 { x }\n";
            engine.update_document(dup_uri, dup_src.to_owned());
            assert!(
                engine.rename_edits(dup_uri, 1, 4, "g").is_err(),
                "renaming `fn f` -> `g` onto existing `fn g` must refuse"
            );
            assert!(
                engine.rename_edits(dup_uri, 1, 4, "span_of").is_err(),
                "renaming `fn f` -> reserved `span_of` must refuse"
            );
            assert!(
                engine.rename_edits(dup_uri, 1, 4, "undef").is_err(),
                "renaming `fn f` -> reserved `undef` must refuse"
            );

            let cross_ns_uri = "file:///bug_c_cross_ns.kayo";
            let cross_ns_src = "struct S { a: Int }\nenum E { A }\nfn f(x: U8) -> U8 { x }\nquery q(x: U8) -> U8 { x }\n";
            engine.update_document(cross_ns_uri, cross_ns_src.to_owned());
            assert!(
                engine.rename_edits(cross_ns_uri, 1, 8, "E").is_err(),
                "renaming `struct S` -> `E` onto existing `enum E` must refuse"
            );
            assert!(
                engine.rename_edits(cross_ns_uri, 1, 8, "Nat").is_err(),
                "renaming `struct S` -> reserved `Nat` must refuse"
            );
            assert!(
                engine.rename_edits(cross_ns_uri, 3, 4, "q").is_err(),
                "renaming `fn f` -> `q` onto existing `query q` must refuse"
            );
        }

        // Generated-name collisions (`grammar` `_parse_str` and `mapping` `_encode`).
        {
            let mut engine = WorkspaceEngine::new();

            let gram_uri = "file:///bug_gen_grammar.kayo";
            let gram_src = "\
enum Atom { Num(Int) }
grammar G : Str <-> Atom {
    token NUM: Int = \"[0-9]+\";
    NUM(n) <-> Atom::Num(n);
}
fn f(s: Str) -> Int { 1 }
const c: Int = 1;
fn H_parse_str(s: Str) -> Int { 2 }
";
            engine.update_document(gram_uri, gram_src.to_owned());
            assert!(
                engine.rename_edits(gram_uri, 6, 4, "G_parse_str").is_err(),
                "renaming `fn f` -> `G_parse_str` must refuse generated-name collision"
            );
            assert!(
                engine.rename_edits(gram_uri, 7, 7, "G_parse_str").is_err(),
                "renaming `const c` -> `G_parse_str` must refuse generated-name collision"
            );
            assert!(
                engine.rename_edits(gram_uri, 2, 9, "H").is_err(),
                "renaming `grammar G` -> `H` must refuse collision with `fn H_parse_str`"
            );

            let map_uri = "file:///bug_gen_mapping.kayo";
            let map_src = "\
mapping M : U8 <-> U8 {
    0 <-> 1,
}
fn f(x: U8) -> U8 { x }
";
            engine.update_document(map_uri, map_src.to_owned());
            assert!(
                engine.rename_edits(map_uri, 4, 4, "M_encode").is_err(),
                "renaming `fn f` -> `M_encode` must refuse mapping generated-name collision"
            );
        }
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "tests cross-file collisions, closed disk importers, and valid renames")]
    fn workspace_engine_rename_edits_cross_file_validation_and_valid_cases() {
        // 1. Cross-file collision: renaming `a::f` -> `g` when `b.kayo` imports `a::{f}` and defines `fn g`.
        {
            let ws = TempWorkspace::new("rename_xfile_collision");
            let a_src = "pub fn f(x: Int) -> Int {\n    x + 1\n}\n";
            let b_src = "import a::{f};\n\nfn g(x: Int) -> Int {\n    x + 2\n}\n\npub fn main(x: Int) -> Int {\n    f(x) + g(x)\n}\n";
            let a_path = ws.write("a.kayo", a_src);
            let b_path = ws.write("b.kayo", b_src);
            let a_uri = file_uri_from_path(&a_path);
            let b_uri = file_uri_from_path(&b_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&a_uri, a_src.to_owned());
            engine.update_document(&b_uri, b_src.to_owned());

            assert!(
                engine.rename_edits(&a_uri, 1, 8, "g").is_err(),
                "cross-file rename `a::f` -> `g` must refuse collision with `b::g`"
            );
            assert!(
                engine.rename_edits(&b_uri, 3, 4, "f").is_err(),
                "renaming `b::g` -> `f` must refuse collision with imported `a::f`"
            );

            // Non-colliding cross-file rename succeeds cleanly.
            let ok = engine
                .rename_edits(&a_uri, 1, 8, "inc")
                .expect("non-colliding cross-file rename succeeds");
            assert_eq!(apply_edits(a_src, &ok[&a_uri]), "pub fn inc(x: Int) -> Int {\n    x + 1\n}\n");
            assert_eq!(
                apply_edits(b_src, &ok[&b_uri]),
                "import a::{inc};\n\nfn g(x: Int) -> Int {\n    x + 2\n}\n\npub fn main(x: Int) -> Int {\n    inc(x) + g(x)\n}\n"
            );
        }

        // 2. Cross-file param shadowing: `b.kayo` has `fn caller(h: Int) -> Int { f(h) }`.
        {
            let ws = TempWorkspace::new("rename_xfile_shadow");
            let a_src = "pub fn f(x: Int) -> Int {\n    x + 1\n}\n";
            let b_src = "import a::{f};\n\npub fn caller(h: Int) -> Int {\n    f(h)\n}\n";
            let a_path = ws.write("a.kayo", a_src);
            let b_path = ws.write("b.kayo", b_src);
            let a_uri = file_uri_from_path(&a_path);
            let b_uri = file_uri_from_path(&b_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&a_uri, a_src.to_owned());
            engine.update_document(&b_uri, b_src.to_owned());

            assert!(
                engine.rename_edits(&a_uri, 1, 8, "h").is_err(),
                "cross-file rename `a::f` -> `h` must refuse param shadowing in `b.kayo`"
            );
        }

        // 3. Closed on-disk file importing renamed public symbol must refuse; unrelated closed file succeeds.
        {
            let ws = TempWorkspace::new("rename_closed_importer");
            let a_src = "pub fn helper(x: Int) -> Int {\n    x + 1\n}\n\npub fn other(x: Int) -> Int {\n    x + 2\n}\n\nfn priv_fn(x: Int) -> Int {\n    x + 3\n}\n";
            let b_src = "import a::{helper};\n\npub fn caller(y: Int) -> Int {\n    helper(y)\n}\n";
            let a_path = ws.write("a.kayo", a_src);
            let _b_path = ws.write("b.kayo", b_src);
            let a_uri = file_uri_from_path(&a_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&a_uri, a_src.to_owned());

            assert!(
                engine.rename_edits(&a_uri, 1, 9, "bump").is_err(),
                "renaming `pub fn helper` must refuse while closed `b.kayo` on disk imports it"
            );

            let ok_other = engine
                .rename_edits(&a_uri, 5, 9, "other2")
                .expect("renaming `pub fn other` not imported by closed `b.kayo` succeeds");
            assert!(apply_edits(a_src, &ok_other[&a_uri]).contains("pub fn other2("));

            let ok_priv = engine
                .rename_edits(&a_uri, 9, 5, "priv2")
                .expect("renaming private `fn priv_fn` succeeds even with closed sibling files");
            assert!(apply_edits(a_src, &ok_priv[&a_uri]).contains("fn priv2("));
        }

        // 4. Valid non-capturing shorthand struct field + local + top-level renames succeed cleanly.
        {
            let mut engine = WorkspaceEngine::new();
            let uri = "file:///valid_shorthand_and_top.kayo";
            let src = "\
struct P {
    x: Int,
}

fn make(p: P) -> P {
    let P { x } = p;
    new P { x }
}
";
            engine.update_document(uri, src.to_owned());

            let sh_edits = engine
                .rename_edits(uri, 7, 13, "y")
                .expect("valid shorthand rename `x` -> `x: y` succeeds");
            let sh_out = apply_edits(src, &sh_edits[uri]);
            assert!(sh_out.contains("let P { x: y } = p;"), "pattern expanded: {sh_out}");
            assert!(sh_out.contains("new P { x: y }"), "literal expanded: {sh_out}");

            let fn_edits = engine
                .rename_edits(uri, 5, 4, "build")
                .expect("valid top-level fn rename succeeds");
            assert!(apply_edits(src, &fn_edits[uri]).contains("fn build(p: P) -> P"));
        }

        // 5. Non-colliding cross-file rename where another open file has a same-named fn WITHOUT importing it.
        {
            let ws = TempWorkspace::new("rename_xfile_non_importing");
            let a_src = "pub fn f(x: Int) -> Int {\n    x + 1\n}\n\npub fn other(x: Int) -> Int {\n    f(x)\n}\n";
            let b_src = "import a::{other};\n\nfn g(x: Int) -> Int {\n    other(x)\n}\n";
            let a_path = ws.write("a.kayo", a_src);
            let b_path = ws.write("b.kayo", b_src);
            let a_uri = file_uri_from_path(&a_path);
            let b_uri = file_uri_from_path(&b_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&a_uri, a_src.to_owned());
            engine.update_document(&b_uri, b_src.to_owned());

            let ok = engine
                .rename_edits(&a_uri, 1, 8, "g")
                .expect("renaming `a::f` -> `g` succeeds when `b.kayo` does not import `a::f`");
            assert_eq!(
                apply_edits(a_src, &ok[&a_uri]),
                "pub fn g(x: Int) -> Int {\n    x + 1\n}\n\npub fn other(x: Int) -> Int {\n    g(x)\n}\n"
            );
            assert!(!ok.contains_key(&b_uri));
        }
    }

    #[test]
    fn rename_updates_crate_imports_in_both_directions_and_auto_selects_tool_mode() {
        let ws = TempWorkspace::new("ide_m4_m3_tool_rename");
        ws.write(
            "dev-kit/kayo.toml",
            "[package]\nname = \"dev-kit\"\nversion = \"0.1.0\"\nentry = \"src/kit.kayo\"\n",
        );
        ws.write("dev-kit/src/kit.kayo", "pub fn bonus() -> U64 { 5 }\n");
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\ndev-kit = { path = \"../dev-kit\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        );
        let lib_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
        let main_src = "import lib::{f};\npub fn m(x: U64) -> U64 { f(x) }\n";
        let ide_src = "import crate::lib::{f};\nimport dev_kit::kit::{bonus};\npub fn run(x: U64) -> U64 {\n    f(x) + bonus()\n}\n";
        let lib_path = ws.write("app/src/lib.kayo", lib_src);
        let main_path = ws.write("app/src/main.kayo", main_src);
        let ide_path = ws.write("app/tools/ide.kayo", ide_src);

        let lib_uri = file_uri_from_path(&lib_path);
        let main_uri = file_uri_from_path(&main_path);
        let ide_uri = file_uri_from_path(&ide_path);

        let mut engine = WorkspaceEngine::new();
        engine.update_document(&lib_uri, lib_src.to_owned());
        engine.update_document(&main_uri, main_src.to_owned());
        let ide_snap = engine.update_document(&ide_uri, ide_src.to_owned());
        assert!(
            ide_snap.diagnostics.is_empty(),
            "opening a [tools] entry importing a dev-dependency must succeed without dev-dep-in-world1: {:?}",
            ide_snap.diagnostics
        );
        assert_eq!(
            ide_snap.link.module_files.get("lib"),
            Some(&canonical_or_raw(&lib_path)),
            "crate::lib must map to real src/lib.kayo path"
        );

        // Direction 1: rename from src/lib.kayo updates lib, main, AND tools/ide.kayo
        let edits_from_lib = engine
            .rename_edits(&lib_uri, 1, 8, "h")
            .expect("rename from src/lib.kayo must succeed");
        assert!(edits_from_lib.contains_key(&lib_uri));
        assert!(edits_from_lib.contains_key(&main_uri));
        assert!(
            edits_from_lib.contains_key(&ide_uri),
            "rename from src/lib.kayo must also update open tools/ide.kayo importing crate::lib: {edits_from_lib:?}"
        );
        assert!(apply_edits(ide_src, &edits_from_lib[&ide_uri]).contains("import crate::lib::{h};"));
        assert!(apply_edits(ide_src, &edits_from_lib[&ide_uri]).contains("h(x) + bonus()"));

        // Direction 2: rename from tools/ide.kayo (on `f` at line 4, col 5) also succeeds!
        let edits_from_ide = engine
            .rename_edits(&ide_uri, 4, 5, "h")
            .expect("rename from tools/ide.kayo must find src/lib.kayo and succeed");
        assert!(edits_from_ide.contains_key(&lib_uri));
        assert!(edits_from_ide.contains_key(&ide_uri));
    }

    #[test]
    fn closed_importer_checks_catch_crate_entry_facade_subdir_and_truncation() {
        // Case 1 & 3: `WorkspaceEngine::new()` (no confined_root!) + closed `tools/ide.kayo`
        // using `import crate::{f}` (bare entry import).
        {
            let ws = TempWorkspace::new("ide_m5_entry_import");
            ws.write(
                "app/kayo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [tools]\nide = \"tools/ide.kayo\"\n",
            );
            let main_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
            let main_path = ws.write("app/src/main.kayo", main_src);
            ws.write(
                "app/tools/ide.kayo",
                "import crate::{f};\npub fn run(x: U64) -> U64 { f(x) }\n",
            );
            let main_uri = file_uri_from_path(&main_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&main_uri, main_src.to_owned());
            let err = engine
                .rename_edits(&main_uri, 1, 8, "h")
                .expect_err("closed tools/ide.kayo with `import crate::{f}` must block rename");
            assert!(err.contains("unopened file"), "unexpected error: {err}");
        }

        // Case 2: Open facade `tools/facade.kayo` with `pub import crate::main::{f}` + closed
        // `tools/user.kayo` importing `facade::{f}`.
        {
            let ws = TempWorkspace::new("ide_m5_open_facade");
            ws.write(
                "app/kayo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n",
            );
            let main_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
            let facade_src = "pub import crate::main::{f};\n";
            let main_path = ws.write("app/src/main.kayo", main_src);
            let facade_path = ws.write("app/tools/facade.kayo", facade_src);
            ws.write(
                "app/tools/user.kayo",
                "import facade::{f};\npub fn use_it(x: U64) -> U64 { f(x) }\n",
            );
            let main_uri = file_uri_from_path(&main_path);
            let facade_uri = file_uri_from_path(&facade_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&main_uri, main_src.to_owned());
            engine.update_document(&facade_uri, facade_src.to_owned());
            let err = engine
                .rename_edits(&main_uri, 1, 8, "h")
                .expect_err("closed importer of open `pub import crate::main::{f}` facade must block rename");
            assert!(err.contains("unopened file"), "unexpected error: {err}");
        }

        // Case 3b: Closed `tools/ide.kayo` with `import crate::main::{f}` under plain `WorkspaceEngine::new()`.
        {
            let ws = TempWorkspace::new("ide_m5_subdir_no_confined_root");
            ws.write(
                "app/kayo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n",
            );
            let main_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
            let main_path = ws.write("app/src/main.kayo", main_src);
            ws.write(
                "app/tools/ide.kayo",
                "import crate::main::{f};\npub fn run(x: U64) -> U64 { f(x) }\n",
            );
            let main_uri = file_uri_from_path(&main_path);

            let mut engine = WorkspaceEngine::new();
            engine.update_document(&main_uri, main_src.to_owned());
            let err = engine
                .rename_edits(&main_uri, 1, 8, "h")
                .expect_err("plain WorkspaceEngine::new() must scan enclosing manifest root and catch tools/ide.kayo");
            assert!(err.contains("unopened file"), "unexpected error: {err}");
        }

        // Case 4: Scan truncation refuses rename instead of returning a partial list silently.
        {
            let ws = TempWorkspace::new("ide_m5_scan_truncation");
            ws.write(
                "app/kayo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n",
            );
            let main_path = ws.write("app/src/main.kayo", "pub fn f(x: U64) -> U64 { x }\n");
            ws.write("app/src/a.kayo", "pub fn a() -> U64 { 1 }\n");
            ws.write("app/src/b.kayo", "pub fn b() -> U64 { 2 }\n");
            let engine = WorkspaceEngine::new();
            let err = engine
                .collect_closed_kayo_candidates_with_limit(&main_path, "f", 2)
                .expect_err("exceeding max_scan must refuse instead of silently truncating");
            assert!(err.contains("exceeded 2"), "unexpected error: {err}");
            assert_eq!(
                engine
                    .collect_closed_kayo_candidates_with_limit(&main_path, "f", 3)
                    .expect("exact limit succeeds")
                    .len(),
                3
            );
        }

        // Case 5 (R2A-M6): Workspace roots scan catches closed sibling package importers.
        {
            let ws = TempWorkspace::new("ide_r2a_m6_workspace_roots_sibling");
            ws.write(
                "lib/kayo.toml",
                "[package]\nname = \"lib\"\nversion = \"0.1.0\"\nentry = \"m.kayo\"\n",
            );
            let lib_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
            let lib_path = ws.write("lib/m.kayo", lib_src);
            ws.write(
                "app/kayo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[dependencies]\nlib = { path = \"../lib\" }\n",
            );
            ws.write(
                "app/main.kayo",
                "import lib::m::{f};\npub fn run(x: U64) -> U64 { f(x) }\n",
            );
            let lib_uri = file_uri_from_path(&lib_path);

            let mut engine = WorkspaceEngine::new();
            engine.set_workspace_roots(vec![ws.0.clone()]);
            engine.update_document(&lib_uri, lib_src.to_owned());
            let err = engine
                .rename_edits(&lib_uri, 1, 8, "f2")
                .expect_err("closed sibling package app importing lib::m::{f} must block rename");
            assert!(
                err.contains("unopened file") && err.contains("app"),
                "unexpected error: {err}"
            );
        }

        // Case 6 (R3-M3): Workspace roots must not suppress scanning packages or files nested
        // under skipped directories (.claude, target, node_modules).
        for (label, rel_dir) in [
            ("dot_dir_pkg", ".claude/worktrees/feat/lib"),
            ("target_pkg", "target/pkg/lib"),
        ] {
            let ws = TempWorkspace::new(&format!("ide_r3_m3_{label}"));
            ws.write(
                &format!("{rel_dir}/kayo.toml"),
                "[package]\nname = \"nested\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
            );
            let lib_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
            let lib_path = ws.write(&format!("{rel_dir}/m.kayo"), lib_src);
            ws.write(
                &format!("{rel_dir}/main.kayo"),
                "import m::{f};\npub fn run(x: U64) -> U64 { f(x) }\n",
            );
            let lib_uri = file_uri_from_path(&lib_path);

            let mut engine = WorkspaceEngine::new();
            engine.set_workspace_roots(vec![ws.0.clone()]);
            engine.update_document(&lib_uri, lib_src.to_owned());
            let err = engine
                .rename_edits(&lib_uri, 1, 8, "f2")
                .expect_err(&format!(
                    "closed importer in {rel_dir} must block rename even with workspace root set"
                ));
            assert!(
                err.contains("unopened file") && err.contains("main.kayo"),
                "{label}: unexpected error: {err}"
            );
        }

        // Standalone files (no nested kayo.toml) inside a skipped directory under workspace root
        // must also fall back to scanning their own directory.
        {
            let ws = TempWorkspace::new("ide_r3_m3_dot_dir_standalone");
            let lib_src = "pub fn f(x: U64) -> U64 {\n    x + 1\n}\n";
            let lib_path = ws.write(".claude/worktrees/feat/lib/m.kayo", lib_src);
            ws.write(
                ".claude/worktrees/feat/lib/user.kayo",
                "import m::{f};\npub fn run(x: U64) -> U64 { f(x) }\n",
            );
            let lib_uri = file_uri_from_path(&lib_path);

            let mut engine = WorkspaceEngine::new();
            engine.set_workspace_roots(vec![ws.0.clone()]);
            engine.update_document(&lib_uri, lib_src.to_owned());
            let err = engine
                .rename_edits(&lib_uri, 1, 8, "f2")
                .expect_err("standalone closed importer in .claude/ must block rename");
            assert!(
                err.contains("unopened file") && err.contains("user.kayo"),
                "unexpected error: {err}"
            );
        }
    }
}
