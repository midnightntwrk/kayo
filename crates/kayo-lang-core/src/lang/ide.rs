#![forbid(unsafe_code)]
//! Shared incremental semantic & IDE engine for `kayo lsp` and `kayo inspect` (human + AI agents).
//!
//! Built directly on top of Layer 0's unified lossless Green/Red CST ([`parse_cst`] and
//! [`parse_grammar_cst_resilient`]) and `DefDigest { interface, semantic, transitive }` early
//! cutoff ([`CoreDigestTable`] + [`reverse_cone`]) — zero `salsa` dependency and `wasm32`-clean.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use kayo_cas_core::ArtifactCache;
use serde::{Deserialize, Serialize};

use crate::lang::ast::{Program, TopItem};
use crate::lang::check::check_and_elaborate;
use crate::lang::core_hash::CoreDigestTable;
use crate::lang::core_ir::{CoreGrammar, CoreProgram, DeclKey, DeclNamespace};
use crate::lang::cst::{
    GRAMMAR_ERROR_KIND, GRAMMAR_NT_BASE, GRAMMAR_ROOT_KIND, GrammarCstResult,
    parse_grammar_cst_resilient,
};
use crate::lang::diagnostics::lookup_diagnostic;
use crate::lang::fmt::{
    FormatError, LintTextEdit, format_kayo_range_from_parsed, format_kayo_resilient_from_parsed,
    lint_kayo_smashed_lines, parse_kayo_cst, sort_imports,
};
use crate::lang::parser::parse_program;
use crate::lang::resolve::{ResolvedIndex, ResolvedTarget, resolve_program_index};
use crate::lang::span::{LangError, Span};
use crate::lang::syntax_tree::NodeId;
use crate::lang::transform::{BlastRadiusReport, measure_blast_radius, reverse_cone};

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
    /// line end, and `None` is returned only for a line outside the text.
    #[must_use]
    pub fn offset(&self, text: &str, line: u32, col: u32) -> Option<usize> {
        let line_idx = usize::try_from(line).ok()?.checked_sub(1)?;
        let start = *self.line_starts.get(line_idx)?;
        let end = self.line_end(line_idx).max(start);
        let Some(steps) = usize::try_from(col).ok().and_then(|c| c.checked_sub(1)) else {
            return Some(end);
        };
        if !self.is_wide(line_idx) {
            return Some(start.saturating_add(steps).min(end));
        }
        Some(
            text.get(start..end)
                .and_then(|s| s.char_indices().nth(steps))
                .map_or(end, |(i, _)| start + i),
        )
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
}

impl WorkspaceEngine {
    /// Creates an empty [`WorkspaceEngine`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            docs: BTreeMap::new(),
        }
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
        let prev_digests = self.docs.remove(uri).and_then(|d| d.digests);
        let snap = self.analyze(uri, text, prev_digests.as_ref(), None);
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
            let snap = self.analyze(&dep, old.text, old.digests.as_ref(), pending);
            self.docs.insert(dep, snap);
        }
    }

    #[expect(clippy::too_many_lines, reason = "full resilient document analysis pass across CST, typecheck, and index")]
    fn analyze(
        &self,
        uri: &str,
        text: String,
        prev_digests: Option<&CoreDigestTable>,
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
        if let Some(base) = &base_dir {
            for item in &partial_program.items {
                if let TopItem::Import { module, .. } = item {
                    link.module_files.insert(
                        module.clone(),
                        canonical_or_raw(&base.join(format!("{module}.kayo"))),
                    );
                }
            }
        }

        let mut core = None;
        let mut digests = None;
        let mut linked_program = None;
        if !partial_program.items.is_empty() || !partial_program.tests.is_empty() {
            let outcome = match (link.path.as_deref(), base_dir.as_deref()) {
                (Some(path), Some(base)) if !link.module_files.is_empty() => self
                    .elaborate_linked(path, entry_src, pending)
                    .map(|(program, elaborated)| {
                        let root = path
                            .file_stem()
                            .and_then(std::ffi::OsStr::to_str)
                            .unwrap_or("main")
                            .to_owned();
                        for m in &program.modules {
                            if m.id != root {
                                link.module_files
                                    .insert(m.id.clone(), canonical_or_raw(&base.join(&m.rel_path)));
                            }
                        }
                        link.root_module = root;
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
                Err(err) => match link.path.as_deref() {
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
                },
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
    ) -> Result<(Program, CoreProgram), LangError> {
        let mut overrides = BTreeMap::new();
        for doc in self.docs.values().chain(pending) {
            if let Some(path) = &doc.link.path {
                overrides.insert(path.clone(), doc.text.clone());
            }
        }
        overrides.insert(entry.to_path_buf(), entry_src.to_owned());
        crate::lang::load_and_elaborate_with_overrides(entry, &overrides)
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
                let (s, e) =
                    ident_span(view.text, def_span, &name).unwrap_or((def_span.start, def_span.end));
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
/// a cursor right after an identifier still resolves it; an occurrence strictly containing the
/// cursor wins over one merely ending there (`a+b` with the cursor before `b` resolves `b`).
fn target_at(doc: &DocumentSnapshot, offset: usize) -> Option<((usize, usize), ResolvedTarget)> {
    let root = doc.link.root_module.as_str();
    if let Some(occ) = doc
        .resolved
        .occurrences
        .iter()
        .filter(|o| o.module == root && o.span.start <= offset && offset <= o.span.end)
        .min_by_key(|o| {
            (
                o.span.start < offset && offset == o.span.end,
                o.span.end.saturating_sub(o.span.start),
            )
        })
    {
        return Some(((occ.span.start, occ.span.end), occ.target.clone()));
    }
    let (line, col) = doc.line_index.line_col(&doc.text, offset);
    let sym = doc
        .symbols
        .iter()
        .find(|s| s.selection_range.contains(line, col))?;
    let (s0, s1) = doc.byte_range(sym.selection_range)?;
    let ((namespace, name), (module, def_span)) = doc.resolved.decls.iter().find(|((_, n), (m, sp))| {
        *n == sym.name && m == root && sp.start <= s0 && s1 <= sp.end
    })?;
    Some((
        (s0, s1),
        ResolvedTarget::Decl {
            module: module.clone(),
            namespace: *namespace,
            name: name.clone(),
            def_span: *def_span,
        },
    ))
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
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
        crate::lang::resolve::decl_key(item).is_some_and(|(ns, n)| ns == namespace && n == name)
    };
    if let Some(m) = program.modules.iter().find(|m| m.id == module) {
        return program.items.get(m.items.clone())?.iter().find(is_target);
    }
    program.items.iter().find(is_target)
}

fn canonical_or_raw(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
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
                .is_none_or(|sp| crate::lang::diagnostics::span_matches_source(entry_src, sp))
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
        decl_modules: crate::lang::ast::DeclModules::default(),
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
        if nd.first_tok == crate::lang::syntax_tree::ARENA_NO_TOKEN {
            continue;
        }
        let mut saw_decl_kw = false;
        for idx in (nd.first_tok as usize)..=(nd.last_tok as usize) {
            let tid = crate::lang::syntax_tree::TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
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

#[derive(Debug, Clone)]
struct GenericDoc {
    text: String,
    index: LineIndex,
    cst: GrammarCstResult,
    diagnostics: Vec<IdeDiagnostic>,
}

impl GenericDoc {
    fn line_text(&self) -> LineText<'_> {
        LineText::indexed(&self.text, &self.index)
    }
}

/// Generic IDE / LSP engine for ANY user-defined [`CoreGrammar`] (`kayo lsp --spec mylang.kayo`).
#[derive(Debug, Clone)]
pub struct GenericDslEngine {
    grammar: CoreGrammar,
    docs: BTreeMap<String, GenericDoc>,
}

impl GenericDslEngine {
    /// Creates a new generic DSL engine driven by `grammar`.
    #[must_use]
    pub const fn new(grammar: CoreGrammar) -> Self {
        Self {
            grammar,
            docs: BTreeMap::new(),
        }
    }

    /// Updates a document using resilient context-aware CPCT+ parsing and returns live diagnostics
    /// (including generic `smashed-line` lints with structured quick-fixes).
    pub fn update_document(&mut self, uri: &str, text: String) -> Vec<IdeDiagnostic> {
        let parsed = parse_grammar_cst_resilient(&self.grammar, &text);
        let index = LineIndex::new(&text);
        let src = LineText::indexed(&text, &index);
        let mut diags: Vec<IdeDiagnostic> = parsed
            .diagnostics
            .iter()
            .map(|d| IdeDiagnostic {
                range: IdeRange::from_bytes(src, d.span.start, d.span.end),
                severity: IdeSeverity::Error,
                code: Some("cpct-recovery".to_owned()),
                message: d.message.clone(),
                hint: Some(format!("CPCT+ repair: {}", d.repair)),
                fix: None,
            })
            .collect();
        if parsed.is_ok() {
            let rt = self.grammar.runtime_cache.runtime(&self.grammar);
            let policy = crate::lang::fmt::generic::cached_format_policy_for(&self.grammar);
            for lint in
                crate::lang::fmt::generic::lint_arena_smashed_lines(&rt, &parsed, &policy, &text)
            {
                diags.push(IdeDiagnostic {
                    range: IdeRange::from_bytes(src, lint.start, lint.end),
                    severity: IdeSeverity::Warning,
                    code: Some("smashed-line".to_owned()),
                    message: lint.message,
                    hint: Some("Add a newline or trailing separator to expand cleanly".to_owned()),
                    fix: lint.fix,
                });
            }
        }
        let returned = diags.clone();
        self.docs.insert(
            uri.to_owned(),
            GenericDoc {
                text,
                index,
                cst: parsed,
                diagnostics: diags,
            },
        );
        returned
    }

    /// Returns cached diagnostics for `uri`, if open.
    #[must_use]
    pub fn diagnostics(&self, uri: &str) -> &[IdeDiagnostic] {
        self.docs
            .get(uri)
            .map_or(&[], |doc| doc.diagnostics.as_slice())
    }

    /// Returns CST outline symbols for all user nonterminals in `uri`.
    #[must_use]
    pub fn document_symbols(&self, uri: &str) -> Vec<IdeSymbol> {
        self.docs
            .get(uri)
            .map_or_else(Vec::new, |doc| collect_generic_symbols(doc.line_text(), &doc.cst))
    }

    /// Removes a closed document from memory.
    pub fn close_document(&mut self, uri: &str) {
        self.docs.remove(uri);
    }

    /// Returns the open source text for `uri`, if open.
    #[must_use]
    pub fn source_text(&self, uri: &str) -> Option<&str> {
        self.docs.get(uri).map(|doc| doc.text.as_str())
    }

    /// Resiliently formats `uri` reusing the cached [`GrammarCstResult`] (zero re-parse on open
    /// documents, preserves CPCT+ error subtrees verbatim — `FMT-28b`).
    ///
    /// # Errors
    /// Returns an error description if `uri` is not open.
    pub fn format_document(&self, uri: &str) -> Result<String, String> {
        let Some(doc) = self.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        let rt = self.grammar.runtime_cache.runtime(&self.grammar);
        let policy = crate::lang::fmt::generic::cached_format_policy_for(&self.grammar);
        Ok(
            crate::lang::fmt::generic::format_resilient_from_parsed(&rt, &policy, &doc.text, &doc.cst)
                .formatted,
        )
    }

    /// Range-formats `uri` reusing the cached [`GrammarCstResult`] (`FMT-28b`).
    ///
    /// # Errors
    /// Returns an error description if `uri` is not open.
    pub fn format_range(
        &self,
        uri: &str,
        start_line: u32,
        start_col: u32,
        end_line: u32,
        end_col: u32,
    ) -> Result<Option<(IdeRange, String)>, String> {
        let Some(doc) = self.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        let start_byte = doc.index.offset(&doc.text, start_line, start_col).unwrap_or(0);
        let end_byte = doc
            .index
            .offset(&doc.text, end_line, end_col)
            .unwrap_or(doc.text.len());
        let rt = self.grammar.runtime_cache.runtime(&self.grammar);
        let policy = crate::lang::fmt::generic::cached_format_policy_for(&self.grammar);
        let Some((es, ee, new_text)) = crate::lang::fmt::generic::format_range_from_parsed(
            &rt, &policy, &doc.text, &doc.cst, start_byte, end_byte,
        ) else {
            return Ok(None);
        };
        Ok(Some((IdeRange::from_bytes(doc.line_text(), es, ee), new_text)))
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
        use crate::lang::syntax_tree::{offset_to_line_col, offset_to_utf16_line_col};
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
        crate::lang::elaborate_spec(spec)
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
}
