#![forbid(unsafe_code)]
//! Shared incremental semantic & IDE engine for `kayo lsp` and `kayo inspect` (human + AI agents).
//!
//! Built directly on top of Layer 0's unified lossless Green/Red CST ([`parse_cst`] and
//! [`parse_grammar_cst_resilient`]) and `DefDigest { interface, semantic, transitive }` early
//! cutoff ([`CoreDigestTable`] + [`reverse_cone`]) — zero `salsa` dependency and `wasm32`-clean.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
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
use crate::lang::syntax_tree::{NodeId, offset_to_line_col};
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
    /// Constructs an [`IdeRange`] from byte offsets `(start, end)` in `src`.
    #[must_use]
    pub fn from_bytes(src: &str, start: usize, end: usize) -> Self {
        let (sl, sc) = offset_to_line_col(src, start);
        let (el, ec) = offset_to_line_col(src, end.max(start));
        Self {
            start_line: sl,
            start_col: sc,
            end_line: el,
            end_col: ec,
        }
    }

    /// Converts a [`Span`] into an [`IdeRange`] using `src` for end coordinates.
    #[must_use]
    pub fn from_span(src: &str, span: Span) -> Self {
        Self::from_bytes(src, span.start, span.end)
    }

    /// Converts this 1-based scalar range into 0-based LSP 3.17 UTF-16 `(sl, sc, el, ec)` coordinates.
    #[must_use]
    pub fn to_lsp_utf16(self, src: &str) -> (u32, u32, u32, u32) {
        let s_off = line_col_to_offset(src, self.start_line, self.start_col).unwrap_or(0);
        let e_off = line_col_to_offset(src, self.end_line, self.end_col).unwrap_or(s_off);
        let (sl, sc) = crate::lang::syntax_tree::offset_to_utf16_line_col(src, s_off);
        let (el, ec) = crate::lang::syntax_tree::offset_to_utf16_line_col(src, e_off);
        (sl, sc, el, ec)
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
    /// Lossless resilient flat-arena CST parsed by the compiled `syntax.kayo` engine.
    pub cst: GrammarCstResult,
    /// Resiliently parsed partial AST (all healthy top-level declarations even on broken files).
    pub partial_program: Program,
    /// Scoped resolved reference index (locals, declarations, synthesized grammar/mapping targets).
    pub resolved: ResolvedIndex,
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

    /// Removes a closed document from memory.
    pub fn close_document(&mut self, uri: &str) {
        self.docs.remove(uri);
    }

    /// Returns the cached snapshot for `uri`, if open.
    #[must_use]
    pub fn snapshot(&self, uri: &str) -> Option<&DocumentSnapshot> {
        self.docs.get(uri)
    }

    /// Parses, checks, lints, and updates the [`DocumentSnapshot`] for `uri` using `DefDigest`
    /// early-cutoff tracking.
    pub fn update_document(&mut self, uri: &str, text: String) -> &DocumentSnapshot {
        let prev_digests = self.docs.get(uri).and_then(|d| d.digests.clone());
        let cst = parse_kayo_cst(&text);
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
                range: IdeRange::from_bytes(&text, d.span.start, d.span.end),
                severity: IdeSeverity::Error,
                code: Some("parse-error".to_owned()),
                message: d.message.clone(),
                hint: Some(format!("CPCT+ repair: {}", d.repair)),
                fix: None,
            });
        }

        // 2. Resilient partial AST recovery + static checking (healthy top-level decls still
        // type-check even when a sibling function has syntax errors!).
        let partial_program = match parse_program(&text) {
            Ok(prog) => prog,
            Err(err) => {
                if diagnostics.is_empty() {
                    if let Some(sp) = err.span() {
                        error_spans.push(sp);
                    }
                    diagnostics.push(lang_error_to_diagnostic(&text, &err));
                }
                recover_healthy_top_items(&text, &cst)
            }
        };

        let mut core = None;
        let mut digests = None;
        if !partial_program.items.is_empty() || !partial_program.tests.is_empty() {
            let elaborate_res = elaborate_document_with_imports(uri, &text, &partial_program);
            match elaborate_res {
                Ok(elaborated) => {
                    let table = elaborated.digest_table();
                    digests = Some(table);
                    core = Some(elaborated);
                }
                Err(err) => {
                    let overlaps_parse_err = err.span().is_some_and(|sp| {
                        error_spans
                            .iter()
                            .any(|ep| sp.start < ep.end && ep.start < sp.end)
                    });
                    if !overlaps_parse_err {
                        diagnostics.push(lang_error_to_diagnostic(&text, &err));
                    }
                }
            }
        }

        // 3. Structural anti-smashing lint warnings directly over the cached `SyntaxArena`.
        for lint in lint_kayo_smashed_lines(&text, &cst) {
            diagnostics.push(IdeDiagnostic {
                range: IdeRange::from_bytes(&text, lint.start, lint.end),
                severity: IdeSeverity::Warning,
                code: Some("smashed-line".to_owned()),
                message: lint.message,
                hint: Some("Add a trailing comma to expand cleanly across lines".to_owned()),
                fix: lint.fix,
            });
        }

        // 4. Compute early-cutoff delta vs previous snapshot via `DefDigest { I, S, T }`.
        let cutoff = match (&prev_digests, &digests) {
            (Some(before), Some(after)) => {
                EarlyCutoffSummary::from_blast_radius(&measure_blast_radius(before, after))
            }
            _ => EarlyCutoffSummary::default(),
        };

        let symbols = extract_kayo_symbols(&text, &cst);
        let resolved = resolve_program_index(&partial_program);

        let snap = DocumentSnapshot {
            uri: uri.to_owned(),
            text,
            cst,
            partial_program,
            resolved,
            core,
            digests,
            diagnostics,
            symbols,
            cutoff,
        };
        self.docs
            .entry(uri.to_owned())
            .and_modify(|slot| *slot = snap.clone())
            .or_insert(snap)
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
        let start_byte = line_col_to_offset(&doc.text, start_line, start_col).unwrap_or(0);
        let end_byte = line_col_to_offset(&doc.text, end_line, end_col).unwrap_or(doc.text.len());
        let Some((es, ee, new_text)) =
            format_kayo_range_from_parsed(&doc.text, &doc.cst, start_byte, end_byte)?
        else {
            return Ok(None);
        };
        Ok(Some((IdeRange::from_bytes(&doc.text, es, ee), new_text)))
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
        let offset = line_col_to_offset(&doc.text, line, col)?;
        let tid = doc.cst.arena.token_at_offset(offset)?;
        let ident = doc.cst.arena.token_text(tid);
        if ident.is_empty() {
            return None;
        }
        let (ts, te) = doc.cst.arena.token_trimmed_range(tid);
        let range = IdeRange::from_bytes(&doc.text, ts, te);

        let md = describe_symbol_in_program(
            ident,
            &doc.partial_program,
            doc.core.as_ref(),
            doc.digests.as_ref(),
            prove_laws,
            cache,
        )?;
        Some(IdeHover {
            markdown: md,
            range,
        })
    }

    /// Resolves go-to-definition at 1-based `(line, col)` in `uri` using the scoped
    /// [`ResolvedIndex`] first (locals, synthesized grammar/mapping callees, imports) before
    /// falling back to the CST symbol table across open workspace documents.
    #[must_use]
    pub fn goto_definition(&self, uri: &str, line: u32, col: u32) -> Option<IdeLocation> {
        let doc = self.docs.get(uri)?;
        let offset = line_col_to_offset(&doc.text, line, col)?;

        // 1. Scoped semantic resolution (locals, synthesized grammar/mapping ops, declarations).
        if let Some(occ) = doc.resolved.at_offset("main", offset) {
            match &occ.target {
                ResolvedTarget::Local { name, def_span } => {
                    return Some(IdeLocation {
                        uri: doc.uri.clone(),
                        range: IdeRange::from_span(&doc.text, *def_span),
                        name: name.clone(),
                        kind: "local".to_owned(),
                    });
                }
                ResolvedTarget::Decl {
                    namespace,
                    name,
                    def_span,
                    ..
                } => {
                    if let Some(sym) = doc.symbols.iter().find(|s| s.name == *name) {
                        return Some(IdeLocation {
                            uri: doc.uri.clone(),
                            range: sym.selection_range,
                            name: sym.name.clone(),
                            kind: sym.kind.clone(),
                        });
                    }
                    for other in self.docs.values() {
                        if other.uri == uri {
                            continue;
                        }
                        if let Some(sym) = other.symbols.iter().find(|s| s.name == *name) {
                            return Some(IdeLocation {
                                uri: other.uri.clone(),
                                range: sym.selection_range,
                                name: sym.name.clone(),
                                kind: sym.kind.clone(),
                            });
                        }
                    }
                    return Some(IdeLocation {
                        uri: doc.uri.clone(),
                        range: IdeRange::from_span(&doc.text, *def_span),
                        name: name.clone(),
                        kind: format!("{namespace:?}").to_lowercase(),
                    });
                }
            }
        }

        let tid = doc.cst.arena.token_at_offset(offset)?;
        let ident = doc.cst.arena.token_text(tid);
        if ident.is_empty() {
            return None;
        }
        // 2. Fallback: CST symbol lookup (handles synthesized suffixes & cross-doc imports).
        let candidate_names: Vec<&str> = std::iter::once(ident)
            .chain(
                crate::lang::resolve::GRAMMAR_SUFFIXES
                    .iter()
                    .filter_map(|s| ident.strip_suffix(s)),
            )
            .chain(
                crate::lang::resolve::MAPPING_SUFFIXES
                    .iter()
                    .filter_map(|s| ident.strip_suffix(s)),
            )
            .collect();
        for cand in &candidate_names {
            if let Some(sym) = doc.symbols.iter().find(|s| s.name == *cand) {
                return Some(IdeLocation {
                    uri: doc.uri.clone(),
                    range: sym.selection_range,
                    name: sym.name.clone(),
                    kind: sym.kind.clone(),
                });
            }
        }
        for other in self.docs.values() {
            if other.uri == uri {
                continue;
            }
            for cand in &candidate_names {
                if let Some(sym) = other.symbols.iter().find(|s| s.name == *cand) {
                    return Some(IdeLocation {
                        uri: other.uri.clone(),
                        range: sym.selection_range,
                        name: sym.name.clone(),
                        kind: sym.kind.clone(),
                    });
                }
            }
        }
        None
    }

    /// Resolves all scoped references to the symbol at 1-based `(line, col)` in `uri`.
    #[must_use]
    pub fn references(&self, uri: &str, line: u32, col: u32) -> Vec<IdeLocation> {
        let Some(doc) = self.docs.get(uri) else {
            return Vec::new();
        };
        let Some(offset) = line_col_to_offset(&doc.text, line, col) else {
            return Vec::new();
        };
        let Some(occ) = doc.resolved.at_offset("main", offset) else {
            return Vec::new();
        };
        let target = &occ.target;
        doc.resolved
            .references_to(target)
            .into_iter()
            .map(|r| {
                let (name, kind) = match &r.target {
                    ResolvedTarget::Local { name, .. } => (name.clone(), "local".to_owned()),
                    ResolvedTarget::Decl {
                        name, namespace, ..
                    } => (name.clone(), format!("{namespace:?}").to_lowercase()),
                };
                IdeLocation {
                    uri: doc.uri.clone(),
                    range: IdeRange::from_span(&doc.text, r.span),
                    name,
                    kind,
                }
            })
            .collect()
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

fn describe_symbol_in_program(
    ident: &str,
    prog: &Program,
    core: Option<&CoreProgram>,
    digests: Option<&CoreDigestTable>,
    prove_laws: bool,
    cache: Option<&dyn ArtifactCache>,
) -> Option<String> {
    for item in &prog.items {
        match item {
            TopItem::Fn(f) if f.name == ident => {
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
            TopItem::Struct(s) if s.name == ident => {
                let fields: Vec<String> = s
                    .fields
                    .iter()
                    .map(|f| format!("    {}: {:?},", f.name, f.ty))
                    .collect();
                let mut md = format!("```kayo\nstruct {} {{\n{}\n}}\n```", s.name, fields.join("\n"));
                append_digest_footer(&mut md, digests, DeclNamespace::Type, &s.name);
                return Some(md);
            }
            TopItem::Enum(e) if e.name == ident => {
                let vars: Vec<String> = e.variants.iter().map(|v| format!("    {},", v.name)).collect();
                let mut md = format!("```kayo\nenum {} {{\n{}\n}}\n```", e.name, vars.join("\n"));
                append_digest_footer(&mut md, digests, DeclNamespace::Type, &e.name);
                return Some(md);
            }
            TopItem::Machine(m) if m.name == ident => {
                let mut md = format!("```kayo\nmachine {}\n```", m.name);
                append_digest_footer(&mut md, digests, DeclNamespace::Machine, &m.name);
                return Some(md);
            }
            TopItem::Law(l) if l.name == ident => {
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
            TopItem::Const { name, ty, .. } if name == ident => {
                let mut md = format!("```kayo\nconst {name}: {ty:?}\n```");
                append_digest_footer(&mut md, digests, DeclNamespace::Constant, name);
                return Some(md);
            }
            TopItem::Query(q) if q.name == ident => {
                return Some(format!("```kayo\nquery {}(...) -> {:?}\n```", q.name, q.ret_ty));
            }
            TopItem::Effect(e) if e.name == ident => {
                let ops: Vec<String> = e.fns.iter().map(|f| format!("    fn {}(...);", f.name)).collect();
                return Some(format!("```kayo\neffect {} {{\n{}\n}}\n```", e.name, ops.join("\n")));
            }
            TopItem::Grammar(g) if g.name == ident => {
                return Some(format!(
                    "```kayo\ngrammar {}: {} <-> {}\n```",
                    g.name, g.source, g.ast_ty
                ));
            }
            TopItem::Mapping(m) if m.name == ident => {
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

fn lang_error_to_diagnostic(src: &str, err: &LangError) -> IdeDiagnostic {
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
    let code = doc.map_or_else(|| slug.to_owned(), |d| d.code.to_owned());
    IdeDiagnostic {
        range,
        severity: IdeSeverity::Error,
        code: Some(code),
        message: err.to_string(),
        hint: doc.map(|d| format!("{} — run `kayo explain {}`", d.summary, d.code)),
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

fn recover_healthy_top_items(src: &str, cst: &GrammarCstResult) -> Program {
    let mut top = Vec::new();
    collect_kayo_top_items(cst, cst.arena.root, &mut top);

    // Mask out any error-containing (or unparseable) top-level item with same-length spaces while
    // keeping `\n` intact, then parse once so every healthy declaration retains 100% exact spans!
    let mut masked = src.as_bytes().to_vec();
    let mut any_healthy = false;
    for node in &top {
        let (s, e) = cst.arena.node_full_range(*node);
        let healthy = !cst.arena.node(*node).has_error()
            && src
                .get(s..e)
                .is_some_and(|slice| parse_program(slice).is_ok());
        if healthy {
            any_healthy = true;
        } else {
            blank_range_preserving_newlines(&mut masked, s, e);
        }
    }
    if any_healthy
        && let Ok(masked_str) = std::str::from_utf8(&masked)
        && let Ok(prog) = parse_program(masked_str)
    {
        return prog;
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
    if let Ok(masked_str) = std::str::from_utf8(&masked2)
        && let Ok(prog) = parse_program(masked_str)
    {
        return prog;
    }

    Program {
        items: Vec::new(),
        tests: Vec::new(),
        modules: Vec::new(),
        decl_modules: crate::lang::ast::DeclModules::default(),
        pub_decls: BTreeSet::new(),
    }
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

fn extract_kayo_symbols(src: &str, cst: &GrammarCstResult) -> Vec<IdeSymbol> {
    let mut top = Vec::new();
    collect_kayo_top_items(cst, cst.arena.root, &mut top);
    let arena = &cst.arena;
    let mut out = Vec::new();

    for node in top {
        let Some(kind_label) = decl_kind_label_for_node(cst, node) else {
            // Also recover header outline symbols from error-wrapped declarations on half-typed files!
            if arena.node(node).kind == GRAMMAR_ERROR_KIND {
                extract_symbols_from_error_tokens(src, arena, node, &mut out);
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

fn extract_symbols_from_error_tokens(
    src: &str,
    arena: &crate::lang::syntax_tree::SyntaxArena,
    node: NodeId,
    out: &mut Vec<IdeSymbol>,
) {
    let (ns, ne) = arena.node_trimmed_range(node);
    let Some(slice) = src.get(ns..ne) else {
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
                let name_len = rest_trim
                    .bytes()
                    .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                    .count();
                if name_len > 0 {
                    let name = &rest_trim[..name_len];
                    let line_start = ns + rel_off + lead_ws;
                    let name_offset_in_line = line.find(name).unwrap_or(lead_ws);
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

/// Converts 1-based `(line, col)` to a byte offset in `src`.
#[must_use]
pub fn line_col_to_offset(src: &str, target_line: u32, target_col: u32) -> Option<usize> {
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
    if line == target_line {
        Some(src.len())
    } else {
        None
    }
}

/// Generic IDE / LSP engine for ANY user-defined [`CoreGrammar`] (`kayo lsp --spec mylang.kayo`).
#[derive(Debug, Clone)]
pub struct GenericDslEngine {
    grammar: CoreGrammar,
    docs: BTreeMap<String, (String, GrammarCstResult, Vec<IdeDiagnostic>)>,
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
        let mut diags: Vec<IdeDiagnostic> = parsed
            .diagnostics
            .iter()
            .map(|d| IdeDiagnostic {
                range: IdeRange::from_bytes(&text, d.span.start, d.span.end),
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
                    range: IdeRange::from_bytes(&text, lint.start, lint.end),
                    severity: IdeSeverity::Warning,
                    code: Some("smashed-line".to_owned()),
                    message: lint.message,
                    hint: Some("Add a newline or trailing separator to expand cleanly".to_owned()),
                    fix: lint.fix,
                });
            }
        }
        self.docs.insert(uri.to_owned(), (text, parsed, diags.clone()));
        diags
    }

    /// Returns cached diagnostics for `uri`, if open.
    #[must_use]
    pub fn diagnostics(&self, uri: &str) -> &[IdeDiagnostic] {
        self.docs
            .get(uri)
            .map_or(&[], |(_, _, diags)| diags.as_slice())
    }

    /// Returns CST outline symbols for all user nonterminals in `uri`.
    #[must_use]
    pub fn document_symbols(&self, uri: &str) -> Vec<IdeSymbol> {
        let Some((src, res, _)) = self.docs.get(uri) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        collect_generic_symbols(src, res, res.arena.root, &mut out);
        out
    }

    /// Removes a closed document from memory.
    pub fn close_document(&mut self, uri: &str) {
        self.docs.remove(uri);
    }

    /// Returns the open source text for `uri`, if open.
    #[must_use]
    pub fn source_text(&self, uri: &str) -> Option<&str> {
        self.docs.get(uri).map(|(src, _, _)| src.as_str())
    }

    /// Resiliently formats `uri` reusing the cached [`GrammarCstResult`] (zero re-parse on open
    /// documents, preserves CPCT+ error subtrees verbatim — `FMT-28b`).
    ///
    /// # Errors
    /// Returns an error description if `uri` is not open.
    pub fn format_document(&self, uri: &str) -> Result<String, String> {
        let Some((src, parsed, _)) = self.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        let rt = self.grammar.runtime_cache.runtime(&self.grammar);
        let policy = crate::lang::fmt::generic::cached_format_policy_for(&self.grammar);
        Ok(crate::lang::fmt::generic::format_resilient_from_parsed(&rt, &policy, src, parsed)
            .formatted)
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
        let Some((src, parsed, _)) = self.docs.get(uri) else {
            return Err(format!("document not open: {uri}"));
        };
        let start_byte = line_col_to_offset(src, start_line, start_col).unwrap_or(0);
        let end_byte = line_col_to_offset(src, end_line, end_col).unwrap_or(src.len());
        let rt = self.grammar.runtime_cache.runtime(&self.grammar);
        let policy = crate::lang::fmt::generic::cached_format_policy_for(&self.grammar);
        let Some((es, ee, new_text)) =
            crate::lang::fmt::generic::format_range_from_parsed(&rt, &policy, src, parsed, start_byte, end_byte)
        else {
            return Ok(None);
        };
        Ok(Some((IdeRange::from_bytes(src, es, ee), new_text)))
    }
}

fn collect_generic_symbols(
    src: &str,
    res: &GrammarCstResult,
    node: NodeId,
    out: &mut Vec<IdeSymbol>,
) {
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
            collect_generic_symbols(src, res, child, out);
        }
    }
}

fn elaborate_document_with_imports(
    uri: &str,
    text: &str,
    partial_program: &Program,
) -> Result<CoreProgram, LangError> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let has_imports = partial_program
            .items
            .iter()
            .any(|item| matches!(item, TopItem::Import { .. }));
        if has_imports
            && let Some(path) = uri_to_local_path(uri)
            && path.exists()
        {
            let mut overrides = BTreeMap::new();
            let canon = path.canonicalize().unwrap_or_else(|_| path.clone());
            overrides.insert(canon, text.to_owned());
            if let Ok((_, core)) =
                crate::lang::load_and_elaborate_with_overrides(&path, &overrides)
            {
                return Ok(core);
            }
        }
    }
    let _ = (uri, text);
    check_and_elaborate(partial_program)
}

#[cfg(not(target_arch = "wasm32"))]
fn uri_to_local_path(uri: &str) -> Option<std::path::PathBuf> {
    let raw = uri.strip_prefix("file://").unwrap_or(uri);
    if raw.is_empty() {
        None
    } else {
        Some(std::path::PathBuf::from(raw))
    }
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
    token NUM = /[0-9]+/ : Int;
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
}
