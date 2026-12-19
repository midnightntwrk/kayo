#![forbid(unsafe_code)]
//! Deterministic, self-checking source formatter for `kayo-lang` (`CA-17`).
//!
//! Formats `.kayo` files via the Rust surface AST ([`crate::lang::ast`]) paired with the lossless
//! trivia side-table ([`crate::lang::trivia`]), then verifies four native invariants before
//! returning formatted text:
//! 1. The formatted output parses cleanly via [`parse_program`].
//! 2. [`canon_surface`] of the formatted AST matches the original AST bit-for-bit.
//! 3. The exact ordered sequence of comment texts is preserved without loss or reordering.
//! 4. Formatting is idempotent (`format_once(out) == out`).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use thiserror::Error;

use crate::lang::ast::{
    Assoc, AttrItem, BinOp, BitField, ByteReadKind, DeclKey, DeclNamespace, EnumDecl, Expr,
    FieldPat, FnDecl, GrammarDeclBlock, GrammarItem, GrammarItemDecl, GrammarRepeat, GrammarRhs,
    HandleArm, HookBind, HookDecl, HookFnSig, LawBody, LawDecl, Linearity, MachineDecl,
    MachineItem, MappingArm, MappingDecl, Param, Pat, PrecLevel, Program, QueryClause, QueryDecl,
    RuleDecl, StateExpr, StatePat, StateTrans, StructDecl, TapeDecl, TapeDiff, TestDecl,
    TokenDecl, TokenGroupEntry, TopItem, TypeExpr, UnOp, VariantDecl, VariantKind, WhereClause,
};
use crate::lang::hash::{canon_surface, flatten_expr_tuple, flatten_pat_tuple, pat_span};
use crate::lang::parser::parse_program;
use crate::lang::span::{LangError, Span};
use crate::lang::token::lex_with_trivia;
use crate::lang::trivia::{TriviaKind, TriviaPiece, TriviaTable};

/// Options controlling [`format_source_with_options`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FormatOptions {
    /// Spaces per indentation level (default `4`).
    pub indent_width: usize,
    /// Soft line-width target used for deciding single-line vs multi-line layout (default `100`).
    pub max_width: usize,
}

impl Default for FormatOptions {
    fn default() -> Self {
        Self {
            indent_width: 4,
            max_width: 100,
        }
    }
}

/// Errors returned by [`format_source`] and [`format_source_with_options`].
#[derive(Debug, Error)]
pub enum FormatError {
    /// Input failed to lex or parse.
    #[error("input parse error: {0}")]
    InputParse(#[from] LangError),
    /// Formatted output failed to re-parse (internal formatter bug; file is never overwritten).
    #[error("formatter self-check failed: formatted output did not re-parse: {0}")]
    ReparseFailed(String),
    /// Formatted output changed the canonical surface AST digest.
    #[error("formatter self-check failed: canon_surface digest drifted ({before} != {after})")]
    AstDigestMismatch {
        /// Original surface digest.
        before: String,
        /// Formatted surface digest.
        after: String,
    },
    /// Formatted output dropped, duplicated, or reordered comments.
    #[error(
        "formatter self-check failed: comment sequence changed ({before_count} -> {after_count})"
    )]
    CommentMismatch {
        /// Comment count in original input.
        before_count: usize,
        /// Comment count in formatted output.
        after_count: usize,
    },
    /// A second pass over the formatted output did not produce identical bytes.
    #[error("formatter self-check failed: output is not idempotent on second pass ({detail})")]
    NotIdempotent {
        /// First differing line diagnostic.
        detail: String,
    },
}

/// Formats a `.kayo` source string using default [`FormatOptions`] and verifies all four
/// preservation and idempotence invariants before returning.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source(src: &str) -> Result<String, FormatError> {
    format_source_with_options(src, FormatOptions::default())
}

/// Formats a `.kayo` source string with explicit [`FormatOptions`] and verifies all four
/// preservation and idempotence invariants before returning.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_with_options(
    src: &str,
    options: FormatOptions,
) -> Result<String, FormatError> {
    let lexed_before = lex_with_trivia(src).map_err(|e| e.with_source_text(src))?;
    let program_before = parse_program(src).map_err(|e| e.with_source_text(src))?;
    let digest_before = canon_surface(&program_before);
    let comments_before: Vec<String> = lexed_before
        .trivia
        .comment_texts()
        .into_iter()
        .map(str::to_owned)
        .collect();

    let formatted = format_once(&program_before, &lexed_before.trivia, options);

    let lexed_after = lex_with_trivia(&formatted)
        .map_err(|e| FormatError::ReparseFailed(e.with_source_text(&formatted).to_string()))?;
    let program_after = parse_program(&formatted)
        .map_err(|e| FormatError::ReparseFailed(e.with_source_text(&formatted).to_string()))?;
    let digest_after = canon_surface(&program_after);
    if digest_before != digest_after {
        return Err(FormatError::AstDigestMismatch {
            before: digest_before.to_string(),
            after: digest_after.to_string(),
        });
    }

    let comments_after: Vec<String> = lexed_after
        .trivia
        .comment_texts()
        .into_iter()
        .map(str::to_owned)
        .collect();
    if comments_before != comments_after {
        return Err(FormatError::CommentMismatch {
            before_count: comments_before.len(),
            after_count: comments_after.len(),
        });
    }

    let second = format_once(&program_after, &lexed_after.trivia, options);
    if second != formatted {
        let mut detail = format!("len {} vs {}", formatted.len(), second.len());
        for (idx, (a, b)) in formatted.lines().zip(second.lines()).enumerate() {
            if a != b {
                detail = format!("line {}: `{a}` vs `{b}`", idx + 1);
                break;
            }
        }
        return Err(FormatError::NotIdempotent { detail });
    }

    Ok(formatted)
}

/// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
/// `hillclimb.toml` manifest, where raw source bytes are semantic test data (for example
/// `REVIEW.toml`-signed inputs) and must be excluded from `kayo fmt` by default.
#[must_use]
pub fn is_source_corpus_excluded(path: &Path) -> bool {
    let abs_path = std::fs::canonicalize(path)
        .or_else(|_| std::path::absolute(path))
        .unwrap_or_else(|_| path.to_path_buf());
    let mut dir = abs_path.parent();
    while let Some(cur) = dir {
        let manifest_path = cur.join("hillclimb.toml");
        if manifest_path.is_file() {
            if let Ok(files) = crate::lang::flow::source_corpus_files(&manifest_path) {
                return files.into_iter().any(|file| {
                    file == abs_path || std::fs::canonicalize(file).is_ok_and(|p| p == abs_path)
                });
            }
            // Legacy manifests can designate a whole directory with `dir`.
            return manifest_excludes_source_path(&manifest_path, cur, &abs_path);
        }
        dir = cur.parent();
    }
    false
}

fn manifest_excludes_source_path(manifest_path: &Path, manifest_dir: &Path, target: &Path) -> bool {
    let Ok(raw) = std::fs::read_to_string(manifest_path) else {
        return false;
    };
    let Ok(table) = raw.parse::<toml::Table>() else {
        return false;
    };
    let is_source_driver = table
        .get("spec")
        .and_then(toml::Value::as_table)
        .and_then(|s| s.get("driver"))
        .and_then(toml::Value::as_str)
        == Some("source");
    if !is_source_driver {
        return false;
    }

    let Some(programs) = table.get("program").and_then(toml::Value::as_array) else {
        return false;
    };

    let mut excluded_dirs: Vec<PathBuf> = Vec::new();
    for prog in programs {
        let Some(ptbl) = prog.as_table() else {
            continue;
        };
        if let Some(rel) = ptbl.get("file").and_then(toml::Value::as_str) {
            let candidate = manifest_dir.join(rel);
            let norm = std::fs::canonicalize(&candidate).unwrap_or(candidate);
            if norm == target {
                return true;
            }
            if let Some(parent) = norm.parent()
                && parent != manifest_dir
            {
                excluded_dirs.push(parent.to_path_buf());
            }
        }
        if let Some(rel_dir) = ptbl.get("dir").and_then(toml::Value::as_str) {
            let candidate = manifest_dir.join(rel_dir);
            let norm = std::fs::canonicalize(&candidate).unwrap_or(candidate);
            if target.starts_with(&norm) {
                return true;
            }
        }
    }

    excluded_dirs.iter().any(|d| target.starts_with(d))
}

fn format_once(program: &Program, trivia: &TriviaTable, options: FormatOptions) -> String {
    let comments = trivia.comments();
    let mut f = Formatter {
        out: String::new(),
        trivia,
        comments,
        next_comment: 0,
        indent: 0,
        options,
        pub_decls: &program.pub_decls,
    };
    f.fmt_program(program);
    f.out
}

struct Formatter<'a> {
    out: String,
    trivia: &'a TriviaTable,
    comments: Vec<&'a TriviaPiece>,
    next_comment: usize,
    indent: usize,
    options: FormatOptions,
    pub_decls: &'a BTreeSet<DeclKey>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TopKind {
    Import,
    Other,
}

impl Formatter<'_> {
    fn push_indent(&mut self) {
        for _ in 0..(self.indent * self.options.indent_width) {
            self.out.push(' ');
        }
    }

    fn at_line_start(&self) -> bool {
        self.out.is_empty() || self.out.ends_with('\n')
    }

    fn ensure_newline(&mut self) {
        if !self.at_line_start() {
            self.out.push('\n');
        }
    }

    fn ensure_blank_line(&mut self) {
        if self.out.is_empty() {
            return;
        }
        self.ensure_newline();
        if !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
    }

    fn is_pub(&self, ns: DeclNamespace, name: &str) -> bool {
        self.pub_decls.contains(&(ns, name.to_owned()))
    }

    fn emit_comments_before(&mut self, byte_offset: usize, allow_leading_blank: bool) {
        let mut prev_end: Option<usize> = None;
        let mut emitted_any = false;
        while self.next_comment < self.comments.len() {
            let piece = self.comments[self.next_comment];
            if piece.span.start >= byte_offset {
                break;
            }
            if let Some(pe) = prev_end {
                if self.trivia.has_blank_line_between(pe, piece.span.start) {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
            } else if allow_leading_blank && !self.out.is_empty() {
                self.ensure_blank_line();
            } else {
                self.ensure_newline();
            }
            self.push_indent();
            self.out.push_str(&piece.text);
            self.out.push('\n');
            prev_end = Some(piece.span.end);
            emitted_any = true;
            self.next_comment += 1;
        }
        if emitted_any
            && let Some(pe) = prev_end
            && byte_offset != usize::MAX
            && self.trivia.has_blank_line_between(pe, byte_offset)
        {
            self.ensure_blank_line();
        }
    }

    fn emit_inline_comments_before(&mut self, byte_offset: usize) {
        if byte_offset == 0 {
            return;
        }
        while self.next_comment < self.comments.len() {
            let piece = self.comments[self.next_comment];
            if piece.span.start >= byte_offset {
                break;
            }
            match piece.kind {
                TriviaKind::BlockComment => {
                    if self.at_line_start() {
                        self.push_indent();
                    } else if !self.out.ends_with([' ', '(', '[', '{']) {
                        self.out.push(' ');
                    }
                    self.out.push_str(&piece.text);
                    self.out.push(' ');
                }
                TriviaKind::LineComment => {
                    if self.at_line_start() {
                        self.push_indent();
                    } else {
                        self.out.push(' ');
                    }
                    self.out.push_str(&piece.text);
                    self.out.push('\n');
                    self.push_indent();
                }
                TriviaKind::Whitespace | TriviaKind::Newline => {}
            }
            self.next_comment += 1;
        }
    }

    fn emit_trailing_comment(&mut self, after_byte: usize, limit_byte: usize) {
        if self.next_comment >= self.comments.len() {
            return;
        }
        let piece = self.comments[self.next_comment];
        if piece.span.start < after_byte || piece.span.start >= limit_byte {
            return;
        }
        if let Some(found) = self
            .trivia
            .trailing_comment_on_line(after_byte, limit_byte)
            && found.span == piece.span
        {
            self.out.push(' ');
            self.out.push_str(&piece.text);
            self.next_comment += 1;
        }
    }

    fn fmt_program(&mut self, program: &Program) {
        enum Entry<'b> {
            Item(&'b TopItem, Span, TopKind),
            Test(&'b TestDecl, Span),
        }

        let mut entries = Vec::with_capacity(program.items.len() + program.tests.len());
        for item in &program.items {
            let sp = top_item_span(item);
            let kind = if matches!(item, TopItem::Import { .. }) {
                TopKind::Import
            } else {
                TopKind::Other
            };
            entries.push(Entry::Item(item, sp, kind));
        }
        for test in &program.tests {
            entries.push(Entry::Test(test, test.span));
        }
        entries.sort_by_key(|e| match e {
            Entry::Item(_, sp, _) | Entry::Test(_, sp) => sp.start,
        });

        let mut prev_kind: Option<TopKind> = None;
        for (idx, entry) in entries.iter().enumerate() {
            let next_start = entries.get(idx + 1).map_or(usize::MAX, |e| match e {
                Entry::Item(_, sp, _) | Entry::Test(_, sp) => sp.start,
            });
            match entry {
                Entry::Item(item, sp, kind) => {
                    let want_blank = prev_kind.is_some_and(|pk| {
                        !(pk == TopKind::Import && *kind == TopKind::Import)
                    });
                    self.emit_comments_before(sp.start, want_blank);
                    if want_blank && !self.out.ends_with("\n\n") && !self.comments_just_emitted_blank(sp.start) {
                        // Keep adjacent comments attached to this declaration while separating from previous item.
                        if self.prev_line_was_non_comment() {
                            self.ensure_blank_line();
                        }
                    }
                    self.fmt_top_item(item);
                    self.emit_trailing_comment(sp.end, next_start);
                    self.ensure_newline();
                    prev_kind = Some(*kind);
                }
                Entry::Test(test, sp) => {
                    let want_blank = prev_kind.is_some();
                    self.emit_comments_before(sp.start, want_blank);
                    if want_blank && self.prev_line_was_non_comment() {
                        self.ensure_blank_line();
                    }
                    self.fmt_test(test);
                    self.emit_trailing_comment(sp.end, next_start);
                    self.ensure_newline();
                    prev_kind = Some(TopKind::Other);
                }
            }
        }

        self.emit_comments_before(usize::MAX, false);
        if !self.out.is_empty() && !self.out.ends_with('\n') {
            self.out.push('\n');
        }
    }

    fn comments_just_emitted_blank(&self, _next_start: usize) -> bool {
        self.out.ends_with("\n\n")
    }

    fn prev_line_was_non_comment(&self) -> bool {
        let trimmed = self.out.trim_end_matches('\n');
        let last_line = trimmed.rsplit('\n').next().unwrap_or("").trim_start();
        !last_line.is_empty() && !last_line.starts_with("//") && !last_line.ends_with("*/")
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn fmt_top_item(&mut self, item: &TopItem) {
        self.push_indent();
        match item {
            TopItem::Import {
                module,
                names,
                span: _,
            } => {
                let _ = write!(self.out, "import {module}");
                if !names.is_empty() {
                    self.out.push_str("::{");
                    self.out.push_str(&names.join(", "));
                    self.out.push('}');
                }
                self.out.push(';');
            }
            TopItem::Const {
                name,
                ty,
                value,
                span: _,
            } => {
                if self.is_pub(DeclNamespace::Constant, name) {
                    self.out.push_str("pub ");
                }
                let _ = write!(self.out, "const {name}: ");
                self.fmt_type(ty);
                self.out.push_str(" = ");
                self.fmt_expr(value, 0, false);
                self.out.push(';');
            }
            TopItem::Struct(s) => self.fmt_struct(s),
            TopItem::Enum(e) => self.fmt_enum(e),
            TopItem::Fn(f) => self.fmt_fn(f),
            TopItem::TapesGroup {
                name,
                decls,
                span,
            } => {
                if self.is_pub(DeclNamespace::Tapes, name) {
                    self.out.push_str("pub ");
                }
                let _ = write!(self.out, "tapes {name} ");
                self.fmt_tape_decls_block(decls, span.end);
            }
            TopItem::Effect(h) => self.fmt_effect(h),
            TopItem::Law(l) => {
                if self.is_pub(DeclNamespace::Law, &l.name) {
                    self.out.push_str("pub ");
                }
                self.fmt_law(l);
            }
            TopItem::Mapping(m) => self.fmt_mapping(m),
            TopItem::TokensGroup {
                name,
                entries,
                span,
            } => {
                if self.is_pub(DeclNamespace::Tokens, name) {
                    self.out.push_str("pub ");
                }
                let _ = writeln!(self.out, "tokens {name} {{");
                self.indent += 1;
                for entry in entries {
                    let esp = match entry {
                        TokenGroupEntry::Spread { span: s, .. } => *s,
                        TokenGroupEntry::Token(t) => t.span,
                    };
                    self.emit_comments_before(esp.start, false);
                    self.push_indent();
                    match entry {
                        TokenGroupEntry::Spread { group, span: _ } => {
                            let _ = write!(self.out, "..{group},");
                        }
                        TokenGroupEntry::Token(tok) => {
                            self.fmt_token_decl(tok, false);
                            self.out.push(',');
                        }
                    }
                    self.out.push('\n');
                }
                self.emit_comments_before(span.end, false);
                self.indent -= 1;
                self.push_indent();
                self.out.push('}');
            }
            TopItem::Grammar(g) => self.fmt_grammar(g),
            TopItem::Machine(m) => self.fmt_machine(m),
            TopItem::Query(q) => self.fmt_query(q),
        }
    }

    fn fmt_type_params(&mut self, tps: &[String]) {
        if !tps.is_empty() {
            self.out.push('<');
            self.out.push_str(&tps.join(", "));
            self.out.push('>');
        }
    }

    fn fmt_struct(&mut self, s: &StructDecl) {
        if self.is_pub(DeclNamespace::Type, &s.name) {
            self.out.push_str("pub ");
        }
        match s.linearity {
            Linearity::Copyable => {}
            Linearity::Affine => self.out.push_str("affine "),
            Linearity::Linear => self.out.push_str("linear "),
        }
        let _ = write!(self.out, "struct {}", s.name);
        self.fmt_type_params(&s.type_params);
        if s.fields.is_empty() && !self.has_comments_before(s.span.end) {
            self.out.push_str(" {}");
            return;
        }
        self.out.push_str(" {\n");
        self.indent += 1;
        for f in &s.fields {
            self.emit_comments_before(f.span.start, false);
            self.push_indent();
            let _ = write!(self.out, "{}: ", f.name);
            self.fmt_type(&f.ty);
            self.out.push_str(",\n");
        }
        self.emit_comments_before(s.span.end, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    fn fmt_enum(&mut self, e: &EnumDecl) {
        if self.is_pub(DeclNamespace::Type, &e.name) {
            self.out.push_str("pub ");
        }
        let _ = write!(self.out, "enum {}", e.name);
        self.fmt_type_params(&e.type_params);
        if e.variants.is_empty() && !self.has_comments_before(e.span.end) {
            self.out.push_str(" {}");
            return;
        }
        self.out.push_str(" {\n");
        self.indent += 1;
        for v in &e.variants {
            self.emit_comments_before(v.span.start, false);
            self.push_indent();
            self.fmt_variant_decl(v);
            self.out.push_str(",\n");
        }
        self.emit_comments_before(e.span.end, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    fn fmt_variant_decl(&mut self, v: &VariantDecl) {
        if v.is_terminal {
            self.out.push_str("terminal ");
        }
        self.out.push_str(&v.name);
        match &v.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(tys) => {
                self.out.push('(');
                for (i, ty) in tys.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_type(ty);
                }
                self.out.push(')');
            }
            VariantKind::Struct(fields) => {
                self.out.push_str(" { ");
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, "{}: ", f.name);
                    self.fmt_type(&f.ty);
                }
                self.out.push_str(" }");
            }
        }
    }

    fn fmt_fn(&mut self, f: &FnDecl) {
        if let Some(dec) = &f.decreases {
            self.out.push_str("#[decreases(");
            self.fmt_expr(dec, 0, false);
            self.out.push_str(")]\n");
            self.push_indent();
        }
        if self.is_pub(DeclNamespace::Value, &f.name) {
            self.out.push_str("pub ");
        }
        if f.is_partial {
            self.out.push_str("partial ");
        }
        let _ = write!(self.out, "fn {}", f.name);
        self.fmt_type_params(&f.type_params);
        self.out.push('(');
        self.fmt_params(&f.params);
        self.out.push_str(") -> ");
        self.fmt_type(&f.ret_ty);
        if let Some(req) = &f.requires {
            self.out.push_str(" requires ");
            self.fmt_expr(req, 0, true);
        }
        self.out.push(' ');
        self.fmt_block_expr(&f.body, f.span.end);
    }

    fn fmt_params(&mut self, params: &[Param]) {
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            let _ = write!(self.out, "{}: ", p.name);
            self.fmt_type(&p.ty);
        }
    }

    fn fmt_tape_decls_block(&mut self, decls: &[TapeDecl], end_byte: usize) {
        if decls.is_empty() && !self.has_comments_before(end_byte) {
            self.out.push_str("{}");
            return;
        }
        self.out.push_str("{\n");
        self.indent += 1;
        for decl in decls {
            let dsp = match decl {
                TapeDecl::Field { span, .. } | TapeDecl::Spread { span, .. } => *span,
            };
            self.emit_comments_before(dsp.start, false);
            self.push_indent();
            match decl {
                TapeDecl::Field {
                    name,
                    readonly,
                    ty,
                    span: _,
                } => {
                    if *readonly {
                        self.out.push_str("readonly ");
                    }
                    let _ = write!(self.out, "{name}: ");
                    self.fmt_type(ty);
                    self.out.push_str(",\n");
                }
                TapeDecl::Spread { group, span: _ } => {
                    let _ = writeln!(self.out, "..{group},");
                }
            }
        }
        self.emit_comments_before(end_byte, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    fn fmt_effect(&mut self, h: &HookDecl) {
        if self.is_pub(DeclNamespace::Effect, &h.name) {
            self.out.push_str("pub ");
        }
        let _ = writeln!(self.out, "effect {} {{", h.name);
        self.indent += 1;
        for f in &h.fns {
            self.emit_comments_before(f.span.start, false);
            self.push_indent();
            self.fmt_hook_fn(f);
            self.out.push('\n');
        }
        for l in &h.laws {
            self.emit_comments_before(l.span.start, false);
            self.push_indent();
            self.fmt_law(l);
            self.out.push('\n');
        }
        self.emit_comments_before(h.span.end, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    fn fmt_hook_fn(&mut self, f: &HookFnSig) {
        let _ = write!(self.out, "fn {}(", f.name);
        self.fmt_params(&f.params);
        self.out.push_str(") -> ");
        self.fmt_type(&f.ret_ty);
        self.out.push(';');
    }

    fn fmt_law(&mut self, l: &LawDecl) {
        let _ = write!(self.out, "law {}: ", l.name);
        match &l.body {
            LawBody::Expr(e) => self.fmt_expr(e, 0, false),
            LawBody::ForallVal { params, body } => {
                self.out.push_str("forall ");
                self.fmt_params(params);
                self.out.push_str(". ");
                self.fmt_expr(body, 0, false);
            }
            LawBody::Steps {
                s1,
                s2,
                machine,
                kind,
                body,
            } => {
                let _ = write!(self.out, "forall [{s1}, {s2}] in {machine}::{kind}. ");
                self.fmt_expr(body, 0, false);
            }
            LawBody::Runs {
                first,
                mid,
                last,
                machine,
                kind,
                body,
            } => {
                if let Some(m) = mid {
                    let _ = write!(
                        self.out,
                        "forall [{first}, {m} @ .., {last}] in {machine}::{kind}. "
                    );
                } else {
                    let _ = write!(self.out, "forall [{first}, .., {last}] in {machine}::{kind}. ");
                }
                self.fmt_expr(body, 0, false);
            }
        }
        self.out.push(';');
    }

    fn fmt_mapping(&mut self, m: &MappingDecl) {
        if self.is_pub(DeclNamespace::Mapping, &m.name) {
            self.out.push_str("pub ");
        }
        let _ = write!(self.out, "mapping {}: ", m.name);
        self.fmt_type(&m.src_ty);
        self.out.push_str(" <-> ");
        self.fmt_type(&m.dst_ty);
        self.out.push_str(" {\n");
        self.indent += 1;
        for arm in &m.arms {
            self.emit_comments_before(arm.span.start, false);
            self.push_indent();
            self.fmt_mapping_arm(arm);
            self.out.push_str(",\n");
        }
        self.emit_comments_before(m.span.end, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    fn fmt_mapping_arm(&mut self, arm: &MappingArm) {
        self.fmt_pat(&arm.lhs);
        self.out.push_str(" <-> ");
        self.fmt_pat(&arm.rhs);
    }

    fn fmt_token_decl(&mut self, tok: &TokenDecl, inline_kw: bool) {
        for attr in &tok.attrs {
            match attr {
                AttrItem::Skip => self.out.push_str("#[skip] "),
                AttrItem::Highlight(scope) => {
                    let _ = write!(self.out, "#[highlight({scope})] ");
                }
            }
        }
        if inline_kw {
            self.out.push_str("token ");
        }
        self.out.push_str(&tok.name);
        if let Some(ty) = &tok.ty {
            self.out.push_str(": ");
            self.fmt_type(ty);
        }
        self.out.push_str(" = ");
        self.fmt_str_lit(&tok.pattern);
    }

    fn fmt_grammar(&mut self, g: &GrammarDeclBlock) {
        if self.is_pub(DeclNamespace::Grammar, &g.name) {
            self.out.push_str("pub ");
        }
        let _ = writeln!(self.out, "grammar {}: {} <-> {} {{", g.name, g.source, g.ast_ty);
        self.indent += 1;
        for item in &g.items {
            self.fmt_grammar_item_decl(item);
        }
        self.emit_comments_before(g.span.end, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn fmt_grammar_item_decl(&mut self, item: &GrammarItemDecl) {
        let sp = match item {
            GrammarItemDecl::InlineToken(t) => t.span,
            GrammarItemDecl::Precedence { span, .. }
            | GrammarItemDecl::Rule { span, .. }
            | GrammarItemDecl::NonTermBlock { span, .. } => *span,
        };
        self.emit_comments_before(sp.start, false);
        self.push_indent();
        match item {
            GrammarItemDecl::InlineToken(tok) => {
                self.fmt_token_decl(tok, true);
                self.out.push_str(";\n");
            }
            GrammarItemDecl::Precedence { levels, span } => {
                self.fmt_precedence_block(levels, span.end);
                self.out.push('\n');
            }
            GrammarItemDecl::Rule {
                items,
                rhs,
                guard,
                span: _,
            } => {
                for (i, gi) in items.iter().enumerate() {
                    if i > 0 {
                        self.out.push(' ');
                    }
                    self.fmt_grammar_item(gi);
                }
                if !items.is_empty() {
                    self.out.push(' ');
                }
                self.out.push_str("<-> ");
                self.fmt_grammar_rhs(rhs);
                if let Some(g) = guard {
                    self.out.push_str(" where { ");
                    self.fmt_grammar_guard(g);
                    self.out.push_str(" }");
                }
                self.out.push_str(";\n");
            }
            GrammarItemDecl::NonTermBlock {
                name,
                params,
                ast_ty,
                items,
                span,
            } => {
                self.out.push_str(name);
                if !params.is_empty() {
                    self.out.push('(');
                    self.fmt_params(params);
                    self.out.push(')');
                }
                if ast_ty != name {
                    let _ = write!(self.out, " -> {ast_ty}");
                }
                self.out.push_str(" {\n");
                self.indent += 1;
                for sub in items {
                    self.fmt_grammar_item_decl(sub);
                }
                self.emit_comments_before(span.end, false);
                self.indent -= 1;
                self.push_indent();
                self.out.push_str("}\n");
            }
        }
    }

    fn fmt_precedence_block(&mut self, levels: &[PrecLevel], end_byte: usize) {
        self.out.push_str("precedence {\n");
        self.indent += 1;
        for lvl in levels {
            self.emit_comments_before(lvl.span.start, false);
            self.push_indent();
            match lvl.assoc {
                Assoc::Left => self.out.push_str("left "),
                Assoc::Right => self.out.push_str("right "),
                Assoc::NonAssoc => self.out.push_str("non_assoc "),
            }
            for (i, (en, vn)) in lvl.ctors.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(", ");
                }
                let _ = write!(self.out, "{en}::{vn}");
            }
            self.out.push_str(";\n");
        }
        self.emit_comments_before(end_byte, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn fmt_grammar_item(&mut self, gi: &GrammarItem) {
        match gi {
            GrammarItem::Lit(lit) => self.fmt_str_lit(lit),
            GrammarItem::TokCap { tok_name, var } => {
                let _ = write!(self.out, "{tok_name}({var})");
            }
            GrammarItem::TokVariant {
                enum_name,
                variant,
                vars,
            } => {
                let _ = write!(self.out, "{enum_name}::{variant}");
                if !vars.is_empty() {
                    let _ = write!(self.out, "({})", vars.join(", "));
                }
            }
            GrammarItem::ByteRead {
                var,
                kind,
                len_expr,
            } => {
                let prim = match kind {
                    ByteReadKind::U8 => "u8",
                    ByteReadKind::U16Be => "u16_be",
                    ByteReadKind::U16Le => "u16_le",
                    ByteReadKind::U32Be => "u32_be",
                    ByteReadKind::U32Le => "u32_le",
                    ByteReadKind::Take => "take",
                };
                let _ = write!(self.out, "{var}:Bytes::{prim}");
                if let Some(len) = len_expr {
                    self.out.push('(');
                    self.fmt_expr(len, 0, false);
                    self.out.push(')');
                }
            }
            GrammarItem::NonTerm(var) => self.out.push_str(var),
            GrammarItem::TypedNonTerm {
                var,
                nonterm,
                args,
                repeat,
            } => match repeat {
                GrammarRepeat::Sep0(sep) => {
                    let _ = write!(self.out, "{var}:{{{nonterm} ");
                    self.fmt_str_lit(sep);
                    self.out.push_str("}*");
                }
                GrammarRepeat::Sep1(sep) => {
                    let _ = write!(self.out, "{var}:{{{nonterm} ");
                    self.fmt_str_lit(sep);
                    self.out.push_str("}+");
                }
                GrammarRepeat::One
                | GrammarRepeat::Opt
                | GrammarRepeat::Many0
                | GrammarRepeat::Many1 => {
                    let _ = write!(self.out, "{var}:{nonterm}");
                    if !args.is_empty() {
                        self.out.push('(');
                        for (i, a) in args.iter().enumerate() {
                            if i > 0 {
                                self.out.push_str(", ");
                            }
                            self.fmt_expr(a, 0, false);
                        }
                        self.out.push(')');
                    }
                    match repeat {
                        GrammarRepeat::Opt => self.out.push('?'),
                        GrammarRepeat::Many0 => self.out.push('*'),
                        GrammarRepeat::Many1 => self.out.push('+'),
                        GrammarRepeat::One | GrammarRepeat::Sep0(_) | GrammarRepeat::Sep1(_) => {}
                    }
                }
            },
        }
    }

    fn fmt_grammar_rhs(&mut self, rhs: &GrammarRhs) {
        match rhs {
            GrammarRhs::Ctor {
                enum_name,
                variant,
                args,
            } => {
                let _ = write!(self.out, "{enum_name}::{variant}({})", args.join(", "));
            }
            GrammarRhs::UnitCtor { enum_name, variant } => {
                let _ = write!(self.out, "{enum_name}::{variant}");
            }
            GrammarRhs::BracketVar(var) => self.out.push_str(var),
        }
    }

    fn fmt_grammar_guard(&mut self, mut expr: &Expr) {
        let mut first = true;
        while let Expr::Let {
            pat,
            ty,
            value,
            body,
            span: _,
        } = expr
        {
            if !first {
                self.out.push(' ');
            }
            first = false;
            self.out.push_str("let ");
            self.fmt_pat(pat);
            if let Some(t) = ty {
                self.out.push_str(": ");
                self.fmt_type(t);
            }
            self.out.push_str(" = ");
            self.fmt_expr(value, 0, false);
            self.out.push(';');
            expr = body;
        }
        if !first {
            self.out.push(' ');
        }
        self.out.push_str("requires ");
        self.fmt_expr(expr, 0, false);
        self.out.push(';');
    }

    fn fmt_machine(&mut self, m: &MachineDecl) {
        if self.is_pub(DeclNamespace::Machine, &m.name) {
            self.out.push_str("pub ");
        }
        let _ = write!(self.out, "machine {}", m.name);
        if !m.hooks.is_empty() {
            let _ = write!(self.out, "[{}]", m.hooks.join(", "));
        }
        if let Some(base) = &m.refines {
            let _ = write!(self.out, " refines {base}");
        }
        if let Some(ev) = &m.emits {
            self.out.push_str(" emits ");
            self.fmt_type(ev);
        }
        self.out.push_str(" {\n");
        self.indent += 1;
        for (idx, item) in m.items.iter().enumerate() {
            let sp = match item {
                MachineItem::Tapes(_, s)
                | MachineItem::States(_, s)
                | MachineItem::RemoveRule(_, s) => *s,
                MachineItem::Rule(r) => r.span,
            };
            self.emit_comments_before(sp.start, idx > 0);
            if idx > 0 && self.prev_line_was_non_comment() {
                self.ensure_blank_line();
            }
            self.push_indent();
            match item {
                MachineItem::Tapes(decls, s) => {
                    self.out.push_str("tapes ");
                    self.fmt_tape_decls_block(decls, s.end);
                    self.out.push('\n');
                }
                MachineItem::States(variants, s) => {
                    self.out.push_str("states {\n");
                    self.indent += 1;
                    for v in variants {
                        self.emit_comments_before(v.span.start, false);
                        self.push_indent();
                        self.fmt_variant_decl(v);
                        self.out.push_str(",\n");
                    }
                    self.emit_comments_before(s.end, false);
                    self.indent -= 1;
                    self.push_indent();
                    self.out.push_str("}\n");
                }
                MachineItem::RemoveRule(rname, _) => {
                    let _ = writeln!(self.out, "remove rule {rname};");
                }
                MachineItem::Rule(rule) => {
                    self.fmt_rule(rule);
                    self.out.push('\n');
                }
            }
        }
        self.emit_comments_before(m.span.end, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    fn fmt_rule(&mut self, rule: &RuleDecl) {
        if rule.is_override {
            self.out.push_str("override ");
        }
        let _ = write!(self.out, "rule {}", rule.name);
        if rule.has_input_parens || rule.input.is_some() {
            self.out.push('(');
            let mut first = true;
            if let Some((pname, pty)) = &rule.input {
                first = false;
                let _ = write!(self.out, "{pname}: ");
                self.fmt_type(pty);
            }
            for (pname, pty) in &rule.extra_inputs {
                if !first {
                    self.out.push_str(", ");
                }
                first = false;
                let _ = write!(self.out, "{pname}: ");
                self.fmt_type(pty);
            }
            self.out.push(')');
        }
        if let Some(st) = &rule.state_trans {
            self.out.push_str(": ");
            self.fmt_state_trans(st);
        }
        if let Some(ret) = &rule.ret_ty {
            self.out.push_str(" -> ");
            self.fmt_type(ret);
        }
        if rule.diffs.is_empty() {
            self.out.push_str(" {}");
        } else {
            self.out.push_str(" {\n");
            self.indent += 1;
            for diff in &rule.diffs {
                self.emit_comments_before(diff.span.start, false);
                self.push_indent();
                self.fmt_tape_diff(diff);
                self.out.push_str(",\n");
            }
            self.indent -= 1;
            self.push_indent();
            self.out.push('}');
        }
        if !rule.where_clauses.is_empty() || rule.ret_expr.is_some() {
            self.out.push_str(" where {\n");
            self.indent += 1;
            for clause in &rule.where_clauses {
                let csp = match clause {
                    WhereClause::Requires(_, s)
                    | WhereClause::Let(_, _, s)
                    | WhereClause::Emit(_, s) => *s,
                };
                self.emit_comments_before(csp.start, false);
                self.push_indent();
                match clause {
                    WhereClause::Requires(e, _) => {
                        self.out.push_str("requires ");
                        self.fmt_expr(e, 0, false);
                        self.out.push_str(";\n");
                    }
                    WhereClause::Let(Pat::Wild(_), Expr::Discard(inner, _), _) => {
                        self.out.push_str("discard(");
                        self.fmt_expr(inner, 0, false);
                        self.out.push_str(");\n");
                    }
                    WhereClause::Let(p, e, _) => {
                        self.out.push_str("let ");
                        self.fmt_pat(p);
                        self.out.push_str(" = ");
                        self.fmt_expr(e, 0, false);
                        self.out.push_str(";\n");
                    }
                    WhereClause::Emit(e, _) => {
                        self.out.push_str("emit ");
                        self.fmt_expr(e, 0, false);
                        self.out.push_str(";\n");
                    }
                }
            }
            if let Some(ret) = &rule.ret_expr {
                self.emit_comments_before(ret.span().start, false);
                self.push_indent();
                self.fmt_expr(ret, 0, false);
                self.out.push('\n');
            }
            self.emit_comments_before(rule.span.end, false);
            self.indent -= 1;
            self.push_indent();
            self.out.push('}');
        }
    }

    fn fmt_state_trans(&mut self, st: &StateTrans) {
        self.fmt_state_pat(&st.from);
        self.out.push_str(" -> ");
        self.fmt_state_expr(&st.to);
    }

    fn fmt_state_pat(&mut self, sp: &StatePat) {
        match sp {
            StatePat::Unit(name) => self.out.push_str(name),
            StatePat::Tuple(name, args) => {
                let _ = write!(self.out, "{name}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_pat(a);
                }
                self.out.push(')');
            }
            StatePat::Struct(name, fields) => {
                let _ = write!(self.out, "{name} {{ ");
                self.fmt_field_pats(fields);
                self.out.push_str(" }");
            }
        }
    }

    fn fmt_state_expr(&mut self, se: &StateExpr) {
        match se {
            StateExpr::Unit(name) => self.out.push_str(name),
            StateExpr::Tuple(name, args) => {
                let _ = write!(self.out, "{name}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_expr(a, 0, false);
                }
                self.out.push(')');
            }
            StateExpr::Struct(name, fields) => {
                let _ = write!(self.out, "{name} {{ ");
                self.fmt_field_inits_inline(fields);
                self.out.push_str(" }");
            }
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.out.push_str("if ");
                self.fmt_expr(cond, 0, true);
                self.out.push_str(" { ");
                self.fmt_state_expr(then_st);
                self.out.push_str(" } else ");
                if matches!(else_st.as_ref(), StateExpr::If { .. }) {
                    self.fmt_state_expr(else_st);
                } else {
                    self.out.push_str("{ ");
                    self.fmt_state_expr(else_st);
                    self.out.push_str(" }");
                }
            }
            StateExpr::Match { scrutinee, arms } => {
                self.out.push_str("match ");
                self.fmt_expr(scrutinee, 0, true);
                self.out.push_str(" { ");
                for (i, (p, s)) in arms.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_pat(p);
                    self.out.push_str(" => ");
                    self.fmt_state_expr(s);
                }
                self.out.push_str(" }");
            }
        }
    }

    fn fmt_tape_diff(&mut self, diff: &TapeDiff) {
        let _ = write!(self.out, "{}: ", diff.tape);
        self.fmt_pat(&diff.pat);
        if let Some(after) = &diff.after {
            self.out.push_str(" => ");
            self.fmt_expr(after, 0, false);
        }
    }

    fn fmt_query(&mut self, q: &QueryDecl) {
        if self.is_pub(DeclNamespace::Query, &q.name) {
            self.out.push_str("pub ");
        }
        let _ = write!(self.out, "query {}(", q.name);
        self.fmt_params(&q.params);
        self.out.push_str(") -> ");
        self.fmt_type(&q.ret_ty);
        self.out.push(' ');
        self.fmt_block_expr(&q.body, q.span.end);
    }

    fn fmt_test(&mut self, t: &TestDecl) {
        self.push_indent();
        let _ = write!(self.out, "test {}", t.name);
        self.fmt_opt_hook_binds(&t.hook_binds);
        self.out.push(' ');
        self.fmt_block_expr(&t.body, t.span.end);
    }

    fn fmt_opt_hook_binds(&mut self, binds: &[HookBind]) {
        if binds.is_empty() {
            return;
        }
        self.out.push_str(" with {\n");
        self.indent += 1;
        for b in binds {
            self.emit_comments_before(b.span.start, false);
            self.push_indent();
            let _ = write!(self.out, "{}::{}(", b.hook, b.op);
            for (i, a) in b.args.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(", ");
                }
                self.fmt_expr(a, 0, false);
            }
            self.out.push_str(") => ");
            self.fmt_expr(&b.result, 0, false);
            self.out.push_str(",\n");
        }
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn fmt_type(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Unit => self.out.push_str("Unit"),
            TypeExpr::Bool => self.out.push_str("Bool"),
            TypeExpr::U8 => self.out.push_str("U8"),
            TypeExpr::U16 => self.out.push_str("U16"),
            TypeExpr::U32 => self.out.push_str("U32"),
            TypeExpr::U64 => self.out.push_str("U64"),
            TypeExpr::I64 => self.out.push_str("I64"),
            TypeExpr::U256 => self.out.push_str("U256"),
            TypeExpr::Int => self.out.push_str("Int"),
            TypeExpr::Str => self.out.push_str("Str"),
            TypeExpr::Bytes => self.out.push_str("Bytes"),
            TypeExpr::Option(t) => {
                self.out.push_str("Option<");
                self.fmt_type(t);
                self.out.push('>');
            }
            TypeExpr::Result(ok, err) => {
                self.out.push_str("Result<");
                self.fmt_type(ok);
                self.out.push_str(", ");
                self.fmt_type(err);
                self.out.push('>');
            }
            TypeExpr::List(t) => {
                self.out.push_str("List<");
                self.fmt_type(t);
                self.out.push('>');
            }
            TypeExpr::Trace(t) => {
                self.out.push_str("Trace<");
                self.fmt_type(t);
                self.out.push('>');
            }
            TypeExpr::Map(k, v) => {
                self.out.push_str("Map<");
                self.fmt_type(k);
                self.out.push_str(", ");
                self.fmt_type(v);
                self.out.push('>');
            }
            TypeExpr::Set(t) => {
                self.out.push_str("Set<");
                self.fmt_type(t);
                self.out.push('>');
            }
            TypeExpr::Pool(t) => {
                self.out.push_str("Pool<");
                self.fmt_type(t);
                self.out.push('>');
            }
            TypeExpr::Tuple(_, _, _) => {
                self.out.push('(');
                let mut cur = ty;
                let mut first = true;
                while let TypeExpr::Tuple(a, b, more) = cur {
                    if !first {
                        self.out.push_str(", ");
                    }
                    first = false;
                    self.fmt_type(a);
                    if *more {
                        cur = b;
                    } else {
                        self.out.push_str(", ");
                        self.fmt_type(b);
                        break;
                    }
                }
                self.out.push(')');
            }
            TypeExpr::Named(name, args) => {
                self.out.push_str(name);
                if !args.is_empty() {
                    self.out.push('<');
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            self.out.push_str(", ");
                        }
                        self.fmt_type(a);
                    }
                    self.out.push('>');
                }
            }
        }
    }

    fn fmt_field_pats(&mut self, fields: &[FieldPat]) {
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            match f {
                FieldPat::Named(name, pat) => {
                    let _ = write!(self.out, "{name}: ");
                    self.fmt_pat(pat);
                }
                FieldPat::Shorthand(name) => self.out.push_str(name),
                FieldPat::Rest => self.out.push_str(".."),
            }
        }
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn fmt_pat(&mut self, pat: &Pat) {
        self.fmt_pat_inner(pat, false);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive surface pattern printer over every Pat variant"
    )]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn fmt_pat_inner(&mut self, pat: &Pat, in_at_or_atom: bool) {
        match pat {
            Pat::Wild(_) => self.out.push('_'),
            Pat::Int(n, _) => {
                let _ = write!(self.out, "{n}");
            }
            Pat::BigInt(n, _) => {
                let _ = write!(self.out, "{n}");
            }
            Pat::Bool(b, _) => self.out.push_str(if *b { "true" } else { "false" }),
            Pat::Str(s, _) => self.fmt_str_lit(s),
            Pat::Var(v, _) => self.out.push_str(v),
            Pat::At(v, inner, _) => {
                let _ = write!(self.out, "{v} @ ");
                self.fmt_pat_inner(inner, true);
            }
            Pat::Or(a, b, _) => {
                if in_at_or_atom {
                    self.out.push('(');
                }
                self.fmt_pat_inner(a, false);
                self.out.push_str(" | ");
                self.fmt_pat_inner(b, false);
                if in_at_or_atom {
                    self.out.push(')');
                }
            }
            Pat::Some(p, _) => {
                self.out.push_str("Option::Some(");
                self.fmt_pat(p);
                self.out.push(')');
            }
            Pat::None(_) => self.out.push_str("Option::None"),
            Pat::Ok(p, _) => {
                self.out.push_str("Result::Ok(");
                self.fmt_pat(p);
                self.out.push(')');
            }
            Pat::Err(p, _) => {
                self.out.push_str("Result::Err(");
                self.fmt_pat(p);
                self.out.push(')');
            }
            Pat::Tuple(..) => {
                self.out.push('(');
                if let Some(elems) = flatten_pat_tuple(pat) {
                    for (i, e) in elems.iter().enumerate() {
                        if i > 0 {
                            self.out.push_str(", ");
                        }
                        self.fmt_pat(e);
                    }
                }
                self.out.push(')');
            }
            Pat::Ctor {
                enum_name,
                variant,
                args,
                span: _,
            } => {
                let _ = write!(self.out, "{enum_name}::{variant}");
                if !args.is_empty() {
                    self.out.push('(');
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            self.out.push_str(", ");
                        }
                        self.fmt_pat(a);
                    }
                    self.out.push(')');
                }
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                span: _,
            } => {
                let _ = write!(self.out, "{enum_name}::{variant} {{ ");
                self.fmt_field_pats(fields);
                self.out.push_str(" }");
            }
            Pat::Struct {
                name,
                fields,
                span: _,
            } => {
                if let Some(n) = name {
                    let _ = write!(self.out, "{n} ");
                }
                self.out.push_str("{ ");
                self.fmt_field_pats(fields);
                self.out.push_str(" }");
            }
            Pat::Bits(bfs, _) => {
                self.out.push_str("bits![");
                for (i, bf) in bfs.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    match bf {
                        BitField::Lit {
                            value,
                            width,
                            span: _,
                        } => {
                            let _ = write!(self.out, "{value}:{width}");
                        }
                        BitField::Var {
                            name,
                            width,
                            span: _,
                        } => {
                            let _ = write!(self.out, "{name}:{width}");
                        }
                    }
                }
                self.out.push(']');
            }
            Pat::ListEmpty(_) => self.out.push_str("[]"),
            Pat::ListSingle(p, _) => {
                self.out.push('[');
                self.fmt_pat(p);
                self.out.push(']');
            }
            Pat::ListCons { .. } => self.fmt_list_cons_pat(pat),
        }
    }

    fn fmt_list_cons_pat(&mut self, pat: &Pat) {
        self.out.push('[');
        let mut cur = pat;
        let mut first = true;
        loop {
            match cur {
                Pat::ListCons { head, tail, .. } => {
                    if !first {
                        self.out.push_str(", ");
                    }
                    first = false;
                    self.fmt_pat(head);
                    cur = tail;
                }
                Pat::ListSingle(last, _) => {
                    if !first {
                        self.out.push_str(", ");
                    }
                    self.fmt_pat(last);
                    break;
                }
                Pat::Wild(_) => {
                    if !first {
                        self.out.push_str(", ");
                    }
                    self.out.push_str("..");
                    break;
                }
                Pat::Var(rest, _) => {
                    if !first {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, "{rest} @ ..");
                    break;
                }
                Pat::ListEmpty(_) => break,
                other => {
                    if !first {
                        self.out.push_str(", ");
                    }
                    self.fmt_pat(other);
                    break;
                }
            }
        }
        self.out.push(']');
    }

    fn fmt_block_expr(&mut self, expr: &Expr, end_byte: usize) {
        self.out.push_str("{\n");
        self.indent += 1;
        self.fmt_block_body(expr);
        self.emit_comments_before(end_byte, false);
        self.indent -= 1;
        self.push_indent();
        self.out.push('}');
    }

    fn fmt_block_body(&mut self, mut expr: &Expr) {
        loop {
            match expr {
                Expr::Let {
                    pat: Pat::Wild(_),
                    ty: None,
                    value,
                    body,
                    span,
                } if matches!(value.as_ref(), Expr::Discard(_, _)) => {
                    self.emit_comments_before(span.start, false);
                    self.push_indent();
                    if let Expr::Discard(inner, _) = value.as_ref() {
                        self.out.push_str("discard(");
                        self.fmt_expr(inner, 0, false);
                        self.out.push_str(");\n");
                    }
                    expr = body;
                }
                Expr::Let {
                    pat,
                    ty,
                    value,
                    body,
                    span,
                } => {
                    self.emit_comments_before(span.start, false);
                    self.push_indent();
                    self.out.push_str("let ");
                    self.fmt_pat(pat);
                    if let Some(t) = ty {
                        self.out.push_str(": ");
                        self.fmt_type(t);
                    }
                    self.out.push_str(" = ");
                    self.fmt_expr(value, 0, false);
                    self.out.push_str(";\n");
                    expr = body;
                }
                Expr::Assert {
                    cond,
                    rest: Some(rest),
                    span,
                } => {
                    self.emit_comments_before(span.start, false);
                    self.push_indent();
                    self.out.push_str("assert(");
                    self.fmt_expr(cond, 0, false);
                    self.out.push_str(");\n");
                    expr = rest;
                }
                _ => {
                    self.emit_comments_before(expr.span().start, false);
                    self.push_indent();
                    self.fmt_expr(expr, 0, false);
                    self.out.push('\n');
                    break;
                }
            }
        }
    }

    fn has_comments_before(&self, byte_offset: usize) -> bool {
        self.next_comment < self.comments.len()
            && self.comments[self.next_comment].span.start < byte_offset
    }

    fn fmt_field_inits_inline(&mut self, fields: &[(String, Expr)]) {
        for (i, (k, v)) in fields.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            let _ = write!(self.out, "{k}: ");
            self.fmt_expr(v, 0, false);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive precedence-aware expression printer over every Expr variant"
    )]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn fmt_expr(&mut self, expr: &Expr, min_bp: u8, no_struct_brace: bool) {
        self.emit_inline_comments_before(expr.span().start);
        match expr {
            Expr::Unconstrained(ty, _) => {
                self.out.push_str("unconstrained<");
                self.fmt_type(ty);
                self.out.push_str(">()");
            }
            Expr::Unit(_) => self.out.push_str("()"),
            Expr::Int(n, _) => {
                if *n < 0 {
                    let _ = write!(self.out, "({n})");
                } else {
                    let _ = write!(self.out, "{n}");
                }
            }
            Expr::BigInt(n, _) => {
                let _ = write!(self.out, "{n}");
            }
            Expr::Bool(b, _) => self.out.push_str(if *b { "true" } else { "false" }),
            Expr::Str(s, _) => self.fmt_str_lit(s),
            Expr::Var(v, _) => self.out.push_str(v),
            Expr::Tuple(..) => {
                self.out.push('(');
                if let Some(elems) = flatten_expr_tuple(expr) {
                    for (i, e) in elems.iter().enumerate() {
                        if i > 0 {
                            self.out.push_str(", ");
                        }
                        self.fmt_expr(e, 0, false);
                    }
                }
                self.out.push(')');
            }
            Expr::Forall {
                var,
                list_id,
                pred,
                span: _,
            } => {
                let _ = write!(self.out, "(forall {var} in {list_id}. ");
                self.fmt_expr(pred, 0, false);
                self.out.push(')');
            }
            Expr::Exists {
                var,
                list_id,
                pred,
                span: _,
            } => {
                let _ = write!(self.out, "(exists {var} in {list_id}. ");
                self.fmt_expr(pred, 0, false);
                self.out.push(')');
            }
            Expr::Some(e, _) => {
                self.out.push_str("Option::Some(");
                self.fmt_expr(e, 0, false);
                self.out.push(')');
            }
            Expr::None(_) => self.out.push_str("Option::None"),
            Expr::Ok(e, _) => {
                self.out.push_str("Result::Ok(");
                self.fmt_expr(e, 0, false);
                self.out.push(')');
            }
            Expr::Err(e, _) => {
                self.out.push_str("Result::Err(");
                self.fmt_expr(e, 0, false);
                self.out.push(')');
            }
            Expr::MachineInit {
                machine,
                fields,
                hook_binds,
                span: _,
            } => {
                let _ = write!(self.out, "{machine}::init({{ ");
                self.fmt_field_inits_inline(fields);
                self.out.push_str(" })");
                self.fmt_opt_hook_binds(hook_binds);
            }
            Expr::MachineRun {
                machine,
                fields,
                handle_arms,
                hook_binds,
                span: _,
            } => {
                let _ = write!(self.out, "{machine}::run({{ ");
                self.fmt_field_inits_inline(fields);
                self.out.push_str(" })");
                if !handle_arms.is_empty() {
                    self.out.push_str(" handle {\n");
                    self.indent += 1;
                    for arm in handle_arms {
                        self.emit_comments_before(arm.span.start, false);
                        self.push_indent();
                        self.fmt_handle_arm(arm);
                        self.out.push_str(",\n");
                    }
                    self.indent -= 1;
                    self.push_indent();
                    self.out.push('}');
                }
                self.fmt_opt_hook_binds(hook_binds);
            }
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                span: _,
            } => {
                self.out.push_str("List::fold(");
                self.fmt_expr(list, 0, false);
                self.out.push_str(", ");
                self.fmt_expr(init, 0, false);
                let _ = write!(self.out, ", |{acc_var}, {elem_var}| ");
                self.fmt_expr(body, 0, false);
                self.out.push(')');
            }
            Expr::QualCall {
                ns,
                op,
                args,
                span: _,
            } => {
                let _ = write!(self.out, "{ns}::{op}");
                if let Some(xs) = args {
                    self.out.push('(');
                    for (i, a) in xs.iter().enumerate() {
                        if i > 0 {
                            self.out.push_str(", ");
                        }
                        self.fmt_expr(a, 0, false);
                    }
                    self.out.push(')');
                }
            }
            Expr::CtorStruct {
                enum_name,
                variant,
                fields,
                span: _,
            } => {
                if no_struct_brace {
                    self.out.push('(');
                }
                let _ = write!(self.out, "{enum_name}::{variant} {{ ");
                self.fmt_field_inits_inline(fields);
                self.out.push_str(" }");
                if no_struct_brace {
                    self.out.push(')');
                }
            }
            Expr::StructLit {
                name,
                base,
                fields,
                span: _,
            } => {
                let _ = write!(self.out, "new {name} {{ ");
                if let Some(b) = base {
                    self.out.push_str("..");
                    self.fmt_expr(b, 0, false);
                    if !fields.is_empty() {
                        self.out.push_str(", ");
                    }
                }
                self.fmt_field_inits_inline(fields);
                self.out.push_str(" }");
            }
            Expr::List(xs, _) => {
                self.out.push('[');
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_expr(x, 0, false);
                }
                self.out.push(']');
            }
            Expr::ListCons { .. } => {
                self.out.push('[');
                let mut cur = expr;
                let mut first = true;
                while let Expr::ListCons { head, tail, .. } = cur {
                    if !first {
                        self.out.push_str(", ");
                    }
                    first = false;
                    self.fmt_expr(head, 0, false);
                    cur = tail;
                }
                if !first {
                    self.out.push_str(", ");
                }
                self.fmt_expr(cur, 0, false);
                self.out.push_str(" @ ..]");
            }
            Expr::Call {
                callee,
                args,
                span: _,
            } => {
                let _ = write!(self.out, "{callee}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_expr(a, 0, false);
                }
                self.out.push(')');
            }
            Expr::MethodCall {
                base,
                method,
                args,
                span: _,
            } => {
                self.fmt_postfix_base(base, no_struct_brace);
                let _ = write!(self.out, ".{method}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_expr(a, 0, false);
                }
                self.out.push(')');
            }
            Expr::Field {
                base,
                field,
                span: _,
            } => {
                self.fmt_postfix_base(base, no_struct_brace);
                let _ = write!(self.out, ".{field}");
            }
            Expr::Try(e, _) => {
                self.fmt_postfix_base(e, no_struct_brace);
                self.out.push('?');
            }
            Expr::Assert { cond, rest, span } => {
                if let Some(r) = rest {
                    if min_bp > 0 || no_struct_brace {
                        self.out.push_str("{\n");
                        self.indent += 1;
                        self.push_indent();
                        self.out.push_str("assert(");
                        self.fmt_expr(cond, 0, false);
                        self.out.push_str(");\n");
                        self.fmt_block_body(r);
                        self.emit_comments_before(span.end, false);
                        self.indent -= 1;
                        self.push_indent();
                        self.out.push('}');
                    } else {
                        self.out.push_str("assert(");
                        self.fmt_expr(cond, 0, false);
                        self.out.push_str("); ");
                        self.fmt_expr(r, 0, false);
                    }
                } else {
                    self.out.push_str("assert(");
                    self.fmt_expr(cond, 0, false);
                    self.out.push(')');
                }
            }
            Expr::Let { span, .. } => {
                self.fmt_block_expr(expr, span.end);
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                span,
            } => {
                let need_paren = min_bp > 0 || no_struct_brace;
                if need_paren {
                    self.out.push('(');
                }
                self.out.push_str("if ");
                self.fmt_expr(cond, 0, true);
                self.out.push(' ');
                self.fmt_block_expr(then_br, then_br.span().end);
                self.out.push_str(" else ");
                if matches!(else_br.as_ref(), Expr::If { .. }) {
                    self.fmt_expr(else_br, 0, false);
                } else {
                    self.fmt_block_expr(else_br, span.end);
                }
                if need_paren {
                    self.out.push(')');
                }
            }
            Expr::Match {
                scrutinee,
                arms,
                span,
            } => {
                let need_paren = min_bp > 0 || no_struct_brace;
                if need_paren {
                    self.out.push('(');
                }
                self.out.push_str("match ");
                self.fmt_expr(scrutinee, 0, true);
                self.out.push_str(" {\n");
                self.indent += 1;
                for (pat, body) in arms {
                    self.emit_comments_before(pat_span(pat).start, false);
                    self.push_indent();
                    self.fmt_pat(pat);
                    self.out.push_str(" => ");
                    if matches!(body, Expr::Let { .. } | Expr::Assert { rest: Some(_), .. }) {
                        self.fmt_block_expr(body, body.span().end);
                    } else {
                        self.fmt_expr(body, 0, false);
                    }
                    self.out.push_str(",\n");
                }
                self.emit_comments_before(span.end, false);
                self.indent -= 1;
                self.push_indent();
                self.out.push('}');
                if need_paren {
                    self.out.push(')');
                }
            }
            Expr::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                span,
            } => {
                let need_paren = min_bp > 0;
                if need_paren {
                    self.out.push('(');
                }
                self.out.push_str("match ");
                self.fmt_expr(trace, 0, true);
                let _ = writeln!(self.out, " {{");
                self.indent += 1;
                self.push_indent();
                let _ = writeln!(self.out, "[.., {s1}, {mid} @ .., {s2}, ..] where {{");
                self.indent += 1;
                for c in clauses {
                    let csp = match c {
                        QueryClause::Requires(_, s)
                        | QueryClause::RequiresForall { span: s, .. }
                        | QueryClause::Let(_, _, s) => *s,
                    };
                    self.emit_comments_before(csp.start, false);
                    self.push_indent();
                    match c {
                        QueryClause::Requires(e, _) => {
                            self.out.push_str("requires ");
                            self.fmt_expr(e, 0, false);
                            self.out.push_str(";\n");
                        }
                        QueryClause::RequiresForall {
                            var,
                            list_id,
                            pred,
                            span: _,
                        } => {
                            let _ = write!(self.out, "requires forall {var} in {list_id}. ");
                            self.fmt_expr(pred, 0, false);
                            self.out.push_str(";\n");
                        }
                        QueryClause::Let(p, e, _) => {
                            self.out.push_str("let ");
                            self.fmt_pat(p);
                            self.out.push_str(" = ");
                            self.fmt_expr(e, 0, false);
                            self.out.push_str(";\n");
                        }
                    }
                }
                self.indent -= 1;
                self.push_indent();
                self.out.push_str("} => ");
                self.fmt_expr(then_br, 0, false);
                self.out.push_str(",\n");
                self.push_indent();
                self.out.push_str("_ => ");
                self.fmt_expr(else_br, 0, false);
                self.out.push_str(",\n");
                self.emit_comments_before(span.end, false);
                self.indent -= 1;
                self.push_indent();
                self.out.push('}');
                if need_paren {
                    self.out.push(')');
                }
            }
            Expr::Unary {
                op,
                expr: inner,
                span: _,
            } => {
                let need_paren = min_bp > 21;
                if need_paren {
                    self.out.push('(');
                }
                match op {
                    UnOp::Not => self.out.push('!'),
                    UnOp::Neg => self.out.push('-'),
                }
                let wrap_inner = matches!(
                    (op, inner.as_ref()),
                    (UnOp::Neg, Expr::Unary { op: UnOp::Neg, .. })
                );
                if wrap_inner {
                    self.out.push('(');
                    self.fmt_expr(inner, 0, false);
                    self.out.push(')');
                } else {
                    self.fmt_expr(inner, 21, no_struct_brace);
                }
                if need_paren {
                    self.out.push(')');
                }
            }
            Expr::Binary {
                op,
                lhs,
                rhs,
                span: _,
            } => {
                let (l_bp, r_bp) = binop_bp(*op);
                let need_paren = l_bp < min_bp;
                if need_paren {
                    self.out.push('(');
                }
                let inner_nsb = !need_paren && no_struct_brace;
                self.fmt_expr(lhs, l_bp, inner_nsb);
                let _ = write!(self.out, " {} ", binop_str(*op));
                self.fmt_expr(rhs, r_bp, inner_nsb);
                if need_paren {
                    self.out.push(')');
                }
            }
            Expr::IsPat {
                expr: inner,
                pat,
                span: _,
            } => {
                let need_paren = 7 < min_bp;
                if need_paren {
                    self.out.push('(');
                }
                self.fmt_expr(inner, 8, !need_paren && no_struct_brace);
                self.out.push_str(" is ");
                self.fmt_pat(pat);
                if need_paren {
                    self.out.push(')');
                }
            }
            Expr::Discard(inner, _) => {
                self.out.push_str("discard(");
                self.fmt_expr(inner, 0, false);
                self.out.push(')');
            }
            Expr::Lambda {
                params,
                body,
                span: _,
            } => {
                let need_paren = min_bp > 0;
                if need_paren {
                    self.out.push('(');
                }
                self.out.push('|');
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.fmt_pat_inner(p, true);
                }
                self.out.push_str("| ");
                self.fmt_expr(body, 0, false);
                if need_paren {
                    self.out.push(')');
                }
            }
            Expr::HandleEffect {
                expr: inner,
                handlers,
                span: _,
            } => {
                let need_paren = min_bp > 0 || no_struct_brace;
                if need_paren {
                    self.out.push('(');
                }
                self.out.push_str("handle ");
                self.fmt_expr(inner, 0, false);
                self.out.push_str(" with ");
                if handlers.len() == 1 {
                    let (eff, h) = &handlers[0];
                    let _ = write!(self.out, "{eff} => ");
                    self.fmt_expr(h, 0, false);
                } else {
                    self.out.push_str("{ ");
                    for (i, (eff, h)) in handlers.iter().enumerate() {
                        if i > 0 {
                            self.out.push_str(", ");
                        }
                        let _ = write!(self.out, "{eff} => ");
                        self.fmt_expr(h, 0, false);
                    }
                    self.out.push_str(" }");
                }
                if need_paren {
                    self.out.push(')');
                }
            }
        }
    }

    fn fmt_postfix_base(&mut self, base: &Expr, no_struct_brace: bool) {
        let needs_paren = matches!(
            base,
            Expr::Unary { .. }
                | Expr::Binary { .. }
                | Expr::IsPat { .. }
                | Expr::Lambda { .. }
                | Expr::HandleEffect { .. }
                | Expr::If { .. }
                | Expr::Match { .. }
                | Expr::TemporalMatch { .. }
                | Expr::Let { .. }
                | Expr::Assert { .. }
        );
        if needs_paren {
            self.out.push('(');
            self.fmt_expr(base, 0, false);
            self.out.push(')');
        } else {
            self.fmt_expr(base, 22, no_struct_brace);
        }
    }

    fn fmt_handle_arm(&mut self, arm: &HandleArm) {
        self.fmt_state_pat(&arm.state_pat);
        let _ = write!(self.out, " => {}(", arm.rule_name);
        self.fmt_expr(&arm.arg, 0, false);
        self.out.push(')');
    }

    fn fmt_str_lit(&mut self, s: &str) {
        self.out.push('"');
        for ch in s.chars() {
            match ch {
                '\\' => self.out.push_str("\\\\"),
                '"' => self.out.push_str("\\\""),
                '\n' => self.out.push_str("\\n"),
                '\r' => self.out.push_str("\\r"),
                '\t' => self.out.push_str("\\t"),
                other => self.out.push(other),
            }
        }
        self.out.push('"');
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
const fn top_item_span(item: &TopItem) -> Span {
    match item {
        TopItem::Import { span, .. }
        | TopItem::Const { span, .. }
        | TopItem::TapesGroup { span, .. }
        | TopItem::TokensGroup { span, .. } => *span,
        TopItem::Struct(s) => s.span,
        TopItem::Enum(e) => e.span,
        TopItem::Fn(f) => f.span,
        TopItem::Effect(h) => h.span,
        TopItem::Law(l) => l.span,
        TopItem::Mapping(m) => m.span,
        TopItem::Grammar(g) => g.span,
        TopItem::Machine(m) => m.span,
        TopItem::Query(q) => q.span,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
const fn binop_bp(op: BinOp) -> (u8, u8) {
    match op {
        BinOp::Implies => (2, 1),
        BinOp::Or => (3, 4),
        BinOp::And => (5, 6),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => (7, 8),
        BinOp::BitOr => (9, 10),
        BinOp::BitXor => (11, 12),
        BinOp::BitAnd => (13, 14),
        BinOp::Shl | BinOp::Shr => (15, 16),
        BinOp::Add | BinOp::Sub | BinOp::Concat => (17, 18),
        BinOp::Mul | BinOp::Div | BinOp::Rem => (19, 20),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
const fn binop_str(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Concat => "++",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::Implies => "==>",
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    use super::{format_source, is_source_corpus_excluded};
    use crate::lang::parser::parse_program;

    fn collect_kayo_files(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                collect_kayo_files(&path, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("kayo") {
                out.push(path);
            }
        }
    }

    #[test]
    fn format_source_preserves_ast_comments_and_idempotence_across_all_repo_kayo_files() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut files = Vec::new();
        collect_kayo_files(&repo_root.join("semantics"), &mut files);
        collect_kayo_files(&repo_root.join("crates/kayo-dsl/tests"), &mut files);
        files.sort();

        let mut formatted_ok = 0usize;
        let mut failures = Vec::new();
        for path in &files {
            let src = fs::read_to_string(path).expect("read .kayo");
            if parse_program(&src).is_err() {
                continue;
            }
            match format_source(&src) {
                Ok(_) => formatted_ok += 1,
                Err(err) => failures.push(format!("{}: {err}", path.display())),
            }
        }
        assert!(
            failures.is_empty(),
            "format_source failed on {} file(s):\n{}",
            failures.len(),
            failures.join("\n")
        );
        assert!(
            formatted_ok >= 100,
            "expected >= 100 repo .kayo files formatted cleanly, got {formatted_ok}"
        );
    }

    #[test]
    fn format_source_preserves_flat_and_nested_tuples_and_comments() {
        let src = "// header\npub fn f(x: (Int, (Int, Int))) -> (Int, Int, Int) {\n    // body\n    let (a, (b, c)) = x;\n    (a, b, c)\n}\n";
        let out = format_source(src).expect("format tuple function");
        assert!(out.contains("(a, (b, c))"));
        assert!(out.contains("(a, b, c)"));
        assert!(out.contains("// header"));
        assert!(out.contains("// body"));
    }

    #[test]
    fn source_driver_corpus_exclusion_protects_corpus_but_allows_spec() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let corpus_file = repo_root.join("semantics/kayo-lang/corpus/01-wrapping-arith.kayo");
        let spec_file = repo_root.join("semantics/kayo-lang/spec/main.kayo");
        for member in ["private-1/lib.kayo", "diamond-import/main.kayo"] {
            assert!(is_source_corpus_excluded(
                &repo_root.join("semantics/kayo-lang/corpus/projects").join(member)
            ));
        }
        assert!(
            is_source_corpus_excluded(&corpus_file),
            "driver=\"source\" corpus file must be excluded from kayo fmt"
        );
        assert!(
            !is_source_corpus_excluded(&spec_file),
            "spec/*.kayo must NOT be excluded from kayo fmt"
        );
    }
}
