#![forbid(unsafe_code)]
//! Native single-pass `zig fmt`-style CST formatter for `kayo-lang` (`KayoCstFormatter`).

use super::FormatOptions;
use super::lint::{token_leading_fmt_toggle, update_fmt_off_from_element, update_fmt_off_from_node};
use super::metrics::{FastCoverage, FmtCoverage, FmtMutantKind, FmtSlot, FmtTokenPair};
use super::spacing::{
    PrevTok, PrevWordClass, SpaceCtx, TokenEdge, TokenTransition, analyze_delim_group,
    block_is_comma_list, classify_word, contains_error_node, needs_space,
    next_continues_after_block, prev_makes_minus_unary, prev_opens_lambda, record_token_pair,
    token_preceded_by_newline,
};
use super::trivia_emit::{
    FmtBuffer, first_token, first_token_of_element, last_token, last_token_of_element,
    node_has_comments, write_element_verbatim,
};
use crate::lang::parser::cst::KayoSyntaxKind;
use crate::lang::span::Span;
use crate::lang::syntax_tree::{GreenElement, GreenNode, GreenToken};
use crate::lang::trivia::TriviaKind;

/// Controls whether syntax-error nodes/spans pass through verbatim.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ErrorMode {
    Strict,
    Resilient,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FmtToggle {
    Active,
    VerbatimOff,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LambdaState {
    Outside,
    InParams,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QuantifierState {
    Outside,
    InHeader,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FormatBlockMode {
    Normal,
    Inside,
    RuleTransition,
}

#[derive(Clone, Copy)]
pub(crate) struct KayoFormatRun<'a> {
    pub(crate) options: FormatOptions,
    pub(crate) mutant: Option<FmtMutantKind>,
    pub(crate) error_mode: ErrorMode,
    pub(crate) error_spans: &'a [Span],
    pub(crate) collect_coverage: bool,
    pub(crate) initial_indent: usize,
}

pub(crate) fn format_cst_once(root: &GreenNode, run: KayoFormatRun<'_>) -> (String, FmtCoverage) {
    let mut f = KayoCstFormatter::new(root.text_len + 64, run);
    f.fmt_root(root);
    if !f.buf.out.is_empty() && !f.buf.out.ends_with('\n') {
        f.buf.out.push('\n');
    }
    (f.buf.out, f.coverage.into_coverage())
}

pub(crate) fn format_single_node(node: &GreenNode, run: KayoFormatRun<'_>) -> String {
    let mut f = KayoCstFormatter::new(node.text_len + 32, run);
    f.fmt_node(node, SpaceCtx::Normal);
    if !f.buf.out.is_empty() && !f.buf.out.ends_with('\n') {
        f.buf.out.push('\n');
    }
    f.buf.out
}

struct KayoCstFormatter<'a> {
    buf: FmtBuffer,
    prev: PrevTok,
    lambda_state: LambdaState,
    quantifier_state: QuantifierState,
    format_block: FormatBlockMode,
    fmt_toggle: FmtToggle,
    error_mode: ErrorMode,
    error_spans: &'a [Span],
    mutant: Option<FmtMutantKind>,
    coverage: FastCoverage,
}

impl<'a> KayoCstFormatter<'a> {
    fn new(capacity: usize, run: KayoFormatRun<'a>) -> Self {
        let mut buf = FmtBuffer::new(capacity, run.options.indent_width);
        buf.indent = run.initial_indent;
        Self {
            buf,
            prev: PrevTok::None,
            lambda_state: LambdaState::Outside,
            quantifier_state: QuantifierState::Outside,
            format_block: FormatBlockMode::Normal,
            fmt_toggle: FmtToggle::Active,
            error_mode: run.error_mode,
            error_spans: run.error_spans,
            mutant: run.mutant,
            coverage: FastCoverage::new(run.collect_coverage),
        }
    }

    fn ensure_newline(&mut self) {
        self.buf.ensure_newline();
        self.prev = PrevTok::None;
    }

    fn ensure_blank_line(&mut self) {
        self.buf.ensure_blank_line();
        self.prev = PrevTok::None;
    }

    fn overlaps_error_span(&self, start: usize, end: usize) -> bool {
        self.error_spans.iter().any(|sp| {
            let sp_end = sp.end.max(sp.start + 1);
            sp.start < end && sp_end > start
        })
    }

    fn is_fmt_off(&self) -> bool {
        self.fmt_toggle == FmtToggle::VerbatimOff
    }

    fn set_fmt_off(&mut self, off: bool) {
        self.fmt_toggle = if off {
            FmtToggle::VerbatimOff
        } else {
            FmtToggle::Active
        };
    }

    fn fmt_root(&mut self, root: &GreenNode) {
        self.coverage.hit_node(KayoSyntaxKind::Root);
        let mut prev_decl: Option<KayoSyntaxKind> = None;
        let mut byte_pos = 0usize;

        for el in &root.children {
            let el_len = el.text_len();
            let el_start = byte_pos;
            let el_end = byte_pos + el_len;
            byte_pos = el_end;

            match el {
                GreenElement::Node(node) => {
                    let kind =
                        KayoSyntaxKind::from_syntax_kind(node.kind).unwrap_or(KayoSyntaxKind::Error);
                    if self.try_emit_root_fmt_off(node, kind, &mut prev_decl) {
                        continue;
                    }
                    if self.error_mode == ErrorMode::Resilient
                        && (contains_error_node(node) || self.overlaps_error_span(el_start, el_end))
                    {
                        self.emit_root_verbatim(node, prev_decl.is_some());
                        prev_decl = Some(kind);
                        continue;
                    }
                    let want_blank = self.mutant != Some(FmtMutantKind::DropTopLevelBlankLine)
                        && prev_decl.is_some_and(|pk| {
                            !(pk == KayoSyntaxKind::ImportDecl && kind == KayoSyntaxKind::ImportDecl)
                                || first_token(node).is_some_and(GreenToken::has_leading_blank_line)
                        });
                    if want_blank {
                        self.ensure_blank_line();
                    } else if prev_decl.is_some() {
                        self.ensure_newline();
                    }
                    self.fmt_node(node, SpaceCtx::Normal);
                    self.ensure_newline();
                    prev_decl = Some(kind);
                }
                GreenElement::Token(tok) => {
                    if KayoSyntaxKind::from_syntax_kind(tok.kind) == Some(KayoSyntaxKind::TokEof) {
                        if self.buf.emit_eof_comments(tok, self.buf.indent) {
                            self.coverage.hit_slot(FmtSlot::EofComment);
                            self.prev = PrevTok::None;
                        }
                    } else if self.error_mode == ErrorMode::Resilient
                        && (KayoSyntaxKind::from_syntax_kind(tok.kind)
                            == Some(KayoSyntaxKind::TokError)
                            || self.overlaps_error_span(el_start, el_end))
                    {
                        let mut raw = String::with_capacity(tok.text_len);
                        tok.write_full_text(&mut raw);
                        self.buf.push_verbatim(&raw);
                        self.prev = PrevTok::None;
                    } else {
                        self.emit_token(tok, SpaceCtx::Normal, false);
                    }
                }
            }
        }
    }

    fn try_emit_root_fmt_off(
        &mut self,
        node: &GreenNode,
        kind: KayoSyntaxKind,
        prev_decl: &mut Option<KayoSyntaxKind>,
    ) -> bool {
        if self.mutant == Some(FmtMutantKind::IgnoreFmtOff) {
            return false;
        }
        let leading_toggle = first_token(node).and_then(token_leading_fmt_toggle);
        if leading_toggle == Some(false) {
            self.set_fmt_off(false);
        }
        let starts_off = leading_toggle == Some(true);
        if !self.is_fmt_off() && !starts_off {
            return false;
        }
        self.coverage.hit_slot(FmtSlot::FmtOffRegion);
        if prev_decl.is_some() && !self.is_fmt_off() {
            self.ensure_blank_line();
        }
        let raw = node.full_text();
        let emitted = if self.buf.out.ends_with("\n\n") {
            raw.trim_start_matches(['\n', '\r'])
        } else {
            raw.as_str()
        };
        self.buf.push_verbatim(emitted);
        self.ensure_newline();
        self.set_fmt_off(update_fmt_off_from_node(node, true));
        *prev_decl = Some(kind);
        true
    }

    fn emit_root_verbatim(&mut self, node: &GreenNode, has_prev: bool) {
        if has_prev {
            self.ensure_blank_line();
        }
        let raw = node.full_text();
        let emitted = if self.buf.out.ends_with("\n\n") {
            raw.trim_start_matches(['\n', '\r'])
        } else {
            raw.as_str()
        };
        self.buf.push_verbatim(emitted);
        self.ensure_newline();
    }

    fn try_emit_inline_fmt_off(&mut self, el: &GreenElement) -> bool {
        if self.mutant == Some(FmtMutantKind::IgnoreFmtOff) {
            return false;
        }
        let leading_toggle = first_token_of_element(el).and_then(token_leading_fmt_toggle);
        if leading_toggle == Some(false) {
            self.set_fmt_off(false);
        }
        if !self.is_fmt_off() && leading_toggle != Some(true) {
            return false;
        }
        self.coverage.hit_slot(FmtSlot::FmtOffRegion);
        let mut raw = String::new();
        write_element_verbatim(&mut raw, el);
        // Preserve author blank lines inside `fmt_off`, stripping at most ONE leading line-ending
        // already written by the previous formatted line.
        let slice = if self.buf.out.ends_with('\n') {
            if let Some(rest) = raw.strip_prefix("\r\n") {
                rest
            } else if let Some(rest) = raw.strip_prefix('\n') {
                rest
            } else {
                raw.as_str()
            }
        } else {
            raw.as_str()
        };
        self.buf.push_verbatim(slice);
        self.prev = PrevTok::None;
        self.set_fmt_off(update_fmt_off_from_element(el, true));
        true
    }

    fn fmt_node(&mut self, node: &GreenNode, ctx: SpaceCtx) {
        let kind = KayoSyntaxKind::from_syntax_kind(node.kind).unwrap_or(KayoSyntaxKind::Error);
        if self.error_mode == ErrorMode::Resilient && kind == KayoSyntaxKind::Error {
            let raw = node.full_text();
            self.buf.push_verbatim(&raw);
            self.prev = PrevTok::None;
            return;
        }
        self.coverage.hit_node(kind);

        match kind {
            KayoSyntaxKind::Block => {
                let allow_comma = self.format_block != FormatBlockMode::RuleTransition
                    && block_is_comma_list(node);
                self.fmt_block(node, false, allow_comma);
            }
            KayoSyntaxKind::StructDecl
            | KayoSyntaxKind::EnumDecl
            | KayoSyntaxKind::TapesDecl
            | KayoSyntaxKind::TokensDecl
            | KayoSyntaxKind::MappingDecl
            | KayoSyntaxKind::MachineTapes
            | KayoSyntaxKind::MachineStates => {
                for el in &node.children {
                    match el {
                        GreenElement::Node(n)
                            if KayoSyntaxKind::from_syntax_kind(n.kind)
                                == Some(KayoSyntaxKind::Block) =>
                        {
                            self.fmt_block(n, false, true);
                        }
                        GreenElement::Node(n) => self.fmt_node(n, ctx),
                        GreenElement::Token(t) => self.emit_token(t, ctx, false),
                    }
                }
            }
            KayoSyntaxKind::MachineDecl => self.fmt_machine_decl(node),
            KayoSyntaxKind::MachineRule => self.fmt_machine_rule(node),
            KayoSyntaxKind::LawDecl => self.fmt_law_decl(node),
            KayoSyntaxKind::GrammarDecl | KayoSyntaxKind::GrammarNonTerm => {
                self.fmt_grammar_container(node);
            }
            KayoSyntaxKind::GrammarFormat | KayoSyntaxKind::GrammarPrec => {
                let prev = self.format_block;
                self.format_block = FormatBlockMode::Inside;
                for el in &node.children {
                    match el {
                        GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal),
                        GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false),
                    }
                }
                self.format_block = prev;
            }
            KayoSyntaxKind::GrammarRule => self.fmt_grammar_rule(node),
            KayoSyntaxKind::GrammarSepList => self.fmt_grammar_sep_list(node),
            KayoSyntaxKind::BitsGroup => self.fmt_bits_group(node),
            KayoSyntaxKind::AngleGroup => self.fmt_angle_group(node),
            KayoSyntaxKind::Attr => self.fmt_attr(node),
            KayoSyntaxKind::BraceLit
            | KayoSyntaxKind::ImportList
            | KayoSyntaxKind::ParenGroup
            | KayoSyntaxKind::BracketGroup => {
                self.fmt_delim_group(node, kind, ctx);
            }
            _ => {
                for el in &node.children {
                    match el {
                        GreenElement::Node(n) => self.fmt_node(n, ctx),
                        GreenElement::Token(t) => self.emit_token(t, ctx, false),
                    }
                }
            }
        }
    }

    fn fmt_attr(&mut self, node: &GreenNode) {
        for el in &node.children {
            match el {
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false),
            }
        }
        if let Some(last) = last_token(node)
            && last.has_trailing_newline()
        {
            self.ensure_newline();
        }
    }

    fn fmt_machine_decl(&mut self, node: &GreenNode) {
        for el in &node.children {
            match el {
                GreenElement::Node(n)
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::Block) =>
                {
                    self.fmt_block(n, true, false);
                }
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false),
            }
        }
    }

    fn fmt_machine_rule(&mut self, node: &GreenNode) {
        let mut saw_where = false;
        let prev_mode = self.format_block;
        self.format_block = FormatBlockMode::RuleTransition;
        for el in &node.children {
            match el {
                GreenElement::Node(n)
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::Block) =>
                {
                    self.format_block = prev_mode;
                    self.fmt_block(n, false, !saw_where);
                }
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal),
                GreenElement::Token(t) => {
                    if &*t.text == "where" {
                        saw_where = true;
                        self.format_block = prev_mode;
                    }
                    self.emit_token(t, SpaceCtx::Normal, false);
                }
            }
        }
        self.format_block = prev_mode;
    }

    fn fmt_law_decl(&mut self, node: &GreenNode) {
        let len = node.children.len();
        for (idx, el) in node.children.iter().enumerate() {
            match el {
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal),
                GreenElement::Token(t) => {
                    let tk = KayoSyntaxKind::from_syntax_kind(t.kind);
                    let break_before_chain = matches!(
                        tk,
                        Some(
                            KayoSyntaxKind::TokPipeGt
                                | KayoSyntaxKind::TokAndAnd
                                | KayoSyntaxKind::TokOrOr
                                | KayoSyntaxKind::TokImplies
                        )
                    ) && token_preceded_by_newline(&node.children, idx);
                    if break_before_chain && !self.buf.at_line_start() {
                        self.coverage.hit_slot(FmtSlot::ChainMultiline);
                        self.buf.indent += 1;
                        self.ensure_newline();
                        self.emit_token(t, SpaceCtx::Normal, false);
                        self.buf.indent = self.buf.indent.saturating_sub(1);
                    } else {
                        self.emit_token(t, SpaceCtx::Normal, false);
                    }
                    if tk == Some(KayoSyntaxKind::TokSemi) && idx + 1 < len {
                        self.ensure_newline();
                    }
                }
            }
        }
    }

    fn fmt_grammar_container(&mut self, node: &GreenNode) {
        for el in &node.children {
            match el {
                GreenElement::Node(n)
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::Block) =>
                {
                    self.fmt_grammar_block(n);
                }
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false),
            }
        }
    }

    fn fmt_grammar_block(&mut self, node: &GreenNode) {
        let len = node.children.len();
        if len <= 2 && !node_has_comments(node) {
            self.emit_compact_empty_pair(node);
            return;
        }
        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, SpaceCtx::Normal, false);
        }
        self.ensure_newline();
        self.buf.indent += 1;

        let mut prev_kind: Option<KayoSyntaxKind> = None;
        for el in &node.children[1..len.saturating_sub(1)] {
            if self.try_emit_inline_fmt_off(el) {
                prev_kind = None;
                continue;
            }
            match el {
                GreenElement::Node(n) => {
                    let k =
                        KayoSyntaxKind::from_syntax_kind(n.kind).unwrap_or(KayoSyntaxKind::Error);
                    let want_blank = prev_kind.is_some_and(|pk| {
                        pk != KayoSyntaxKind::GrammarRule
                            || k != KayoSyntaxKind::GrammarRule
                            || first_token(n).is_some_and(GreenToken::has_leading_blank_line)
                    });
                    if want_blank {
                        self.ensure_blank_line();
                    } else if prev_kind.is_some() {
                        self.ensure_newline();
                    }
                    self.fmt_node(n, SpaceCtx::Normal);
                    self.ensure_newline();
                    prev_kind = Some(k);
                }
                GreenElement::Token(t) => {
                    self.emit_token(t, SpaceCtx::Normal, false);
                }
            }
        }

        self.emit_block_close(node.children.last(), SpaceCtx::Normal);
    }

    fn fmt_grammar_rule(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::GrammarRule);
        let is_inline_token = node.tokens().iter().any(|t| &*t.text == "token");
        let ctx = SpaceCtx::GrammarRule {
            after_token_kw: is_inline_token,
        };
        for el in &node.children {
            match el {
                GreenElement::Node(n) => {
                    let k = KayoSyntaxKind::from_syntax_kind(n.kind);
                    let child_ctx = if k == Some(KayoSyntaxKind::BraceLit) {
                        SpaceCtx::Normal
                    } else {
                        ctx
                    };
                    self.fmt_node(n, child_ctx);
                }
                GreenElement::Token(t) => self.emit_token(t, ctx, false),
            }
        }
    }

    fn fmt_grammar_sep_list(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::GrammarSepList);
        for (idx, el) in node.children.iter().enumerate() {
            match el {
                GreenElement::Token(t) => {
                    let k = KayoSyntaxKind::from_syntax_kind(t.kind);
                    if idx == 0 {
                        self.emit_leading_comments(t, false);
                        if self.buf.at_line_start() {
                            self.buf.push_indent();
                        }
                        self.buf.push_token_text(&t.text);
                        self.emit_trailing_comments(t);
                        self.prev = PrevTok::None;
                    } else if k == Some(KayoSyntaxKind::TokRBrace) {
                        self.emit_leading_comments(t, false);
                        self.buf.push_token_text(&t.text);
                        self.emit_trailing_comments(t);
                        self.prev = PrevTok::Token {
                            kind: KayoSyntaxKind::TokRBrace,
                            word_class: PrevWordClass::Normal,
                            was_unary_op: false,
                            closed_lambda_pipe: false,
                            opened_lambda_pipe: false,
                            had_trailing_trivia: !t.trailing.is_empty(),
                        };
                    } else {
                        self.emit_token(t, SpaceCtx::Normal, false);
                    }
                }
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal),
            }
        }
    }

    fn fmt_bits_group(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::BitsMacro);
        for el in &node.children {
            match el {
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Bits),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Bits, false),
            }
        }
    }

    fn fmt_angle_group(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::GenericAngle);
        for el in &node.children {
            match el {
                GreenElement::Node(n) => {
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::AngleGroup)
                    {
                        self.coverage.hit_slot(FmtSlot::NestedGenerics);
                    }
                    self.fmt_node(n, SpaceCtx::Angle);
                }
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Angle, false),
            }
        }
    }

    fn fmt_block(&mut self, node: &GreenNode, is_machine_body: bool, allow_trailing_comma: bool) {
        let len = node.children.len();
        if len <= 2 && !node_has_comments(node) {
            self.emit_compact_empty_pair(node);
            return;
        }
        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, SpaceCtx::Normal, false);
        }
        self.ensure_newline();
        self.buf.indent += 1;

        let inner = &node.children[1..len.saturating_sub(1)];
        let last_inner_idx = inner.len().checked_sub(1);
        let insert_trailing = allow_trailing_comma
            && self.mutant != Some(FmtMutantKind::DropBlockTrailingComma)
            && last_inner_idx.is_some_and(|li| {
                !matches!(
                    last_token_of_element(&inner[li])
                        .and_then(|t| KayoSyntaxKind::from_syntax_kind(t.kind)),
                    Some(
                        KayoSyntaxKind::TokComma
                            | KayoSyntaxKind::TokSemi
                            | KayoSyntaxKind::TokDotDot
                    )
                )
            });

        let mut prev_machine_item = false;
        for (idx, el) in inner.iter().enumerate() {
            if self.try_emit_inline_fmt_off(el) {
                continue;
            }
            let is_last = Some(idx) == last_inner_idx;
            match el {
                GreenElement::Node(n) => {
                    self.fmt_block_node_item(
                        n,
                        inner.get(idx + 1),
                        is_machine_body,
                        &mut prev_machine_item,
                        is_last && insert_trailing,
                    );
                }
                GreenElement::Token(t) => {
                    self.fmt_block_token_item(
                        t,
                        inner,
                        idx,
                        is_last,
                        allow_trailing_comma,
                        is_last && insert_trailing,
                    );
                }
            }
        }

        self.emit_block_close(node.children.last(), SpaceCtx::Normal);
    }

    fn fmt_block_node_item(
        &mut self,
        node: &GreenNode,
        next_el: Option<&GreenElement>,
        is_machine_body: bool,
        prev_machine_item: &mut bool,
        insert_trailing_comma: bool,
    ) {
        let nk = KayoSyntaxKind::from_syntax_kind(node.kind);
        if is_machine_body
            && matches!(
                nk,
                Some(
                    KayoSyntaxKind::MachineTapes
                        | KayoSyntaxKind::MachineStates
                        | KayoSyntaxKind::MachineRule
                        | KayoSyntaxKind::MachineRemoveRule
                )
            )
        {
            if *prev_machine_item {
                self.ensure_blank_line();
            }
            self.fmt_node(node, SpaceCtx::Normal);
            self.ensure_newline();
            *prev_machine_item = true;
            return;
        }
        if first_token(node).is_some_and(GreenToken::has_leading_blank_line)
            && !self.buf.out.ends_with("{\n")
        {
            self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
            self.ensure_blank_line();
        }
        self.fmt_node(node, SpaceCtx::Normal);
        if insert_trailing_comma {
            self.coverage.hit_slot(FmtSlot::BlockTrailingComma);
            self.buf.insert_sep_at_last_token(",");
        }
        if nk == Some(KayoSyntaxKind::Block) && !next_continues_after_block(next_el) {
            self.ensure_newline();
        }
    }

    fn fmt_block_token_item(
        &mut self,
        tok: &GreenToken,
        inner: &[GreenElement],
        idx: usize,
        is_last: bool,
        allow_trailing_comma: bool,
        append_comma: bool,
    ) {
        let tk = KayoSyntaxKind::from_syntax_kind(tok.kind);
        if tok.has_leading_blank_line()
            && self.buf.at_line_start()
            && !self.buf.out.ends_with("{\n")
        {
            self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
            self.ensure_blank_line();
        }
        let break_before_chain = matches!(
            tk,
            Some(
                KayoSyntaxKind::TokPipeGt
                    | KayoSyntaxKind::TokAndAnd
                    | KayoSyntaxKind::TokOrOr
                    | KayoSyntaxKind::TokImplies
            )
        ) && token_preceded_by_newline(inner, idx);

        if append_comma {
            self.coverage.hit_slot(FmtSlot::BlockTrailingComma);
        }
        if is_last && allow_trailing_comma && tk == Some(KayoSyntaxKind::TokComma) {
            if self.mutant == Some(FmtMutantKind::DropBlockTrailingComma) {
                self.emit_leading_comments(tok, false);
                self.emit_trailing_comments(tok);
                self.ensure_newline();
                return;
            }
            self.coverage.hit_slot(FmtSlot::BlockTrailingComma);
        }
        if break_before_chain && !self.buf.at_line_start() {
            self.coverage.hit_slot(FmtSlot::ChainMultiline);
            self.buf.indent += 1;
            self.ensure_newline();
            self.emit_token(tok, SpaceCtx::Normal, append_comma);
            self.buf.indent = self.buf.indent.saturating_sub(1);
        } else {
            self.emit_token(tok, SpaceCtx::Normal, append_comma);
        }

        if tk == Some(KayoSyntaxKind::TokSemi)
            || (tk == Some(KayoSyntaxKind::TokComma)
                && self.format_block != FormatBlockMode::Inside)
        {
            self.ensure_newline();
        } else if matches!(
            tk,
            Some(
                KayoSyntaxKind::TokAndAnd
                    | KayoSyntaxKind::TokOrOr
                    | KayoSyntaxKind::TokImplies
            )
        ) && tok.has_trailing_newline()
        {
            self.coverage.hit_slot(FmtSlot::ChainMultiline);
            self.ensure_newline();
        }
    }

    fn emit_block_close(&mut self, close_el: Option<&GreenElement>, ctx: SpaceCtx) {
        if let Some(GreenElement::Token(close)) = close_el {
            if token_leading_fmt_toggle(close) == Some(false) {
                self.set_fmt_off(false);
            }
            if self.buf.emit_dangling_leading_comments(close, self.buf.indent) {
                self.coverage.hit_slot(FmtSlot::LeadingComment);
            }
            self.buf.indent = self.buf.indent.saturating_sub(1);
            self.ensure_newline();
            self.emit_token_skip_leading_comments(close, ctx);
        } else {
            self.buf.indent = self.buf.indent.saturating_sub(1);
        }
    }

    fn fmt_delim_group(&mut self, node: &GreenNode, kind: KayoSyntaxKind, ctx: SpaceCtx) {
        let len = node.children.len();
        if len <= 2 && !node_has_comments(node) {
            self.emit_compact_empty_pair(node);
            return;
        }
        let inner = &node.children[1..len.saturating_sub(1)];
        let sig = analyze_delim_group(node);

        let ignore_comment_steer =
            sig.has_line_comment && self.mutant == Some(FmtMutantKind::IgnoreLineCommentSteering);
        let collapse_brace = kind == KayoSyntaxKind::BraceLit
            && self.mutant == Some(FmtMutantKind::CollapseMultilineBraceLit);
        let is_multiline = !collapse_brace
            && !ignore_comment_steer
            && (sig.has_trailing_comma() || sig.has_newline || sig.has_line_comment);
        if is_multiline {
            if sig.has_trailing_comma() {
                self.coverage.hit_slot(FmtSlot::TrailingCommaMultiline);
            }
            if sig.has_newline {
                self.coverage.hit_slot(FmtSlot::NewlineSteeredMultiline);
            }
            if sig.has_line_comment {
                self.coverage.hit_slot(FmtSlot::LineCommentSteeredMultiline);
            }
            let brace_is_field_list = kind == KayoSyntaxKind::BraceLit
                && node.children[1..len.saturating_sub(1)].iter().any(|el| {
                    matches!(
                        el,
                        GreenElement::Token(t)
                            if KayoSyntaxKind::from_syntax_kind(t.kind)
                                == Some(KayoSyntaxKind::TokColon)
                    )
                });
            self.fmt_delim_multiline(
                node,
                kind,
                ctx,
                sig.has_any_comma() || brace_is_field_list,
            );
            return;
        }

        if kind == KayoSyntaxKind::BraceLit {
            self.coverage.hit_slot(FmtSlot::InlineBraceLit);
        }
        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, ctx, false);
            if kind == KayoSyntaxKind::BraceLit && !inner.is_empty() {
                self.buf.out.push(' ');
            }
            self.prev = PrevTok::None;
        }
        for el in inner {
            match el {
                GreenElement::Node(n) => self.fmt_node(n, ctx),
                GreenElement::Token(t) => self.emit_token(t, ctx, false),
            }
        }
        if let Some(GreenElement::Token(close)) = node.children.last() {
            if kind == KayoSyntaxKind::BraceLit && !inner.is_empty() {
                self.buf.out.push(' ');
            }
            self.prev = PrevTok::None;
            self.emit_token(close, ctx, false);
        }
    }

    fn fmt_delim_multiline(
        &mut self,
        node: &GreenNode,
        kind: KayoSyntaxKind,
        ctx: SpaceCtx,
        allow_trailing_comma: bool,
    ) {
        let len = node.children.len();
        let inner = &node.children[1..len.saturating_sub(1)];

        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, ctx, false);
        }
        self.ensure_newline();
        self.buf.indent += 1;

        let last_non_eof_idx = inner.len().checked_sub(1);
        let needs_inserted_trailing_comma = allow_trailing_comma
            && self.mutant != Some(FmtMutantKind::DropDelimTrailingComma)
            && kind != KayoSyntaxKind::ImportList
            && last_non_eof_idx.is_some_and(|li| {
                !matches!(
                    last_token_of_element(&inner[li])
                        .and_then(|t| KayoSyntaxKind::from_syntax_kind(t.kind)),
                    Some(
                        KayoSyntaxKind::TokComma
                            | KayoSyntaxKind::TokDotDot
                            | KayoSyntaxKind::TokSemi
                    )
                )
            });

        for (idx, el) in inner.iter().enumerate() {
            if self.try_emit_inline_fmt_off(el) {
                continue;
            }
            let is_last = Some(idx) == last_non_eof_idx;
            match el {
                GreenElement::Node(n) => {
                    if first_token(n).is_some_and(GreenToken::has_leading_blank_line)
                        && self.buf.at_line_start()
                    {
                        self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
                        self.ensure_blank_line();
                    }
                    self.fmt_node(n, ctx);
                    if is_last && needs_inserted_trailing_comma {
                        self.buf.insert_sep_at_last_token(",");
                    }
                }
                GreenElement::Token(t) => {
                    let tk = KayoSyntaxKind::from_syntax_kind(t.kind);
                    if is_last
                        && tk == Some(KayoSyntaxKind::TokComma)
                        && self.mutant == Some(FmtMutantKind::DropDelimTrailingComma)
                    {
                        self.emit_leading_comments(t, false);
                        self.emit_trailing_comments(t);
                        self.ensure_newline();
                        continue;
                    }
                    if t.has_leading_blank_line() && self.buf.at_line_start() {
                        self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
                        self.ensure_blank_line();
                    }
                    self.emit_token(t, ctx, is_last && needs_inserted_trailing_comma);
                    if (tk == Some(KayoSyntaxKind::TokComma)
                        && self.lambda_state == LambdaState::Outside)
                        || tk == Some(KayoSyntaxKind::TokSemi)
                    {
                        self.ensure_newline();
                    }
                }
            }
        }

        self.emit_block_close(node.children.last(), ctx);
    }

    fn emit_compact_empty_pair(&mut self, node: &GreenNode) {
        self.coverage.hit_pair(FmtTokenPair::EmptyDelims);
        for (i, el) in node.children.iter().enumerate() {
            if let GreenElement::Token(t) = el {
                if i == 0 {
                    self.emit_token(t, SpaceCtx::Normal, false);
                } else {
                    self.prev = PrevTok::None;
                    self.emit_token(t, SpaceCtx::Normal, false);
                }
            }
        }
    }

    fn emit_token_skip_leading_comments(&mut self, tok: &GreenToken, _ctx: SpaceCtx) {
        if self.buf.at_line_start() {
            self.buf.push_indent();
        }
        self.buf.push_token_text(&tok.text);
        let kind = KayoSyntaxKind::from_syntax_kind(tok.kind).unwrap_or(KayoSyntaxKind::TokError);
        self.record_token_slots(tok, kind);
        self.emit_trailing_comments(tok);
        self.prev = PrevTok::Token {
            kind,
            word_class: classify_word(kind, &tok.text),
            was_unary_op: false,
            closed_lambda_pipe: false,
            opened_lambda_pipe: false,
            had_trailing_trivia: !tok.trailing.is_empty(),
        };
    }

    fn emit_leading_comments(&mut self, tok: &GreenToken, allow_inline_block: bool) {
        let res = self
            .buf
            .emit_leading_comments(tok, allow_inline_block, self.buf.indent);
        if res.emitted_own_line {
            self.coverage.hit_slot(FmtSlot::LeadingComment);
            self.prev = PrevTok::None;
        }
        if res.emitted_inline_block {
            self.coverage.hit_slot(FmtSlot::BlockCommentInline);
            self.prev = PrevTok::None;
        }
    }

    fn emit_trailing_comments(&mut self, tok: &GreenToken) {
        let drop = self.mutant == Some(FmtMutantKind::DropTrailingComment);
        let res = self.buf.emit_trailing_comments(tok, drop);
        if res.emitted_any {
            self.coverage.hit_slot(FmtSlot::TrailingComment);
        }
        if res.emitted_block_comment {
            self.coverage.hit_slot(FmtSlot::BlockCommentInline);
        }
        if res.emitted_line_comment {
            self.prev = PrevTok::None;
        }
    }

    fn record_token_slots(&mut self, tok: &GreenToken, kind: KayoSyntaxKind) {
        match kind {
            KayoSyntaxKind::TokInt if tok.text.starts_with("0x") || tok.text.starts_with("0X") => {
                self.coverage.hit_slot(FmtSlot::HexLiteral);
            }
            KayoSyntaxKind::TokPipeGt => self.coverage.hit_slot(FmtSlot::PipeOp),
            KayoSyntaxKind::TokBigInt => self.coverage.hit_slot(FmtSlot::BigIntLiteral),
            _ => {}
        }
    }

    fn emit_token(
        &mut self,
        tok: &GreenToken,
        ctx: SpaceCtx,
        append_comma_before_trailing_comment: bool,
    ) {
        let kind = KayoSyntaxKind::from_syntax_kind(tok.kind).unwrap_or(KayoSyntaxKind::TokError);
        if kind == KayoSyntaxKind::TokEof {
            if self.buf.emit_eof_comments(tok, self.buf.indent) {
                self.coverage.hit_slot(FmtSlot::EofComment);
                self.prev = PrevTok::None;
            }
            return;
        }
        if self.error_mode == ErrorMode::Resilient && kind == KayoSyntaxKind::TokError {
            let mut raw = String::with_capacity(tok.text_len);
            tok.write_full_text(&mut raw);
            self.buf.push_verbatim(&raw);
            self.prev = PrevTok::None;
            return;
        }

        self.emit_leading_comments(tok, !self.buf.at_line_start());
        let edge = self.advance_token_edge(tok, kind, ctx);
        let is_unary_op = matches!(kind, KayoSyntaxKind::TokBang)
            || (kind == KayoSyntaxKind::TokMinus && prev_makes_minus_unary(self.prev));

        record_token_pair(
            &mut self.coverage,
            TokenTransition {
                prev: self.prev,
                next: kind,
                ctx,
                edge,
            },
        );
        self.emit_token_spacing(kind, ctx, edge);
        self.emit_token_text(tok, kind, edge, append_comma_before_trailing_comment);
        self.record_token_slots(tok, kind);

        let had_line_comment = tok
            .trailing
            .iter()
            .any(|t| t.kind == TriviaKind::LineComment);
        self.emit_trailing_comments(tok);

        if !had_line_comment {
            self.update_prev_tok(
                tok,
                kind,
                ctx,
                edge,
                is_unary_op,
                append_comma_before_trailing_comment,
            );
        }
    }

    fn advance_token_edge(
        &mut self,
        tok: &GreenToken,
        kind: KayoSyntaxKind,
        ctx: SpaceCtx,
    ) -> TokenEdge {
        if kind == KayoSyntaxKind::TokKeyword && matches!(&*tok.text, "forall" | "exists") {
            self.quantifier_state = QuantifierState::InHeader;
        }
        if kind == KayoSyntaxKind::TokDot && self.quantifier_state == QuantifierState::InHeader {
            self.quantifier_state = QuantifierState::Outside;
            return TokenEdge::QuantifierDot;
        }
        if kind == KayoSyntaxKind::TokPipe {
            if self.lambda_state == LambdaState::InParams {
                self.lambda_state = LambdaState::Outside;
                return TokenEdge::LambdaClose;
            }
            if prev_opens_lambda(self.prev) {
                self.lambda_state = LambdaState::InParams;
                return TokenEdge::LambdaOpen;
            }
        }
        let is_adjacent_gt = kind == KayoSyntaxKind::TokGt
            && matches!(
                self.prev,
                PrevTok::Token {
                    kind: KayoSyntaxKind::TokGt,
                    had_trailing_trivia: false,
                    ..
                }
            )
            && tok.leading.is_empty();
        if is_adjacent_gt {
            if ctx != SpaceCtx::Angle {
                self.coverage.hit_slot(FmtSlot::ShrOp);
            }
            return TokenEdge::AdjacentGt;
        }
        TokenEdge::Plain
    }

    fn emit_token_spacing(&mut self, kind: KayoSyntaxKind, ctx: SpaceCtx, edge: TokenEdge) {
        let is_adjacent_gt = edge == TokenEdge::AdjacentGt;
        let closed_lambda_pipe = edge == TokenEdge::LambdaClose;
        let break_gt = is_adjacent_gt && self.mutant == Some(FmtMutantKind::BreakAdjacentGtGt);
        let break_lambda = self.mutant == Some(FmtMutantKind::BreakLambdaPipeSpacing)
            && (closed_lambda_pipe
                || matches!(
                    self.prev,
                    PrevTok::Token {
                        opened_lambda_pipe: true,
                        ..
                    }
                ));
        let drop_binop_space = self.mutant == Some(FmtMutantKind::DropBinaryOpSpace)
            && (matches!(
                kind,
                KayoSyntaxKind::TokPlus | KayoSyntaxKind::TokStar | KayoSyntaxKind::TokEqEq
            ) || matches!(
                self.prev,
                PrevTok::Token {
                    kind: KayoSyntaxKind::TokPlus
                        | KayoSyntaxKind::TokStar
                        | KayoSyntaxKind::TokEqEq,
                    ..
                }
            ));

        if self.buf.at_line_start() {
            self.buf.push_indent();
        } else if break_gt
            || break_lambda
            || (!is_adjacent_gt
                && !drop_binop_space
                && needs_space(self.prev, kind, ctx, closed_lambda_pipe))
        {
            self.buf.out.push(' ');
        }
    }

    fn emit_token_text(
        &mut self,
        tok: &GreenToken,
        kind: KayoSyntaxKind,
        edge: TokenEdge,
        append_comma: bool,
    ) {
        if self.mutant == Some(FmtMutantKind::BreakHexLiteral)
            && kind == KayoSyntaxKind::TokInt
            && let Some(hex_body) = tok
                .text
                .strip_prefix("0x")
                .or_else(|| tok.text.strip_prefix("0X"))
            && let Ok(val) = u128::from_str_radix(&hex_body.replace('_', ""), 16)
        {
            use std::fmt::Write as _;
            let _ = write!(self.buf.out, "{val}");
            self.buf.last_token_end_pos = self.buf.out.len();
        } else {
            self.buf.push_token_text(&tok.text);
        }

        if edge == TokenEdge::QuantifierDot
            && self.mutant != Some(FmtMutantKind::BreakQuantifierDotSpace)
        {
            self.buf.out.push(' ');
        }
        if append_comma {
            self.buf.push_token_text(",");
        }
    }

    fn update_prev_tok(
        &mut self,
        tok: &GreenToken,
        kind: KayoSyntaxKind,
        ctx: SpaceCtx,
        edge: TokenEdge,
        is_unary_op: bool,
        appended_comma: bool,
    ) {
        if edge == TokenEdge::QuantifierDot {
            self.prev = PrevTok::None;
            return;
        }
        let prev_was_member_sep = matches!(
            self.prev,
            PrevTok::Token {
                kind: KayoSyntaxKind::TokColonColon | KayoSyntaxKind::TokDot,
                ..
            }
        );
        let word_class = if kind == KayoSyntaxKind::TokGt && ctx == SpaceCtx::Angle {
            PrevWordClass::AngleClose
        } else if kind == KayoSyntaxKind::TokKeyword && prev_was_member_sep {
            PrevWordClass::NoParenSpaceKw
        } else {
            classify_word(kind, &tok.text)
        };
        self.prev = PrevTok::Token {
            kind: if appended_comma {
                KayoSyntaxKind::TokComma
            } else {
                kind
            },
            word_class,
            was_unary_op: is_unary_op,
            closed_lambda_pipe: edge == TokenEdge::LambdaClose,
            opened_lambda_pipe: edge == TokenEdge::LambdaOpen,
            had_trailing_trivia: !tok.trailing.is_empty(),
        };
    }
}
