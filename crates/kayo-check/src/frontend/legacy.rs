//! [`KFrontend`] implementation over the Rust `kayo-k-frontend` crate.

use std::any::Any;
use std::sync::Arc;

use kayo_k_frontend::{
    BubbleKind, CombinedLexer, CompileOptions, CompiledWorkspace, FrontendError, Grammar,
    GrammarItem, LexToken, Lexer, NoSpan, OuterModule, OuterSentence, ParseTree, PatchOutcome,
    ProductionFlags, RulePatch, SortId, SourceFile, TokenPattern, TreeNodeId, TreeNodeKind,
    load_sources_from_disk, parse_outer_file, parse_tokens,
};
use kayo_kore::{ContentDigest, Definition, KastTerm};
use kayo_telemetry::{NullTelemetrySink, TelemetrySink};

use super::{
    FALLBACK_GRAMMAR_DIGEST_DOMAIN, KBubbleKind, KCompileRequest, KFrontend, KFrontendError,
    KPatchOutcome, KRuleBubble, KRulePatch, KSource, KSourceSet, KSyntaxParser, KWorkspace,
    SYNTAX_FALLBACK_UNAVAILABLE,
};
use crate::flow_gate::FlowConfig;
use crate::model::CheckError;

/// [`KFrontend`] backed by the Rust `kayo-k-frontend` compiler.
#[derive(Clone, Copy, Debug, Default)]
pub struct RustKFrontend;

struct LegacyWorkspace {
    inner: CompiledWorkspace,
}

impl KWorkspace for LegacyWorkspace {
    fn definition(&self) -> &Definition {
        self.inner.definition()
    }

    fn definition_digest(&self) -> ContentDigest {
        self.inner.definition_digest()
    }

    fn sentence_index_for_label(&self, label: &str) -> Option<u32> {
        self.inner.sentence_index_for_label(label)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

struct LegacySyntaxParser {
    grammar: Grammar,
    lexer: CombinedLexer,
    digest: ContentDigest,
}

impl KSyntaxParser for LegacySyntaxParser {
    fn grammar_digest(&self) -> ContentDigest {
        self.digest
    }

    fn parse_to_kast(&self, text: &str, is_definition: bool) -> Result<KastTerm, KFrontendError> {
        let start_sort_name = if is_definition {
            "KoreDefinition"
        } else {
            "KorePattern"
        };
        let start_sort = self.grammar.sort_dag.get(start_sort_name).ok_or_else(|| {
            KFrontendError::new(
                "syntax-start-sort-missing",
                format!("syntax_module grammar missing start sort `{start_sort_name}`"),
            )
        })?;
        let mut cache = self.lexer.create_cache();
        let tokens = self
            .lexer
            .tokenize(text, &mut cache)
            .map_err(|err| wrap_frontend_error("syntax-lex-failed", err))?;
        let tree = parse_tokens::<NoSpan>(&self.grammar, &tokens, text, start_sort)
            .map_err(|err| wrap_frontend_error("syntax-parse-failed", err))?;
        parse_tree_to_kast(&self.grammar, &tree, &tokens, text, tree.root)
    }
}

impl KFrontend for RustKFrontend {
    fn compile(
        &self,
        req: &KCompileRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Arc<dyn KWorkspace>, KFrontendError> {
        let options = compile_options_for(req);
        let inner = match &req.sources {
            KSourceSet::Disk => CompiledWorkspace::compile_from_disk(&options, telemetry),
            KSourceSet::Memory(sources) => {
                let files: Vec<SourceFile> = sources.iter().map(to_source_file).collect();
                CompiledWorkspace::compile_from_sources(&files, &options, telemetry)
            }
        }
        .map_err(|err| wrap_frontend_error("compile-failed", err))?;
        Ok(Arc::new(LegacyWorkspace { inner }))
    }

    fn patch_rules(
        &self,
        base: &dyn KWorkspace,
        patches: &[KRulePatch],
    ) -> Result<KPatchOutcome, KFrontendError> {
        let base = downcast_workspace(base)?;
        let rule_patches: Vec<RulePatch> = patches
            .iter()
            .map(|patch| RulePatch {
                sentence_index: patch.sentence_index,
                replacement_source: patch.replacement_source.clone(),
            })
            .collect();
        let (outcome, updated) = base
            .inner
            .patch_rules_to_workspace(&rule_patches, &NullTelemetrySink)
            .map_err(|err| wrap_frontend_error("patch-failed", err))?;
        Ok(match (outcome, updated) {
            (PatchOutcome::Applied { reemitted_sentences }, Some(inner)) => KPatchOutcome::Applied {
                workspace: Arc::new(LegacyWorkspace { inner }),
                reemitted_sentences,
            },
            (PatchOutcome::Applied { .. }, None) => KPatchOutcome::FallbackRequired {
                reason: "patched workspace missing".to_owned(),
            },
            (PatchOutcome::FallbackRequired(reason), _) => KPatchOutcome::FallbackRequired {
                reason: format!("{reason:?}"),
            },
        })
    }

    fn rule_bubbles(&self, source: &KSource) -> Result<Vec<KRuleBubble>, KFrontendError> {
        let outer = parse_outer_file(&source.contents)
            .map_err(|err| wrap_frontend_error("outer-parse-failed", err))?;
        let mut bubbles = Vec::new();
        for module in &outer.modules {
            for sentence in &module.sentences {
                let OuterSentence::Bubble(bubble) = sentence else {
                    continue;
                };
                let kind = match bubble.kind {
                    BubbleKind::Rule => KBubbleKind::Rule,
                    BubbleKind::Claim => KBubbleKind::Claim,
                    BubbleKind::Context | BubbleKind::ContextAlias => KBubbleKind::Context,
                    BubbleKind::Configuration => KBubbleKind::Configuration,
                };
                let label = bubble.label.clone().or_else(|| {
                    bubble
                        .attributes
                        .iter()
                        .find(|attr| attr.key == "label")
                        .and_then(|attr| attr.value.clone())
                });
                bubbles.push(KRuleBubble {
                    ordinal: bubbles.len(),
                    module: module.name.clone(),
                    kind,
                    label,
                    span: bubble.span.start as usize..bubble.span.end as usize,
                });
            }
        }
        Ok(bubbles)
    }

    fn syntax_parser(
        &self,
        ws: &dyn KWorkspace,
        module: &str,
    ) -> Result<Arc<dyn KSyntaxParser>, KFrontendError> {
        let ws = downcast_workspace(ws)?;
        Ok(Arc::new(build_syntax_parser(ws.inner.outer_modules(), module)?))
    }

    fn load_sources(&self, req: &KCompileRequest) -> Result<Vec<KSource>, KFrontendError> {
        match &req.sources {
            KSourceSet::Memory(sources) => Ok(sources.clone()),
            KSourceSet::Disk => load_sources_from_disk(&compile_options_for(req))
                .map(|files| {
                    files
                        .into_iter()
                        .map(|file| KSource {
                            path: file.path,
                            contents: file.contents,
                        })
                        .collect()
                })
                .map_err(|err| wrap_frontend_error("source-load-failed", err)),
        }
    }
}

impl FlowConfig {
    /// Builds the `kayo-k-frontend` [`CompileOptions`] equivalent of
    /// [`FlowConfig::compile_request`].
    #[must_use]
    pub fn compile_options(&self) -> CompileOptions {
        compile_options_for(&self.compile_request())
    }
}

impl From<KFrontendError> for CheckError {
    fn from(err: KFrontendError) -> Self {
        let rendered = err.to_string();
        match err
            .into_source()
            .and_then(|source| source.downcast::<FrontendError>().ok())
        {
            Some(frontend) => Self::Frontend(*frontend),
            None => Self::Serialization(rendered),
        }
    }
}

fn compile_options_for(req: &KCompileRequest) -> CompileOptions {
    CompileOptions {
        main_file: req.main_file.clone(),
        main_module: req.main_module.clone(),
        syntax_module: req.syntax_module.clone(),
        include_dirs: req.include_dirs.clone(),
        emit_standard_kore: req.emit_standard_kore,
    }
}

fn to_source_file(source: &KSource) -> SourceFile {
    SourceFile::new(source.path.clone(), source.contents.clone())
}

fn wrap_frontend_error(code: &'static str, err: FrontendError) -> KFrontendError {
    let message = err.to_string();
    KFrontendError::with_source(code, message, err)
}

fn downcast_workspace(ws: &dyn KWorkspace) -> Result<&LegacyWorkspace, KFrontendError> {
    ws.as_any().downcast_ref::<LegacyWorkspace>().ok_or_else(|| {
        KFrontendError::new(
            "foreign-workspace",
            "workspace was not compiled by the Rust K frontend",
        )
    })
}

fn build_syntax_parser(
    modules: &[OuterModule],
    module: &str,
) -> Result<LegacySyntaxParser, KFrontendError> {
    let grammar = Grammar::from_outer_modules(modules, module).map_err(|err| {
        KFrontendError::new(
            SYNTAX_FALLBACK_UNAVAILABLE,
            format!("cannot build grammar for syntax module `{module}`: {err}"),
        )
    })?;
    let lexer = Lexer::from_grammar(&grammar).map_err(|err| {
        KFrontendError::new(
            SYNTAX_FALLBACK_UNAVAILABLE,
            format!("cannot build lexer for syntax module `{module}`: {err}"),
        )
    })?;
    let digest = compute_fallback_grammar_digest(module, &grammar)?;
    Ok(LegacySyntaxParser {
        grammar,
        lexer,
        digest,
    })
}

fn malformed(message: impl Into<String>) -> KFrontendError {
    KFrontendError::new("fallback-grammar-malformed", message)
}

struct DigestWriter(blake3::Hasher);

impl DigestWriter {
    fn bytes(&mut self, bytes: &[u8]) {
        self.0.update(&(bytes.len() as u64).to_le_bytes());
        self.0.update(bytes);
    }

    fn count(&mut self, n: usize) {
        self.0.update(&(n as u64).to_le_bytes());
    }

    fn opt_bytes(&mut self, value: Option<&str>) {
        match value {
            Some(text) => {
                self.0.update(&[1]);
                self.bytes(text.as_bytes());
            }
            None => {
                self.0.update(&[0]);
            }
        }
    }
}

fn sort_name(grammar: &Grammar, sort: SortId) -> Result<&str, KFrontendError> {
    if sort.index() >= grammar.sort_dag.len() {
        return Err(malformed(format!("sort id {} out of range", sort.index())));
    }
    Ok(grammar.sort_dag.name(sort))
}

/// Digests the complete fallback syntax grammar: tokens, layout, productions with their flags
/// and attributes, user lists, and the closed priority and associativity restrictions.
///
/// # Errors
/// Returns `fallback-grammar-malformed` when `syntax_module` is empty or the grammar references
/// tokens, sorts, or productions outside its tables.
#[expect(
    clippy::too_many_lines,
    reason = "complete domain-separated grammar digest covering tokens, productions, flags, attributes, lists, priorities, and associativity"
)]
pub(crate) fn compute_fallback_grammar_digest(
    syntax_module: &str,
    grammar: &Grammar,
) -> Result<ContentDigest, KFrontendError> {
    if syntax_module.is_empty() {
        return Err(malformed("syntax module name is empty"));
    }
    let mut w = DigestWriter(blake3::Hasher::new());
    w.0.update(FALLBACK_GRAMMAR_DIGEST_DOMAIN);
    w.bytes(syntax_module.as_bytes());

    w.count(grammar.custom_layout.len());
    for layout in &grammar.custom_layout {
        w.bytes(layout.as_bytes());
    }

    w.count(grammar.tokens.len());
    for (position, token) in grammar.tokens.iter().enumerate() {
        if token.id.index() != position {
            return Err(malformed(format!(
                "token at position {position} carries id {}",
                token.id.index()
            )));
        }
        w.0.update(&token.precedence.to_le_bytes());
        w.0.update(&[u8::from(token.is_token_sort)]);
        match &token.pattern {
            TokenPattern::Literal(text) => {
                w.0.update(&[0]);
                w.bytes(text.as_bytes());
            }
            TokenPattern::Regex(text) => {
                w.0.update(&[1]);
                w.bytes(text.as_bytes());
            }
        }
    }

    w.count(grammar.productions.len());
    for (position, production) in grammar.productions.iter().enumerate() {
        if production.id.index() != position {
            return Err(malformed(format!(
                "production at position {position} carries id {}",
                production.id.index()
            )));
        }
        w.bytes(sort_name(grammar, production.lhs)?.as_bytes());
        w.opt_bytes(production.label.as_deref());
        w.0.update(&production.flags.bits().to_le_bytes());
        w.count(production.items.len());
        let mut nonterminals = 0_usize;
        for item in &production.items {
            match item {
                GrammarItem::Terminal(token) => {
                    if token.index() >= grammar.tokens.len() {
                        return Err(malformed(format!(
                            "production {position} references unknown token {}",
                            token.index()
                        )));
                    }
                    w.0.update(&[0]);
                    w.count(token.index());
                }
                GrammarItem::NonTerminal(sort) => {
                    nonterminals += 1;
                    w.0.update(&[1]);
                    w.bytes(sort_name(grammar, *sort)?.as_bytes());
                }
            }
        }
        if usize::from(production.arity) != nonterminals {
            return Err(malformed(format!(
                "production {position} declares arity {} but has {nonterminals} nonterminals",
                production.arity
            )));
        }
        w.count(production.attributes.len());
        for attr in &production.attributes {
            w.bytes(attr.key.as_bytes());
            w.opt_bytes(attr.value.as_deref());
        }
    }

    w.count(grammar.user_lists.len());
    for list in &grammar.user_lists {
        if list.cons_prod.index() >= grammar.productions.len() {
            return Err(malformed(format!(
                "user list `{}` references unknown production {}",
                list.cons_label,
                list.cons_prod.index()
            )));
        }
        w.bytes(sort_name(grammar, list.list_sort)?.as_bytes());
        w.bytes(sort_name(grammar, list.elem_sort)?.as_bytes());
        w.bytes(sort_name(grammar, list.ne_sort)?.as_bytes());
        w.bytes(list.separator.as_bytes());
        w.0.update(&[u8::from(list.non_empty)]);
        w.bytes(list.cons_label.as_bytes());
        w.bytes(list.nil_label.as_bytes());
        w.count(list.cons_prod.index());
    }

    let restrictions = grammar.packed_filter.restriction_pairs();
    w.count(restrictions.len());
    for (parent, child, mask) in restrictions {
        if parent.index() >= grammar.productions.len() || child.index() >= grammar.productions.len()
        {
            return Err(malformed(format!(
                "restriction ({}, {}) references an unknown production",
                parent.index(),
                child.index()
            )));
        }
        w.count(parent.index());
        w.count(child.index());
        w.0.update(&[mask]);
    }

    Ok(ContentDigest::from_bytes(*w.0.finalize().as_bytes()))
}

fn kast_error(message: impl Into<String>) -> KFrontendError {
    KFrontendError::new("kast-conversion-failed", message)
}

fn parse_tree_to_kast(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    tokens: &[LexToken],
    source: &str,
    node_id: TreeNodeId,
) -> Result<KastTerm, KFrontendError> {
    let node = tree.node(node_id);
    match &node.kind {
        TreeNodeKind::Token { token_index, .. } => {
            let tok = tokens
                .get(*token_index as usize)
                .ok_or_else(|| kast_error("parse tree token index out of bounds"))?;
            Ok(KastTerm::token(tok.lexeme(source), "KoreId"))
        }
        TreeNodeKind::Apply { prod, children, .. } => {
            let p = grammar
                .productions
                .get(prod.index())
                .ok_or_else(|| kast_error("parse tree production index out of bounds"))?;
            let lhs_name = sort_name(grammar, p.lhs)?;

            if p.flags.is_token() {
                for &child_id in children {
                    if let TreeNodeKind::Token { token_index, .. } = &tree.node(child_id).kind {
                        let tok = tokens
                            .get(*token_index as usize)
                            .ok_or_else(|| kast_error("token index out of bounds"))?;
                        return Ok(KastTerm::token(tok.lexeme(source), lhs_name));
                    }
                }
                return Err(kast_error(format!(
                    "token production for `{lhs_name}` had no token child"
                )));
            }

            if p.flags.contains(ProductionFlags::USER_LIST_NIL) {
                let nil_label = p
                    .label
                    .clone()
                    .unwrap_or_else(|| format!(".List{{\"{lhs_name}\"}}"));
                return Ok(KastTerm::apply(nil_label, Vec::new()));
            }

            let mut nt_children = Vec::new();
            for &child_id in children {
                if matches!(tree.node(child_id).kind, TreeNodeKind::Apply { .. }) {
                    nt_children.push(parse_tree_to_kast(grammar, tree, tokens, source, child_id)?);
                }
            }

            if (p.flags.contains(ProductionFlags::SUBSORT_INJECTION) || p.flags.is_bracket())
                && let [only] = nt_children.as_slice()
            {
                return Ok(only.clone());
            }

            if p.flags.contains(ProductionFlags::USER_LIST_SINGLE) {
                let cons_label = p
                    .label
                    .clone()
                    .unwrap_or_else(|| format!("list'{lhs_name}"));
                let nil_label = format!(".List{{\"{cons_label}\"}}");
                let mut iter = nt_children.into_iter();
                let elem = iter
                    .next()
                    .ok_or_else(|| kast_error("USER_LIST_SINGLE missing element child"))?;
                return Ok(KastTerm::apply(
                    cons_label,
                    vec![elem, KastTerm::apply(nil_label, Vec::new())],
                ));
            }

            let label = p
                .label
                .clone()
                .ok_or_else(|| kast_error(format!("missing label on `{lhs_name}`")))?;
            Ok(KastTerm::apply(label, nt_children))
        }
    }
}

#[cfg(test)]
mod tests {
    use kayo_k_frontend::{Grammar, GrammarItem, TokenKindId, parse_outer_file};

    use super::{build_syntax_parser, compute_fallback_grammar_digest};
    use crate::frontend::{KFrontend, KSource};

    fn grammar_of(src: &str, module: &str) -> Grammar {
        let file = parse_outer_file(src).expect("outer syntax parses");
        Grammar::from_outer_modules(&file.modules, module).expect("grammar compiles")
    }

    fn arith(priorities: &str, add_assoc: &str) -> String {
        format!(
            r#"
            module ARITH
              syntax Lit ::= r"[0-9]+" [token]
              syntax Exp ::= Lit
                           | Exp "*" Exp [klabel(mul), left]
                           | Exp "+" Exp [klabel(add), {add_assoc}]
              {priorities}
            endmodule
            "#
        )
    }

    fn digest_of(src: &str) -> kayo_kore::ContentDigest {
        compute_fallback_grammar_digest("ARITH", &grammar_of(src, "ARITH"))
            .expect("well-formed grammar digests")
    }

    #[test]
    fn fallback_grammar_digest_covers_priorities_and_associativity() {
        let base = digest_of(&arith("", "left"));
        assert_eq!(base, digest_of(&arith("", "left")), "digest is deterministic");

        let with_priority = digest_of(&arith("syntax priorities mul > add", "left"));
        assert_ne!(base, with_priority, "a priority declaration must change the digest");

        let inverted_priority = digest_of(&arith("syntax priorities add > mul", "left"));
        assert_ne!(with_priority, inverted_priority, "priority direction must change the digest");

        let right_assoc = digest_of(&arith("", "right"));
        assert_ne!(base, right_assoc, "associativity must change the digest");

        let non_assoc = digest_of(&arith("", "non-assoc"));
        assert_ne!(right_assoc, non_assoc, "associativity kind must change the digest");

        let base_grammar = grammar_of(&arith("", "left"), "ARITH");
        let other_module =
            compute_fallback_grammar_digest("OTHER", &base_grammar).expect("digest");
        assert_ne!(base, other_module, "syntax module name is part of the digest");
    }

    #[test]
    fn fallback_grammar_digest_fails_closed_on_malformed_grammar() {
        let mut grammar = grammar_of(&arith("", "left"), "ARITH");
        let err = compute_fallback_grammar_digest("", &grammar).expect_err("empty module name");
        assert_eq!(err.code, "fallback-grammar-malformed");

        grammar.productions[0]
            .items
            .push(GrammarItem::Terminal(TokenKindId(u32::MAX)));
        let err = compute_fallback_grammar_digest("ARITH", &grammar)
            .expect_err("dangling token reference must fail closed");
        assert_eq!(err.code, "fallback-grammar-malformed");

        let file = parse_outer_file(&arith("", "left")).expect("parses");
        let Err(err) = build_syntax_parser(&file.modules, "NO-SUCH-SYNTAX") else {
            panic!("a missing syntax module must not yield a parser");
        };
        assert_eq!(err.code, "syntax-fallback-unavailable");
    }

    #[test]
    fn rule_bubbles_report_spans_kinds_and_labels() {
        let text = "module M\n  rule [a]: x => y\n  claim z => w\n  rule q => r [label(b)]\nendmodule\n";
        let bubbles = super::RustKFrontend
            .rule_bubbles(&KSource::new("m.k", text))
            .expect("outer syntax parses");
        assert_eq!(bubbles.len(), 3);
        assert_eq!(bubbles[0].label.as_deref(), Some("a"));
        assert_eq!(bubbles[1].kind, crate::frontend::KBubbleKind::Claim);
        assert_eq!(bubbles[2].label.as_deref(), Some("b"));
        for (ordinal, bubble) in bubbles.iter().enumerate() {
            assert_eq!(bubble.ordinal, ordinal);
            assert_eq!(bubble.module, "M");
            assert!(text.get(bubble.span.clone()).is_some_and(|s| !s.trim().is_empty()));
        }
    }
}
