//! Persistent `Arc`-shared compiled frontend workspace and sound incremental rule patching.

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use blake3::Hasher;
use kayo_bundle::{
    BundleManifest, ColdProvenanceTable, CompiledBundle, HotBundlePayload, SentenceProvenance,
    StageTimer, TelemetrySink, encode_payload,
};
use kayo_kore::{
    ContentDigest, Definition, Sentence, digest_bytes, digest_definition,
    validate_sentences_in_module,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::digest_index::DefinitionDigestIndex;
use crate::grammar::Grammar;
use crate::lexer::{LexToken, Lexer};
use crate::lower::{
    LoweredDefinition, LoweredSentence, LoweringContext, ModuleGrammarViews, RuleGlobalFlags,
    RuleKind, RuleLoweringRecord, SourceFile, collect_backtick_labels_in_text,
    contains_identifier_outside_strings, emit_sentence_for_record_lookup, load_sources_from_disk,
    lower_modules_parallel, lower_modules_parallel_with_profile, lower_single_bubble,
};
use crate::outer::{BubbleKind, OuterModule, OuterSentence, RuleBubble, parse_outer_file};
use crate::sort_dag::SortDag;
use crate::{
    CompileOptions, CompileProfile, FrontendError, FrontendWorkspace, PatchFallbackReason,
    PatchOutcome, RulePatch,
};

const PATCHED_PAYLOAD_CHECKSUM_DOMAIN: &[u8] = b"kayo-k-frontend:v1:patched-payload-checksum";

type CompetitorIndex = FxHashMap<String, Vec<usize>>;
type OwiseIndex = FxHashMap<String, Vec<u32>>;

/// Combined hybrid-DFA lexer compiled once per [`Grammar`] and shared across incremental patches.
pub type CombinedLexer = Lexer;

/// Persistent `Arc`-shared compiled K frontend workspace supporting sound incremental rule
/// patching without full recompilation.
#[derive(Clone, Debug)]
pub struct CompiledWorkspace {
    grammar: Arc<Grammar>,
    lexer: Arc<CombinedLexer>,
    sort_dag: Arc<SortDag>,
    base_bundle: Arc<CompiledBundle>,
    manifest: Arc<BundleManifest>,
    materialized_bundle: Arc<OnceLock<Arc<CompiledBundle>>>,
    cold_provenance: Arc<ColdProvenanceTable>,
    base_lowered_sentences: Arc<Vec<LoweredSentence>>,
    sentence_overrides: Arc<BTreeMap<usize, LoweredSentence>>,
    materialized_lowered_sentences: Arc<OnceLock<Vec<LoweredSentence>>>,
    competitors_by_head: Arc<CompetitorIndex>,
    owise_siblings_by_head: Arc<OwiseIndex>,
    outer_modules: Arc<Vec<OuterModule>>,
    lowering_context: Arc<LoweringContext>,
    base_rule_records: Arc<Vec<RuleLoweringRecord>>,
    rule_record_overrides: Arc<BTreeMap<usize, RuleLoweringRecord>>,
    sentence_to_rule: Arc<FxHashMap<u32, usize>>,
    digest_index: Arc<OnceLock<Option<DefinitionDigestIndex>>>,
    main_module_index: usize,
    module_grammars: Arc<ModuleGrammarViews>,
}

impl CompiledWorkspace {
    /// Compiles a workspace from in-memory [`SourceFile`] buffers.
    ///
    /// # Errors
    /// Returns [`FrontendError`] if outer parsing, import resolution, grammar construction,
    /// parallel rule lowering, or bundle construction fails.
    pub fn compile_from_sources(
        sources: &[SourceFile],
        options: &CompileOptions,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Self, FrontendError> {
        let lowered = lower_modules_parallel(sources, options, telemetry)?;
        Ok(Self::from_lowered(lowered))
    }

    /// Compiles a workspace from in-memory sources under an explicit [`CompileProfile`].
    ///
    /// # Errors
    /// Returns [`FrontendError`] if any compilation stage fails.
    pub fn compile_from_sources_with_profile(
        sources: &[SourceFile],
        options: &CompileOptions,
        profile: CompileProfile,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Self, FrontendError> {
        let lowered = lower_modules_parallel_with_profile(sources, options, profile, telemetry)?;
        Ok(Self::from_lowered(lowered))
    }

    /// Loads `options.main_file` and its `requires` closure (including literate `.md` sources and
    /// embedded standard K builtins) and compiles a workspace.
    ///
    /// # Errors
    /// Returns [`FrontendError`] if loading K files from disk or compilation fails.
    pub fn compile_from_disk(
        options: &CompileOptions,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Self, FrontendError> {
        let sources = load_sources_from_disk(options)?;
        Self::compile_from_sources(&sources, options, telemetry)
    }

    /// Wraps a [`LoweredDefinition`] into a persistent `Arc`-shared [`CompiledWorkspace`].
    #[must_use]
    pub fn from_lowered(lowered: LoweredDefinition) -> Self {
        let manifest = Arc::new(lowered.bundle.manifest.clone());
        Self {
            grammar: Arc::new(lowered.grammar),
            lexer: Arc::new(lowered.lexer),
            sort_dag: Arc::new(lowered.sort_dag),
            base_bundle: Arc::new(lowered.bundle),
            manifest,
            materialized_bundle: Arc::new(OnceLock::new()),
            cold_provenance: Arc::new(lowered.cold_provenance),
            base_lowered_sentences: Arc::new(lowered.lowered_sentences),
            sentence_overrides: Arc::new(BTreeMap::new()),
            materialized_lowered_sentences: Arc::new(OnceLock::new()),
            competitors_by_head: Arc::new(lowered.competitors_by_head),
            owise_siblings_by_head: Arc::new(lowered.owise_siblings_by_head),
            outer_modules: Arc::new(lowered.outer_modules),
            lowering_context: Arc::new(lowered.lowering_context),
            base_rule_records: Arc::new(lowered.rule_records),
            rule_record_overrides: Arc::new(BTreeMap::new()),
            sentence_to_rule: Arc::new(lowered.sentence_to_rule),
            digest_index: Arc::new(OnceLock::new()),
            main_module_index: lowered.main_module_index,
            module_grammars: Arc::new(lowered.module_grammars),
        }
    }

    /// Returns the shared rule-parsing [`Grammar`].
    #[must_use]
    pub const fn grammar(&self) -> &Arc<Grammar> {
        &self.grammar
    }

    /// Returns the shared [`CombinedLexer`].
    #[must_use]
    pub const fn lexer(&self) -> &Arc<CombinedLexer> {
        &self.lexer
    }

    /// Returns the shared user [`SortDag`].
    #[must_use]
    pub const fn sort_dag(&self) -> &Arc<SortDag> {
        &self.sort_dag
    }

    /// Returns the shared [`CompiledBundle`], materializing patched sentences lazily on first use.
    #[must_use]
    pub fn bundle(&self) -> &Arc<CompiledBundle> {
        if self.sentence_overrides.is_empty() {
            return &self.base_bundle;
        }
        self.materialized_bundle
            .get_or_init(|| self.materialize_bundle())
    }

    /// Returns the shared [`ColdProvenanceTable`].
    #[must_use]
    pub const fn cold_provenance(&self) -> &Arc<ColdProvenanceTable> {
        &self.cold_provenance
    }

    /// Returns all lowered rule and claim sentences in deterministic source order.
    #[must_use]
    pub fn lowered_sentences(&self) -> &[LoweredSentence] {
        if self.sentence_overrides.is_empty() {
            return &self.base_lowered_sentences;
        }
        self.materialized_lowered_sentences.get_or_init(|| {
            let mut merged = (*self.base_lowered_sentences).clone();
            for (&rule_idx, sentence) in self.sentence_overrides.as_ref() {
                if rule_idx < merged.len() {
                    merged[rule_idx] = sentence.clone();
                }
            }
            merged
        })
    }

    /// Returns the index from KORE function head symbol name to `[owise]` sentence indices.
    #[must_use]
    pub fn owise_siblings_by_head(&self) -> &FxHashMap<String, Vec<u32>> {
        &self.owise_siblings_by_head
    }

    /// Returns the visible outer K modules in import-closure order.
    #[must_use]
    pub fn outer_modules(&self) -> &[OuterModule] {
        &self.outer_modules
    }

    /// Returns the compiled KORE [`Definition`].
    #[must_use]
    pub fn definition(&self) -> &Definition {
        &self.bundle().payload.definition
    }

    /// Returns the canonical BLAKE3 digest of the compiled KORE definition.
    #[must_use]
    pub fn definition_digest(&self) -> ContentDigest {
        self.manifest.definition_digest
    }

    /// Looks up the dense sentence index of the first lowered rule carrying `label`.
    #[must_use]
    pub fn sentence_index_for_label(&self, label: &str) -> Option<u32> {
        for idx in 0..self.base_lowered_sentences.len() {
            let sent = self
                .sentence_overrides
                .get(&idx)
                .unwrap_or(&self.base_lowered_sentences[idx]);
            if sent.provenance.label.as_deref() == Some(label) {
                return Some(sent.provenance.sentence_index);
            }
        }
        None
    }

    /// Applies one or more rule edits incrementally, returning a new patched workspace sharing
    /// unchanged `Arc` grammar, lexer, sort DAG, and metadata, or reporting the exact soundness
    /// reason why full recompilation is required.
    ///
    /// When a non-`[owise]` equation for a function head `f` is patched, all sibling `[owise]`
    /// equations for `f` are automatically re-emitted with refreshed negated competitor premises.
    ///
    /// # Errors
    /// Returns [`FrontendError`] if `sentence_index` is out of bounds, if replacement rule syntax
    /// is malformed, or if rebuilding the bundle fails.
    #[expect(
        clippy::too_many_lines,
        reason = "incremental rule patching with priority sibling expansion and fallback checks"
    )]
    pub fn patch_rules_to_workspace(
        &self,
        patches: &[RulePatch],
        telemetry: &dyn TelemetrySink,
    ) -> Result<(PatchOutcome, Option<Self>), FrontendError> {
        let mut timer = StageTimer::start(telemetry, "frontend.patch_rules");
        if patches.is_empty() {
            timer.set_count(0);
            let _ = timer.finish();
            return Ok((
                PatchOutcome::Applied {
                    reemitted_sentences: 0,
                },
                Some(self.clone()),
            ));
        }

        let parsed_patches = match self.validate_and_parse_patches(patches)? {
            PatchValidation::Ready(ready) => ready,
            PatchValidation::Fallback(reason) => {
                timer.set_count(0);
                let _ = timer.finish();
                return Ok((PatchOutcome::FallbackRequired(reason), None));
            }
        };

        let lowered_batch = match self.lower_validated_patches(parsed_patches)? {
            PatchLowering::Ready(batch) => batch,
            PatchLowering::Fallback(reason) => {
                timer.set_count(0);
                let _ = timer.finish();
                return Ok((PatchOutcome::FallbackRequired(reason), None));
            }
        };
        let (next_competitors, next_owise_map) =
            self.update_head_indices(&lowered_batch.patched_rule_indices, &lowered_batch.next_overrides);

        let mut touched_rule_indices = lowered_batch.patched_rule_indices;
        for head in &lowered_batch.affected_competitor_heads {
            if let Some(owise_indices) = next_owise_map.get(head) {
                for &sent_idx in owise_indices {
                    if let Some(&rule_idx) = self.sentence_to_rule.get(&sent_idx) {
                        touched_rule_indices.insert(rule_idx);
                    }
                }
            }
            if let Some(competitor_indices) = next_competitors.get(head) {
                for &rule_idx in competitor_indices {
                    let record = lowered_batch
                        .next_overrides
                        .get(&rule_idx)
                        .unwrap_or(&self.base_rule_records[rule_idx]);
                    if has_priority_attribute(record) {
                        touched_rule_indices.insert(rule_idx);
                    }
                }
            }
        }

        let (next_sentence_overrides, reemitted_count) = self.reemit_touched_sentences(
            &lowered_batch.next_overrides,
            &next_competitors,
            touched_rule_indices.clone(),
        )?;

        if let Some(main_mod) = self
            .base_bundle
            .payload
            .definition
            .modules
            .get(self.main_module_index)
        {
            let reemitted_sentences: Vec<&Sentence> = touched_rule_indices
                .iter()
                .filter_map(|idx| next_sentence_overrides.get(idx).map(|ls| &ls.sentence))
                .collect();
            validate_sentences_in_module(
                &self.base_bundle.payload.definition,
                main_mod.name.as_str(),
                &reemitted_sentences,
            )
            .map_err(|err| {
                FrontendError::Lowering(format!(
                    "patched KORE sentence failed validation: {err}"
                ))
            })?;
        }

        let next_digest = self.compute_patched_definition_digest(&next_sentence_overrides)?;
        let mut next_manifest = (*self.manifest).clone();
        next_manifest.definition_digest = next_digest;
        next_manifest.payload_checksum = unmaterialized_payload_checksum(next_digest);

        timer.set_count(u64::try_from(reemitted_count).unwrap_or(u64::MAX));
        let _ = timer.finish();

        let next_workspace = Self {
            grammar: Arc::clone(&self.grammar),
            lexer: Arc::clone(&self.lexer),
            sort_dag: Arc::clone(&self.sort_dag),
            base_bundle: Arc::clone(&self.base_bundle),
            manifest: Arc::new(next_manifest),
            materialized_bundle: Arc::new(OnceLock::new()),
            cold_provenance: Arc::clone(&self.cold_provenance),
            base_lowered_sentences: Arc::clone(&self.base_lowered_sentences),
            sentence_overrides: Arc::new(next_sentence_overrides),
            materialized_lowered_sentences: Arc::new(OnceLock::new()),
            competitors_by_head: next_competitors,
            owise_siblings_by_head: next_owise_map,
            outer_modules: Arc::clone(&self.outer_modules),
            lowering_context: Arc::clone(&self.lowering_context),
            base_rule_records: Arc::clone(&self.base_rule_records),
            rule_record_overrides: Arc::new(lowered_batch.next_overrides),
            sentence_to_rule: Arc::clone(&self.sentence_to_rule),
            digest_index: Arc::clone(&self.digest_index),
            main_module_index: self.main_module_index,
            module_grammars: Arc::clone(&self.module_grammars),
        };

        Ok((
            PatchOutcome::Applied {
                reemitted_sentences: reemitted_count,
            },
            Some(next_workspace),
        ))
    }

    /// Parse-checks and lowers one or more rule/claim bubbles against this workspace's
    /// compiled grammar, lexer, and lowering context without materializing a patched
    /// workspace or recomputing definition digests.
    ///
    /// # Errors
    /// Returns [`FrontendError`] if any bubble fails lexing, inner parsing, or K-to-KORE
    /// lowering / sort checking.
    pub fn check_rule_bubbles(&self, bubbles: &[RuleBubble]) -> Result<(), FrontendError> {
        let mut cache = self.lexer.create_cache();
        let mut token_buf: Vec<LexToken> = Vec::new();
        for bubble in bubbles {
            let _ = lower_single_bubble(
                0,
                0,
                bubble,
                &self.grammar,
                &self.lexer,
                &self.lowering_context,
                &mut cache,
                &mut token_buf,
            )?;
        }
        Ok(())
    }

    fn rule_record(&self, rule_idx: usize) -> &RuleLoweringRecord {
        self.rule_record_overrides
            .get(&rule_idx)
            .unwrap_or(&self.base_rule_records[rule_idx])
    }

    fn materialize_bundle(&self) -> Arc<CompiledBundle> {
        let mut definition = self.base_bundle.payload.definition.clone();
        let mut provenance = self.base_bundle.payload.sentence_provenance.clone();
        if let Some(main_mod) = definition.modules.get_mut(self.main_module_index) {
            for (&rule_idx, lowered) in self.sentence_overrides.as_ref() {
                let sent_pos = lowered.provenance.sentence_index as usize;
                if sent_pos < main_mod.sentences.len() {
                    main_mod.sentences[sent_pos] = lowered.sentence.clone();
                }
                if rule_idx < provenance.len() {
                    provenance[rule_idx] = lowered.provenance.clone();
                }
            }
        }
        let payload = HotBundlePayload {
            definition,
            used_hooks: self.base_bundle.payload.used_hooks.clone(),
            sentence_provenance: provenance,
            module_names: self.base_bundle.payload.module_names.clone(),
            source_digests: self.base_bundle.payload.source_digests.clone(),
        };
        let mut manifest = (*self.manifest).clone();
        if let Ok(encoded) = encode_payload(&payload) {
            manifest.payload_checksum = digest_bytes(&encoded);
        }
        Arc::new(CompiledBundle { manifest, payload })
    }

    /// Returns the bundle manifest whose `payload_checksum` is the BLAKE3 digest of the encoded
    /// payload, materializing patched sentences when this workspace carries overrides.
    #[must_use]
    pub fn manifest(&self) -> &BundleManifest {
        if self.sentence_overrides.is_empty() {
            return &self.manifest;
        }
        &self.bundle().manifest
    }

    fn compute_patched_definition_digest(
        &self,
        next_sentence_overrides: &BTreeMap<usize, LoweredSentence>,
    ) -> Result<ContentDigest, FrontendError> {
        let base_sentence_index = self
            .base_rule_records
            .iter()
            .map(|r| r.sentence_index as usize)
            .min()
            .unwrap_or_else(|| {
                self.base_bundle
                    .payload
                    .definition
                    .modules
                    .get(self.main_module_index)
                    .map_or(0, |m| m.sentences.len())
            });

        let digest_index = self.digest_index.get_or_init(|| {
            DefinitionDigestIndex::build(
                &self.base_bundle.payload.definition,
                self.main_module_index,
                base_sentence_index,
                self.base_bundle.manifest.definition_digest,
            )
        });

        if let Some(index) = digest_index.as_ref() {
            let mut override_pairs: Vec<(usize, &Sentence)> = next_sentence_overrides
                .values()
                .map(|lowered| (lowered.provenance.sentence_index as usize, &lowered.sentence))
                .collect();
            override_pairs.sort_unstable_by_key(|&(pos, _)| pos);
            if let Some(digest) = index.digest_with_overrides(&override_pairs) {
                return Ok(digest);
            }
        }

        let mut next_definition = self.base_bundle.payload.definition.clone();
        let main_mod = next_definition
            .modules
            .get_mut(self.main_module_index)
            .ok_or_else(|| {
                FrontendError::Lowering("compiled workspace main module missing".to_owned())
            })?;
        for lowered in next_sentence_overrides.values() {
            let sent_pos = lowered.provenance.sentence_index as usize;
            if sent_pos >= main_mod.sentences.len() {
                return Err(FrontendError::Lowering(format!(
                    "sentence index {sent_pos} out of bounds for main module"
                )));
            }
            main_mod.sentences[sent_pos] = lowered.sentence.clone();
        }
        Ok(digest_definition(&next_definition))
    }

    fn lower_validated_patches(
        &self,
        parsed_patches: Vec<ValidatedPatch>,
    ) -> Result<PatchLowering, FrontendError> {
        let mut cache = self.lexer.create_cache();
        let mut token_buf: Vec<LexToken> = Vec::new();
        let mut next_overrides = (*self.rule_record_overrides).clone();
        let mut affected_competitor_heads: FxHashSet<String> = FxHashSet::default();
        let mut patched_rule_indices: FxHashSet<usize> = FxHashSet::default();

        for item in parsed_patches {
            let orig = self.rule_record(item.rule_idx);
            if let Some(old_head) = competitor_head(orig) {
                affected_competitor_heads.insert(old_head.to_owned());
            }

            let mut patch_bubble = item.bubble;
            patch_bubble.span = orig.span;
            let grammar_slot = orig.grammar_slot;
            let mut updated = lower_single_bubble(
                orig.sentence_index,
                orig.file_index,
                &patch_bubble,
                self.module_grammars.resolve(&self.grammar, grammar_slot),
                &self.lexer,
                &self.lowering_context,
                &mut cache,
                &mut token_buf,
            )?;
            updated.grammar_slot = grammar_slot;

            if !updated.extra_decls.is_empty() || !updated.extra_axioms.is_empty() {
                return Ok(PatchLowering::Fallback(
                    PatchFallbackReason::DeclarationChanged,
                ));
            }

            if let Some(new_head) = competitor_head(&updated) {
                affected_competitor_heads.insert(new_head.to_owned());
            }

            next_overrides.insert(item.rule_idx, updated);
            patched_rule_indices.insert(item.rule_idx);
        }

        Ok(PatchLowering::Ready(LoweredPatchBatch {
            next_overrides,
            affected_competitor_heads,
            patched_rule_indices,
        }))
    }

    fn update_head_indices(
        &self,
        patched_rule_indices: &FxHashSet<usize>,
        next_overrides: &BTreeMap<usize, RuleLoweringRecord>,
    ) -> (Arc<CompetitorIndex>, Arc<OwiseIndex>) {
        let mut comp_dirty = false;
        let mut owise_dirty = false;
        for &rule_idx in patched_rule_indices {
            let orig = self.rule_record(rule_idx);
            let next = &next_overrides[&rule_idx];
            if competitor_head(orig) != competitor_head(next) {
                comp_dirty = true;
            }
            if owise_head(orig) != owise_head(next) {
                owise_dirty = true;
            }
        }

        let next_competitors = if comp_dirty {
            let mut map = (*self.competitors_by_head).clone();
            for &rule_idx in patched_rule_indices {
                let orig = self.rule_record(rule_idx);
                let next = &next_overrides[&rule_idx];
                let old_head = competitor_head(orig);
                let new_head = competitor_head(next);
                if old_head == new_head {
                    continue;
                }
                if let Some(head) = old_head {
                    remove_sorted_entry(&mut map, head, rule_idx);
                }
                if let Some(head) = new_head {
                    insert_sorted_entry(&mut map, head, rule_idx);
                }
            }
            Arc::new(map)
        } else {
            Arc::clone(&self.competitors_by_head)
        };

        let next_owise = if owise_dirty {
            let mut map = (*self.owise_siblings_by_head).clone();
            for &rule_idx in patched_rule_indices {
                let orig = self.rule_record(rule_idx);
                let next = &next_overrides[&rule_idx];
                let old_head = owise_head(orig);
                let new_head = owise_head(next);
                if old_head == new_head {
                    continue;
                }
                if let Some(head) = old_head {
                    remove_sorted_entry(&mut map, head, orig.sentence_index);
                }
                if let Some(head) = new_head {
                    insert_sorted_entry(&mut map, head, next.sentence_index);
                }
            }
            Arc::new(map)
        } else {
            Arc::clone(&self.owise_siblings_by_head)
        };

        (next_competitors, next_owise)
    }

    fn reemit_touched_sentences(
        &self,
        next_overrides: &BTreeMap<usize, RuleLoweringRecord>,
        competitors_by_head: &FxHashMap<String, Vec<usize>>,
        touched_rule_indices: FxHashSet<usize>,
    ) -> Result<(BTreeMap<usize, LoweredSentence>, usize), FrontendError> {
        let main_sentence_count = self
            .base_bundle
            .payload
            .definition
            .modules
            .get(self.main_module_index)
            .ok_or_else(|| {
                FrontendError::Lowering("compiled workspace main module missing".to_owned())
            })?
            .sentences
            .len();

        let mut ordered_reemits: Vec<usize> = touched_rule_indices.into_iter().collect();
        ordered_reemits.sort_unstable();

        let mut next_sentence_overrides = (*self.sentence_overrides).clone();
        let get_record = |idx: usize| -> &RuleLoweringRecord {
            next_overrides
                .get(&idx)
                .unwrap_or(&self.base_rule_records[idx])
        };

        for &rule_idx in &ordered_reemits {
            let record = get_record(rule_idx);
            let sent_pos = record.sentence_index as usize;
            if sent_pos >= main_sentence_count {
                return Err(FrontendError::Lowering(format!(
                    "sentence index {sent_pos} out of bounds for main module"
                )));
            }
            let sentence =
                emit_sentence_for_record_lookup(rule_idx, get_record, competitors_by_head);
            let prov = SentenceProvenance {
                sentence_index: record.sentence_index,
                file_index: record.file_index,
                span: record.span,
                label: record.label.clone(),
            };
            next_sentence_overrides.insert(
                rule_idx,
                LoweredSentence {
                    sentence,
                    provenance: prov,
                    kind: record.kind,
                    is_otherwise: record.is_otherwise,
                    head_symbol: record.head_symbol.clone(),
                    global_attributes: record.global_attributes,
                },
            );
        }

        Ok((next_sentence_overrides, ordered_reemits.len()))
    }

    fn validate_and_parse_patches(
        &self,
        patches: &[RulePatch],
    ) -> Result<PatchValidation, FrontendError> {
        let main_sentence_count = self
            .base_bundle
            .payload
            .definition
            .modules
            .get(self.main_module_index)
            .map_or(0, |m| m.sentences.len());

        let mut ready = Vec::with_capacity(patches.len());
        for patch in patches {
            let Some(&rule_idx) = self.sentence_to_rule.get(&patch.sentence_index) else {
                if (patch.sentence_index as usize) < main_sentence_count {
                    return Ok(PatchValidation::Fallback(
                        PatchFallbackReason::DeclarationChanged,
                    ));
                }
                return Err(FrontendError::Lowering(format!(
                    "sentence index {} does not exist in compiled workspace",
                    patch.sentence_index
                )));
            };

            let orig = self.rule_record(rule_idx);

            let repl_bubble =
                match parse_replacement_bubble(&patch.replacement_source, orig.bubble_kind)? {
                    ParsedReplacement::Bubble(b) => *b,
                    ParsedReplacement::Declaration => {
                        return Ok(PatchValidation::Fallback(
                            PatchFallbackReason::DeclarationChanged,
                        ));
                    }
                };

            let repl_flags = RuleGlobalFlags::from_attributes_and_text(
                &repl_bubble.attributes,
                &repl_bubble.raw_content,
            );
            let repl_has_hash_fun =
                contains_identifier_outside_strings(&repl_bubble.raw_content, "#fun");

            if is_macro_initializer_or_context(orig, &repl_bubble, repl_flags, repl_has_hash_fun) {
                return Ok(PatchValidation::Fallback(
                    PatchFallbackReason::MacroOrInitializerChanged,
                ));
            }

            if orig.global_attributes.has_global_impact() || repl_flags.has_global_impact() {
                return Ok(PatchValidation::Fallback(
                    PatchFallbackReason::GlobalAttributeChanged,
                ));
            }

            if RuleGlobalFlags::withdraws_symbol_property(orig.global_attributes, repl_flags) {
                return Ok(PatchValidation::Fallback(
                    PatchFallbackReason::SymbolPropertyWithdrawn,
                ));
            }

            if (repl_bubble.requires.is_some() || repl_bubble.ensures.is_some())
                && self.lowering_context.bool_sort.is_none()
            {
                return Ok(PatchValidation::Fallback(
                    PatchFallbackReason::DeclarationChanged,
                ));
            }

            let mut patch_backticks = FxHashSet::default();
            collect_backtick_labels_in_text(&repl_bubble.raw_content, &mut patch_backticks);
            if patch_backticks
                .iter()
                .any(|lbl| !self.lowering_context.referenced_backticks.contains(lbl))
            {
                return Ok(PatchValidation::Fallback(
                    PatchFallbackReason::DeclarationChanged,
                ));
            }

            ready.push(ValidatedPatch {
                rule_idx,
                bubble: repl_bubble,
            });
        }

        Ok(PatchValidation::Ready(ready))
    }
}

impl FrontendWorkspace for CompiledWorkspace {
    fn manifest(&self) -> &BundleManifest {
        Self::manifest(self)
    }

    fn patch_rules(
        &self,
        patches: &[RulePatch],
        telemetry: &dyn TelemetrySink,
    ) -> Result<PatchOutcome, FrontendError> {
        let (outcome, _) = self.patch_rules_to_workspace(patches, telemetry)?;
        Ok(outcome)
    }
}

struct ValidatedPatch {
    rule_idx: usize,
    bubble: RuleBubble,
}

enum PatchValidation {
    Ready(Vec<ValidatedPatch>),
    Fallback(PatchFallbackReason),
}

struct LoweredPatchBatch {
    next_overrides: BTreeMap<usize, RuleLoweringRecord>,
    affected_competitor_heads: FxHashSet<String>,
    patched_rule_indices: FxHashSet<usize>,
}

enum PatchLowering {
    Ready(LoweredPatchBatch),
    Fallback(PatchFallbackReason),
}

enum ParsedReplacement {
    Bubble(Box<RuleBubble>),
    Declaration,
}

fn unmaterialized_payload_checksum(definition_digest: ContentDigest) -> ContentDigest {
    let mut hasher = Hasher::new();
    hasher.update(PATCHED_PAYLOAD_CHECKSUM_DOMAIN);
    hasher.update(definition_digest.as_bytes());
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

fn has_priority_attribute(record: &RuleLoweringRecord) -> bool {
    record.kore_attributes.find_by_symbol("priority").is_some()
}

fn competitor_head(record: &RuleLoweringRecord) -> Option<&str> {
    record.owise_competitor_head()
}

fn owise_head(record: &RuleLoweringRecord) -> Option<&str> {
    record.owise_fallback_head()
}

fn remove_sorted_entry<T: Ord + Copy>(map: &mut FxHashMap<String, Vec<T>>, head: &str, value: T) {
    if let Some(vec) = map.get_mut(head) {
        if let Ok(pos) = vec.binary_search(&value) {
            vec.remove(pos);
        }
        if vec.is_empty() {
            map.remove(head);
        }
    }
}

fn insert_sorted_entry<T: Ord + Copy>(map: &mut FxHashMap<String, Vec<T>>, head: &str, value: T) {
    let vec = map.entry(head.to_owned()).or_default();
    if let Err(pos) = vec.binary_search(&value) {
        vec.insert(pos, value);
    }
}

fn is_macro_initializer_or_context(
    orig: &RuleLoweringRecord,
    repl_bubble: &RuleBubble,
    repl_flags: RuleGlobalFlags,
    repl_has_hash_fun: bool,
) -> bool {
    matches!(
        orig.kind,
        RuleKind::Macro | RuleKind::Initializer | RuleKind::Context
    ) || orig.global_attributes.has_macro_or_initializer()
        || orig.has_hash_fun
        || matches!(
            repl_bubble.kind,
            BubbleKind::Configuration | BubbleKind::Context | BubbleKind::ContextAlias
        )
        || repl_flags.has_macro_or_initializer()
        || repl_has_hash_fun
}

fn starts_with_declaration_keyword(trimmed: &str) -> bool {
    const DECL_KEYWORDS: [&str; 6] = [
        "syntax",
        "module",
        "endmodule",
        "imports",
        "requires",
        "configuration",
    ];
    DECL_KEYWORDS
        .iter()
        .any(|kw| starts_with_word(trimmed, kw))
}

fn contains_outer_declaration_word(source: &str) -> bool {
    const DECL_KEYWORDS: [&str; 6] = [
        "syntax",
        "module",
        "endmodule",
        "imports",
        "requires",
        "configuration",
    ];
    let bytes = source.as_bytes();
    let mut idx = 0_usize;
    while idx < bytes.len() {
        while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if idx >= bytes.len() {
            break;
        }
        if bytes[idx..].starts_with(b"//") {
            idx += 2;
            while idx < bytes.len() && bytes[idx] != b'\n' {
                idx += 1;
            }
            continue;
        }
        if bytes[idx..].starts_with(b"/*") {
            idx += 2;
            while idx + 1 < bytes.len() && !(bytes[idx] == b'*' && bytes[idx + 1] == b'/') {
                idx += 1;
            }
            idx = (idx + 2).min(bytes.len());
            continue;
        }
        if bytes[idx] == b'"' {
            idx += 1;
            while idx < bytes.len() {
                if bytes[idx] == b'\\' {
                    idx = (idx + 2).min(bytes.len());
                } else if bytes[idx] == b'"' {
                    idx += 1;
                    break;
                } else {
                    idx += 1;
                }
            }
            continue;
        }
        let token_start = idx;
        while idx < bytes.len()
            && !bytes[idx].is_ascii_whitespace()
            && bytes[idx] != b'"'
            && !bytes[idx..].starts_with(b"//")
            && !bytes[idx..].starts_with(b"/*")
        {
            idx += 1;
        }
        let token = &source[token_start..idx];
        if DECL_KEYWORDS.contains(&token) {
            return true;
        }
    }
    false
}

fn parse_replacement_bubble(
    replacement_source: &str,
    default_kind: BubbleKind,
) -> Result<ParsedReplacement, FrontendError> {
    let trimmed = strip_leading_trivia(replacement_source);
    if trimmed.is_empty() {
        return Err(FrontendError::Parse(
            "replacement rule source cannot be empty".to_owned(),
        ));
    }

    if starts_with_declaration_keyword(trimmed) {
        return Ok(ParsedReplacement::Declaration);
    }

    let starts_with_bubble_kw = starts_with_word(trimmed, "rule")
        || starts_with_word(trimmed, "claim")
        || starts_with_word(trimmed, "context");

    let wrapped = if starts_with_bubble_kw {
        format!("module KAYO-PATCH-TMP\n{replacement_source}\nendmodule\n")
    } else {
        let kw = match default_kind {
            BubbleKind::Rule => "rule",
            BubbleKind::Claim => "claim",
            BubbleKind::Configuration => "configuration",
            BubbleKind::Context => "context",
            BubbleKind::ContextAlias => "context alias",
        };
        format!("module KAYO-PATCH-TMP\n{kw} {replacement_source}\nendmodule\n")
    };

    let parsed = match parse_outer_file(&wrapped) {
        Ok(file) => file,
        Err(err) => {
            if contains_outer_declaration_word(trimmed) {
                return Ok(ParsedReplacement::Declaration);
            }
            return Err(err);
        }
    };
    if parsed.modules.len() != 1 || !parsed.requires.is_empty() {
        return Ok(ParsedReplacement::Declaration);
    }
    let module = &parsed.modules[0];
    if !module.imports.is_empty() || module.sentences.len() != 1 {
        return Ok(ParsedReplacement::Declaration);
    }
    match &module.sentences[0] {
        OuterSentence::Bubble(bubble) => {
            if bubble.kind == BubbleKind::Configuration {
                Ok(ParsedReplacement::Declaration)
            } else {
                Ok(ParsedReplacement::Bubble(Box::new(bubble.clone())))
            }
        }
        OuterSentence::Syntax(_)
        | OuterSentence::Priority(_)
        | OuterSentence::Associativity(_)
        | OuterSentence::Lexical(_) => Ok(ParsedReplacement::Declaration),
    }
}

fn strip_leading_trivia(input: &str) -> &str {
    let bytes = input.as_bytes();
    let mut idx = 0_usize;
    loop {
        while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if bytes[idx..].starts_with(b"//") {
            idx += 2;
            while idx < bytes.len() && bytes[idx] != b'\n' {
                idx += 1;
            }
        } else if bytes[idx..].starts_with(b"/*") {
            idx += 2;
            while idx + 1 < bytes.len() && !(bytes[idx] == b'*' && bytes[idx + 1] == b'/') {
                idx += 1;
            }
            idx = (idx + 2).min(bytes.len());
        } else {
            return &input[idx..];
        }
    }
}

fn starts_with_word(text: &str, word: &str) -> bool {
    if !text.starts_with(word) {
        return false;
    }
    let rest = &text.as_bytes()[word.len()..];
    rest.first()
        .is_none_or(|&b| !(b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'\'')))
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;
    use std::path::PathBuf;
    use std::sync::Arc;

    use kayo_bundle::{CollectingTelemetrySink, NullTelemetrySink, encode_payload};
    use kayo_hooks::lookup_hook;
    use kayo_kore::{digest_bytes, validate_definition};

    use super::CompiledWorkspace;
    use crate::lower::SourceFile;
    use crate::{
        CompileOptions, CompileProfile, FrontendWorkspace, PatchFallbackReason, PatchOutcome,
        RulePatch,
    };

    const BASE_K: &str = r#"
        module BASE
          syntax Bool ::= "true" [token] | "false" [token]
          syntax Bool [hook(BOOL.Bool)]
          syntax Int ::= r"[0-9]+" [token]
          syntax Int [hook(INT.Int)]
          syntax Int ::= Int "+Int" Int [function, total, hook(INT.add), klabel(addInt), left]
          syntax Bool ::= Int "==Int" Int [function, total, hook(INT.eq), klabel(eqInt)]
        endmodule
    "#;

    fn lang_k(eval_add_rule: &str, step_rule: &str) -> String {
        format!(
            r#"
            requires "base.k"
            module LANG
              imports BASE
              syntax Val ::= Int | Bool
              syntax Exp ::= Val
                           | "(" Exp ")" [bracket]
                           | Exp "+" Exp [klabel(plus), left]
                           | "eval" "(" Exp ")" [function, klabel(eval)]
                           | "step" "(" Exp ")" [klabel(step)]

              rule [eval-int]: eval(I:Int) => I
              {eval_add_rule}
              rule [eval-default]: eval(E:Exp) => 0 [owise]
              {step_rule}
            endmodule
            "#
        )
    }

    fn test_options() -> CompileOptions {
        CompileOptions {
            main_file: PathBuf::from("lang.k"),
            main_module: "LANG".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        }
    }

    fn compile_pair(eval_add_rule: &str, step_rule: &str) -> CompiledWorkspace {
        let sources = [
            SourceFile::new("base.k", BASE_K),
            SourceFile::new("lang.k", lang_k(eval_add_rule, step_rule)),
        ];
        CompiledWorkspace::compile_from_sources(&sources, &test_options(), &NullTelemetrySink)
            .expect("multi-module definition compiles")
    }

    fn compile_soundness_workspace() -> CompiledWorkspace {
        let src = SourceFile::new(
            "soundness.k",
            r#"
            module SOUNDNESS
              syntax Bool ::= "true" [token] | "false" [token]
              syntax Bool [hook(BOOL.Bool)]
              syntax Int ::= r"[0-9]+" [token]
              syntax Int [hook(INT.Int)]
              syntax Exp ::= Int
                           | "f" "(" Int ")" [function, klabel(f)]
                           | "m" "(" Int ")" [klabel(m)]
                           | "g" "(" Int ")" [function, klabel(g)]

              rule [ordinary]: f(X:Int) => X
              rule [simp-rule]: g(X:Int) => X [simplification]
              rule [total-rule]: f(0) => 1 [total]
            endmodule
            "#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("soundness.k"),
            main_module: "SOUNDNESS".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        CompiledWorkspace::compile_from_sources(&[src], &options, &NullTelemetrySink)
            .expect("soundness workspace compiles")
    }

    #[test]
    fn incremental_patch_updates_owise_sibling_and_matches_fresh_compile_digest_byte_for_byte() {
        let original = compile_pair(
            "rule [eval-add]: eval(A:Int + B:Int) => A +Int B",
            "rule [step-zero]: step(A:Int + B:Int) => A +Int B requires A ==Int 0",
        );
        validate_definition(original.definition()).expect("original KORE validates");

        let int_add = lookup_hook("INT.add").expect("INT.add hook exists").id;
        assert!(original.manifest().used_hooks.contains(&int_add));

        let eval_add_idx = original
            .sentence_index_for_label("eval-add")
            .expect("eval-add sentence index");
        let owise_idx = original
            .sentence_index_for_label("eval-default")
            .expect("eval-default sentence index");

        let mutated_eval_add =
            "rule [eval-add]: eval(A:Int + B:Int) => A +Int 1 requires B ==Int 0";
        let telemetry = CollectingTelemetrySink::new();
        let (outcome, patched_opt) = original
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: eval_add_idx,
                    replacement_source: mutated_eval_add.to_owned(),
                }],
                &telemetry,
            )
            .expect("incremental patch succeeds");

        assert_eq!(
            outcome,
            PatchOutcome::Applied {
                reemitted_sentences: 2,
            }
        );
        let patched = patched_opt.expect("patched workspace returned");
        validate_definition(patched.definition()).expect("patched KORE validates");

        // Shared Arc grammar, lexer, and sort DAG are reused with zero rebuild.
        assert!(Arc::ptr_eq(original.grammar(), patched.grammar()));
        assert!(Arc::ptr_eq(original.lexer(), patched.lexer()));
        assert!(Arc::ptr_eq(original.sort_dag(), patched.sort_dag()));

        // Sibling [owise] negated competitor premise reflects the updated `B ==Int 0` requires.
        let orig_owise = &original.lowered_sentences()[2].sentence;
        let patched_owise = &patched.lowered_sentences()[2].sentence;
        assert_eq!(
            patched.lowered_sentences()[2].provenance.sentence_index,
            owise_idx
        );
        assert_ne!(orig_owise, patched_owise);
        assert!(patched_owise.to_kore_string().contains("LbleqInt"));

        // Byte-for-byte digest identity against a fresh full compile of the mutated K source.
        let fresh = compile_pair(
            mutated_eval_add,
            "rule [step-zero]: step(A:Int + B:Int) => A +Int B requires A ==Int 0",
        );
        assert_eq!(patched.definition(), fresh.definition());
        assert_eq!(patched.definition_digest(), fresh.definition_digest());
        assert_ne!(patched.definition_digest(), original.definition_digest());
    }

    #[test]
    fn incremental_patch_on_rewrite_rule_reemits_only_one_sentence_and_matches_trait() {
        let original = compile_pair(
            "rule [eval-add]: eval(A:Int + B:Int) => A +Int B",
            "rule [step-zero]: step(A:Int + B:Int) => A +Int B requires A ==Int 0",
        );
        let step_idx = original
            .sentence_index_for_label("step-zero")
            .expect("step-zero sentence index");
        let mutated_step =
            "rule [step-zero]: step(A:Int + B:Int) => B +Int 1 requires A ==Int 1";

        let (outcome, patched_opt) = original
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: step_idx,
                    replacement_source: mutated_step.to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("rewrite rule patch succeeds");
        assert_eq!(
            outcome,
            PatchOutcome::Applied {
                reemitted_sentences: 1,
            }
        );
        let patched = patched_opt.expect("patched workspace returned");
        let fresh = compile_pair(
            "rule [eval-add]: eval(A:Int + B:Int) => A +Int B",
            mutated_step,
        );
        assert_eq!(patched.definition_digest(), fresh.definition_digest());

        let as_trait: &dyn FrontendWorkspace = &original;
        let trait_outcome = as_trait
            .patch_rules(
                &[RulePatch {
                    sentence_index: step_idx,
                    replacement_source: mutated_step.to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("trait patch_rules succeeds");
        assert_eq!(
            trait_outcome,
            PatchOutcome::Applied {
                reemitted_sentences: 1,
            }
        );
    }

    #[test]
    fn fallback_declaration_changed_on_declarations_and_declaration_targets() {
        let ws = compile_soundness_workspace();
        let ordinary_idx = ws.sentence_index_for_label("ordinary").expect("ordinary idx");

        for decl_edit in [
            "syntax Foo ::= \"foo\"",
            "module EXTRA endmodule",
            "imports OTHER",
            "configuration <k> 0 </k>",
        ] {
            let (outcome, next) = ws
                .patch_rules_to_workspace(
                    &[RulePatch {
                        sentence_index: ordinary_idx,
                        replacement_source: decl_edit.to_owned(),
                    }],
                    &NullTelemetrySink,
                )
                .expect("declaration fallback returns Ok");
            assert_eq!(
                outcome,
                PatchOutcome::FallbackRequired(PatchFallbackReason::DeclarationChanged)
            );
            assert!(next.is_none());
        }

        let (decl_target_outcome, _) = ws
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: 0,
                    replacement_source: "rule f(X:Int) => X".to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("targeting declaration index triggers fallback");
        assert_eq!(
            decl_target_outcome,
            PatchOutcome::FallbackRequired(PatchFallbackReason::DeclarationChanged)
        );
    }

    #[test]
    fn fallback_macro_initializer_fun_and_context_changes() {
        let ws = compile_soundness_workspace();
        let ordinary_idx = ws.sentence_index_for_label("ordinary").expect("ordinary idx");

        for macro_like in [
            "rule [ordinary]: f(X:Int) => X [macro-rec]",
            "rule [ordinary]: f(X:Int) => X [initializer]",
            "rule [ordinary]: f(X:Int) => #fun(Y:Int => Y)(X)",
            "context f(HOLE)",
        ] {
            let (outcome, next) = ws
                .patch_rules_to_workspace(
                    &[RulePatch {
                        sentence_index: ordinary_idx,
                        replacement_source: macro_like.to_owned(),
                    }],
                    &NullTelemetrySink,
                )
                .expect("macro/initializer/context fallback returns Ok");
            assert_eq!(
                outcome,
                PatchOutcome::FallbackRequired(PatchFallbackReason::MacroOrInitializerChanged)
            );
            assert!(next.is_none());
        }
    }

    #[test]
    fn fail_closed_rejects_unsupported_k_features_and_ambiguity() {
        let compile_one = |body: &str| {
            let src = SourceFile::new("fail_closed.k", body);
            let options = CompileOptions {
                main_file: PathBuf::from("fail_closed.k"),
                main_module: "FC".to_owned(),
                syntax_module: None,
                include_dirs: Vec::new(),
                emit_standard_kore: false,
            };
            CompiledWorkspace::compile_from_sources(&[src], &options, &NullTelemetrySink)
        };

        for (label, src) in [
            (
                "strict production",
                "module FC syntax Exp ::= \"f\" \"(\" Exp \")\" [strict] endmodule",
            ),
            (
                "seqstrict production",
                "module FC syntax Exp ::= \"f\" \"(\" Exp \",\" Exp \")\" [seqstrict] endmodule",
            ),
            (
                "macro production",
                "module FC syntax Exp ::= \"m\" \"(\" Exp \")\" [macro] endmodule",
            ),
            (
                "alias production",
                "module FC syntax Exp ::= \"a\" \"(\" Exp \")\" [alias] endmodule",
            ),
            (
                "macro rule",
                "module FC syntax Exp ::= \"m\" \"(\" Exp \")\" | \"z\" rule m(X:Exp) => X [macro] endmodule",
            ),
            (
                "context bubble",
                "module FC syntax Exp ::= \"f\" \"(\" Exp \")\" | \"HOLE\" context f(HOLE) endmodule",
            ),
            (
                "multiplicity cell",
                "module FC syntax Exp ::= \"z\" configuration <threads> <thread multiplicity=\"*\"> z </thread> </threads> endmodule",
            ),
            (
                "duplicate cell in rule",
                "module FC syntax Exp ::= \"z\" | \"w\" configuration <k> z </k> rule <k> z </k> <k> z => w </k> endmodule",
            ),
            (
                "container cell with bare var",
                "module FC syntax Exp ::= \"z\" configuration <top> <k> z </k> <s2> z </s2> </top> rule <top> X => X </top> endmodule",
            ),
            (
                "ambiguous parse",
                "module FC syntax Exp ::= \"z\" | Exp \"+\" Exp [klabel(add)] rule z + z + z => z endmodule",
            ),
        ] {
            let err = compile_one(src)
                .expect_err(&format!("{label} must be rejected fail-closed"));
            assert!(
                !err.to_string().is_empty(),
                "{label} error must carry a diagnostic"
            );
        }

        // Baseline-grammar patch fallback: introducing `requires` on a workspace without Bool
        // or introducing a new backtick klabel triggers DeclarationChanged fallback.
        let base = compile_one(
            r#"
            module FC
              syntax Exp ::= "a" [klabel(a)] | "b" [klabel(b)] | "f" "(" Exp ")" [function, klabel(f)]
              rule [r1]: f(a) => b
            endmodule
            "#,
        )
        .expect("minimal module without Bool compiles");
        let r1_idx = base.sentence_index_for_label("r1").expect("r1 idx");
        let (req_outcome, req_next) = base
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: r1_idx,
                    replacement_source: "rule [r1]: f(a) => b requires true".to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("requires fallback returns Ok");
        assert_eq!(
            req_outcome,
            PatchOutcome::FallbackRequired(PatchFallbackReason::DeclarationChanged)
        );
        assert!(req_next.is_none());

        let (bt_outcome, bt_next) = base
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: r1_idx,
                    replacement_source: "rule [r1]: `f`(a) => b".to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("new backtick label fallback returns Ok");
        assert_eq!(
            bt_outcome,
            PatchOutcome::FallbackRequired(PatchFallbackReason::DeclarationChanged)
        );
        assert!(bt_next.is_none());
    }

    #[test]
    fn fallback_global_attribute_changed_and_symbol_property_withdrawn() {
        let ws = compile_soundness_workspace();
        let ordinary_idx = ws.sentence_index_for_label("ordinary").expect("ordinary idx");
        let simp_idx = ws.sentence_index_for_label("simp-rule").expect("simp idx");
        let total_idx = ws.sentence_index_for_label("total-rule").expect("total idx");

        let (orig_simp_outcome, _) = ws
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: simp_idx,
                    replacement_source: "rule [simp-rule]: g(X:Int) => 0".to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("editing simplification rule triggers fallback");
        assert_eq!(
            orig_simp_outcome,
            PatchOutcome::FallbackRequired(PatchFallbackReason::GlobalAttributeChanged)
        );

        for global_edit in [
            "rule [ordinary]: f(X:Int) => X [smt-lemma]",
            "rule [ordinary]: f(X:Int) => X [comm]",
            "rule [ordinary]: f(X:Int) => X [ceil]",
            "rule [ordinary]: f(X:Int) => X [anywhere]",
            "rule [ordinary]: f(X:Int) => X [withConfig]",
            "rule [ordinary]: #withConfig f(X:Int) => X",
        ] {
            let (outcome, next) = ws
                .patch_rules_to_workspace(
                    &[RulePatch {
                        sentence_index: ordinary_idx,
                        replacement_source: global_edit.to_owned(),
                    }],
                    &NullTelemetrySink,
                )
                .expect("global attribute fallback returns Ok");
            assert_eq!(
                outcome,
                PatchOutcome::FallbackRequired(PatchFallbackReason::GlobalAttributeChanged)
            );
            assert!(next.is_none());
        }

        let (withdrawn_outcome, next) = ws
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: total_idx,
                    replacement_source: "rule [total-rule]: f(0) => 2".to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("withdrawing total triggers fallback");
        assert_eq!(
            withdrawn_outcome,
            PatchOutcome::FallbackRequired(PatchFallbackReason::SymbolPropertyWithdrawn)
        );
        assert!(next.is_none());
    }

    #[test]
    fn parallel_lowering_is_strictly_deterministic_across_repeated_compiles() {
        let mut lang_body = String::from(
            r#"
            requires "base.k"
            module PAR-DET
              imports BASE
              syntax Exp ::= Int
                           | "eval" "(" Int ")" [function, klabel(eval)]
            "#,
        );
        for i in 0..32_u32 {
            let _ = writeln!(lang_body, "  rule [r-{i}]: eval({i}) => {i} +Int 1");
        }
        lang_body.push_str("  rule [r-default]: eval(X:Int) => X [owise]\nendmodule\n");

        let sources = [
            SourceFile::new("base.k", BASE_K),
            SourceFile::new("par.k", lang_body),
        ];
        let options = CompileOptions {
            main_file: PathBuf::from("par.k"),
            main_module: "PAR-DET".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };

        let first = CompiledWorkspace::compile_from_sources(&sources, &options, &NullTelemetrySink)
            .expect("first parallel compile succeeds");
        let second = CompiledWorkspace::compile_from_sources(&sources, &options, &NullTelemetrySink)
            .expect("second parallel compile succeeds");

        validate_definition(first.definition()).expect("parallel KORE validates");
        assert_eq!(first.lowered_sentences().len(), 33);
        assert_eq!(first.definition_digest(), second.definition_digest());
        assert_eq!(
            first.manifest().payload_checksum,
            second.manifest().payload_checksum
        );
    }

    #[test]
    fn compiles_and_patches_workspace_using_embedded_builtin_prelude() {
        let src = SourceFile::new(
            "embedded_demo.k",
            r#"
            module EMBEDDED-DEMO
              imports BOOL
              imports INT
              imports MAP
              imports SET
              imports LIST
              imports STRING

              syntax Exp ::= Int
                           | "bump" "(" Int ")" [function, klabel(bump)]

              rule [bump-rule]: bump(X:Int) => X +Int 1
            endmodule
            "#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("embedded_demo.k"),
            main_module: "EMBEDDED-DEMO".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };

        let ws = CompiledWorkspace::compile_from_sources(&[src], &options, &NullTelemetrySink)
            .expect("workspace compiles with embedded prelude");
        validate_definition(ws.definition()).expect("embedded-prelude workspace KORE validates");

        let bump_idx = ws
            .sentence_index_for_label("bump-rule")
            .expect("bump-rule index present");
        let (outcome, patched_opt) = ws
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: bump_idx,
                    replacement_source: "rule [bump-rule]: bump(X:Int) => X +Int 2".to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("incremental patch on embedded-prelude workspace succeeds");
        assert_eq!(
            outcome,
            PatchOutcome::Applied {
                reemitted_sentences: 1,
            }
        );
        let patched = patched_opt.expect("patched workspace returned");
        validate_definition(patched.definition()).expect("patched KORE validates");
        assert_ne!(ws.definition_digest(), patched.definition_digest());
    }

    fn compile_priority_workspace(main_rule: &str) -> CompiledWorkspace {
        let prio = format!(
            r#"
            requires "base.k"
            module PRIO
              imports BASE
              syntax Exp ::= Int
                           | "dbl" "(" Int ")" [function, klabel(dbl)]

              rule [dbl-zero]: dbl(0) => 0 [priority(40)]
              {main_rule}
              rule [dbl-default]: dbl(X:Int) => X [owise]
            endmodule
            "#
        );
        let sources = [SourceFile::new("base.k", BASE_K), SourceFile::new("prio.k", prio)];
        let options = CompileOptions {
            main_file: PathBuf::from("prio.k"),
            main_module: "PRIO".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        CompiledWorkspace::compile_from_sources(&sources, &options, &NullTelemetrySink)
            .expect("priority workspace compiles")
    }

    #[test]
    fn patch_reemits_priority_siblings_and_reports_real_payload_checksum() {
        let original_main = "rule [dbl-main]: dbl(X:Int) => X +Int X requires X ==Int 1";
        let mutated_main = "rule [dbl-main]: dbl(X:Int) => X +Int 1 requires X ==Int 1";
        let original = compile_priority_workspace(original_main);
        let main_idx = original
            .sentence_index_for_label("dbl-main")
            .expect("dbl-main index");

        let (outcome, patched_opt) = original
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: main_idx,
                    replacement_source: mutated_main.to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("patch on a head with a priority sibling succeeds");
        assert_eq!(
            outcome,
            PatchOutcome::Applied {
                reemitted_sentences: 3,
            },
            "patched rule, its `[priority(N)]` sibling, and its `[owise]` sibling are re-emitted"
        );
        let patched = patched_opt.expect("patched workspace returned");

        let fresh = compile_priority_workspace(mutated_main);
        assert_eq!(patched.definition(), fresh.definition());
        assert_eq!(patched.definition_digest(), fresh.definition_digest());

        let encoded = encode_payload(&patched.bundle().payload).expect("patched payload encodes");
        assert_eq!(
            patched.manifest().payload_checksum,
            digest_bytes(&encoded),
            "patched manifest checksum must be the digest of the encoded patched payload"
        );
        let as_trait: &dyn FrontendWorkspace = &patched;
        assert_eq!(
            as_trait.manifest().payload_checksum,
            patched.manifest().payload_checksum
        );
    }

    #[test]
    fn hyphenated_labels_containing_declaration_keywords_patch_incrementally() {
        let original = compile_pair(
            "rule [eval-syntax-module-case]: eval(A:Int + B:Int) => A +Int B",
            "rule [step-imports-case]: step(A:Int + B:Int) => A +Int B",
        );
        let eval_idx = original
            .sentence_index_for_label("eval-syntax-module-case")
            .expect("eval label exists");
        let mutated_eval = "rule [eval-syntax-module-case]: eval(A:Int + B:Int) => A +Int 1";

        let (outcome, patched_opt) = original
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: eval_idx,
                    replacement_source: mutated_eval.to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("hyphenated label rule patches incrementally");
        assert_eq!(
            outcome,
            PatchOutcome::Applied {
                reemitted_sentences: 2,
            }
        );
        let patched = patched_opt.expect("patched workspace present");
        let fresh = compile_pair(
            mutated_eval,
            "rule [step-imports-case]: step(A:Int + B:Int) => A +Int B",
        );
        assert_eq!(patched.definition_digest(), fresh.definition_digest());
        assert_eq!(patched.definition(), fresh.definition());
    }

    #[test]
    fn chained_incremental_patches_and_bundle_roundtrip_match_fresh_compile() {
        let ws0 = compile_pair(
            "rule [eval-add]: eval(A:Int + B:Int) => A +Int B",
            "rule [step-zero]: step(A:Int + B:Int) => A +Int B requires A ==Int 0",
        );
        let eval_idx = ws0
            .sentence_index_for_label("eval-add")
            .expect("eval-add index");
        let step_idx = ws0
            .sentence_index_for_label("step-zero")
            .expect("step-zero index");

        let mutated_eval_1 = "rule [eval-add]: eval(A:Int + B:Int) => A +Int 1 requires B ==Int 0";
        let (_, ws1_opt) = ws0
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: eval_idx,
                    replacement_source: mutated_eval_1.to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect("first chained patch succeeds");
        let ws1 = ws1_opt.expect("ws1 present");

        let mutated_eval_2 = "rule [eval-add]: eval(A:Int + B:Int) => B +Int 2 requires A ==Int 1";
        let mutated_step = "rule [step-zero]: step(A:Int + B:Int) => B +Int 3 requires A ==Int 2";
        let (_, ws2_opt) = ws1
            .patch_rules_to_workspace(
                &[
                    RulePatch {
                        sentence_index: eval_idx,
                        replacement_source: mutated_eval_2.to_owned(),
                    },
                    RulePatch {
                        sentence_index: step_idx,
                        replacement_source: mutated_step.to_owned(),
                    },
                ],
                &NullTelemetrySink,
            )
            .expect("second chained patch succeeds");
        let ws2 = ws2_opt.expect("ws2 present");

        let fresh = compile_pair(mutated_eval_2, mutated_step);
        assert_eq!(ws2.definition_digest(), fresh.definition_digest());
        assert_eq!(ws2.definition(), fresh.definition());
        ws2.bundle()
            .verify_roundtrip()
            .expect("materialized patched bundle passes roundtrip verification");
    }

    #[test]
    fn incremental_patch_rejects_rhs_sort_mismatch_naming_rule() {
        let src = SourceFile::new(
            "patch-sort.k",
            r"
            module PATCH-SORT
              imports BOOL
              imports INT

              syntax Int ::= inc(Int) [function, total, symbol(inc)]

              rule [inc-rule]: inc(X:Int) => X +Int 1
            endmodule
            ",
        );
        let options = CompileOptions {
            main_file: PathBuf::from("patch-sort.k"),
            main_module: "PATCH-SORT".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let ws = CompiledWorkspace::compile_from_sources(&[src], &options, &NullTelemetrySink)
            .expect("valid definition compiles");
        let idx = ws
            .sentence_index_for_label("inc-rule")
            .expect("inc-rule index");
        let err = ws
            .patch_rules_to_workspace(
                &[RulePatch {
                    sentence_index: idx,
                    replacement_source: "rule [inc-rule]: inc(X:Int) => true".to_owned(),
                }],
                &NullTelemetrySink,
            )
            .expect_err("mismatched RHS sort in patch must fail")
            .to_string();
        assert!(
            err.contains("inc-rule")
                && err.contains("patch-sort.k:")
                && err.contains("`Int`")
                && err.contains("`Bool`"),
            "patch error must name rule, location, and sorts: {err}"
        );
    }

    #[test]
    fn workspace_competitor_heads_skip_simplification_and_non_executable_equations() {
        let src = SourceFile::new(
            "roles.k",
            r"
            module ROLES
              imports BOOL
              imports INT

              syntax Int ::= pick(Int) [function, symbol(pick)]

              rule [pick-zero]: pick(0) => 1
              rule [pick-simp]: pick(X:Int) => X [simplification]
              rule [pick-hidden]: pick(1) => 1 [non-executable]
              rule [pick-owise]: pick(_) => 2 [owise]
            endmodule
            ",
        );
        let options = CompileOptions {
            main_file: PathBuf::from("roles.k"),
            main_module: "ROLES".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let ws = CompiledWorkspace::compile_from_sources_with_profile(
            &[src],
            &options,
            CompileProfile::default(),
            &NullTelemetrySink,
        )
        .expect("definition compiles");
        let head_of = |label: &str| {
            let record = ws
                .base_rule_records
                .iter()
                .find(|r| r.label.as_deref() == Some(label))
                .expect("record for label");
            (super::competitor_head(record), super::owise_head(record))
        };
        assert_eq!(head_of("pick-zero"), (Some("Lblpick"), None));
        assert_eq!(head_of("pick-simp"), (None, None));
        assert_eq!(head_of("pick-hidden"), (None, None));
        assert_eq!(head_of("pick-owise"), (None, Some("Lblpick")));
    }
}
