//! Fused single-pass KORE definition preparers for LLVM and Haskell direct legs,
//! plus digest-cached symbol-signature parity verification.

use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::ops::ControlFlow;
use std::path::PathBuf;

use kayo_kore::{
    Attributes, ContentDigest, Definition, Identifier, Module, Pattern, Sentence, Sort, Variable,
    VariableKind, digest_definition, visit_pattern, visit_sort,
};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::cas::{ArtifactKind, CasStore, atomic_write, parse_digest_hex};
use crate::model::CheckError;

const PARITY_CACHE_DOMAIN: &[u8] = b"kayo-check:v1:symbol-signature-parity";
const PARITY_CACHE_DIR: &str = "parity-cache";

const SKIP_ATTRIBUTE: &str = "non-executable";
const HAS_DOMAIN_VALUES_ATTR: &str = "hasDomainValues";
const K_SEQUENCE_UNREAD_KEYS: [&str; 3] = ["constructor", "functional", "injective"];
const FREE_CONSTRUCTOR_MARKS: [&str; 3] = ["constructor", "functional", "injective"];

const EVALUATED_SYMBOL_MARKS: [&str; 11] = [
    "hook",
    "sortInjection",
    "anywhere",
    "assoc",
    "comm",
    "idem",
    "unit",
    "macro",
    "macro-rec",
    "alias",
    "alias-rec",
];

const CONSTRUCTOR_CONSISTENT_MARKS: [&str; 18] = [
    "total",
    "functional",
    "injective",
    "cell",
    "klabel",
    "symbol'Kywd'",
    "format",
    "color",
    "colors",
    "terminals",
    "priorities",
    "left",
    "right",
    "latex",
    "Source",
    "Location",
    "org'Stop'kframework'Stop'attributes'Stop'Source",
    "org'Stop'kframework'Stop'attributes'Stop'Location",
];

/// Backend target for single-pass KORE definition preparation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PreparationTarget {
    /// LLVM direct backend normalization pipeline.
    LlvmDirect,
    /// Haskell / reference-K direct backend normalization pipeline.
    HaskellDirect,
}

/// Counts of AST normalizations applied during single-pass definition preparation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreparationStats {
    /// Number of `\top` arguments on rewrite left-hand sides replaced with fresh variables.
    pub left_side_tops_named: usize,
    /// Number of `\and(\top, p)` or `\and(p, \top)` argument units simplified on rewrite left sides.
    pub left_side_top_units_simplified: usize,
    /// Number of function equation argument conjunctions terminated with `\top`.
    pub equation_arguments_terminated: usize,
    /// Number of equation membership variables bound as `\in(X, \and(P, X))`.
    pub membership_variables_bound: usize,
    /// Number of unapplied aliases containing `\mu`, `\nu`, or `\next` removed.
    pub unapplied_aliases_dropped: usize,
    /// Number of hooked sort declarations given `hasDomainValues{}()`.
    pub has_domain_values_added: usize,
    /// Number of rewrite sides wrapped as `\and{S}(\top{S}(), side)`.
    pub rewrite_sides_wrapped: usize,
    /// Number of rewrite sides already wrapped as `\and{S}(\top{S}(), side)`.
    pub rewrite_sides_already_wrapped: usize,
    /// Number of rewrite left-hand sides whose requires clause was moved first.
    pub rewrite_requires_moved_first: usize,
    /// Number of rewrite left-hand sides whose requires clause was already first.
    pub rewrite_requires_already_first: usize,
    /// Number of prelude sentences (`SortK`, `SortKItem`, `inj`, `inj` axiom) inserted.
    pub prelude_sentences_added: usize,
    /// Number of prelude sentences already present in the definition and reused.
    pub prelude_sentences_reused: usize,
    /// Number of `kseq` or `dotk` declarations whose attributes were aligned to the prelude.
    pub prelude_attributes_aligned: usize,
    /// Number of stated-fact axioms marked with `non-executable{}()`.
    pub stated_facts_skipped: usize,
    /// Number of unmarked symbols tagged as free constructors.
    pub free_constructors_marked: usize,
    /// Number of unmarked symbols left untagged (evaluated or hooked result sort).
    pub free_constructors_left: usize,
}

/// Result of a fused single-pass KORE definition preparation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreparedDefinition {
    /// Backend target that the definition was prepared for.
    pub target: PreparationTarget,
    /// Rewritten KORE definition AST.
    pub definition: Definition,
    /// Canonical `BLAKE3` content digest of the rewritten definition AST.
    pub digest: ContentDigest,
    /// Counts of all transformations applied during preparation.
    pub stats: PreparationStats,
    /// Whether evaluation of the prepared definition rests on the free-constructors hypothesis.
    pub assumes_free_constructors: bool,
}

/// Prepares a KORE [`Definition`] for the LLVM direct backend in a single fused AST pass.
///
/// Performs left-side `\top` naming and unit simplification, equation argument termination,
/// membership variable binding, unapplied fixpoint/next alias pruning, `hasDomainValues{}()`
/// insertion on hooked sorts, rewrite-side wrapping with requires-first ordering, `kseq`/`dotk`
/// prelude attribute alignment, single-module K prelude insertion, and `non-executable{}()`
/// marking on stated-fact axioms without reparsing or intermediate JSON dumps.
#[must_use]
pub fn prepare_llvm_definition(def: &Definition) -> PreparedDefinition {
    prepare_llvm_definition_with_starts(def, &[])
}

/// Prepares a KORE [`Definition`] for the LLVM direct backend in a single fused AST pass,
/// preserving any aliases referenced by `external_patterns` (such as a start program pattern).
#[must_use]
pub fn prepare_llvm_definition_with_starts(
    def: &Definition,
    external_patterns: &[Pattern],
) -> PreparedDefinition {
    let applied_names = collect_applied_symbols(def, external_patterns);
    let declared_symbols = collect_symbol_arity_table(def);
    let mut stats = PreparationStats::default();
    let mut rewritten = def.clone();

    for module in &mut rewritten.modules {
        let original = std::mem::take(&mut module.sentences);
        let mut next_sentences = Vec::with_capacity(original.len());

        for mut sentence in original {
            if let Sentence::AliasDecl {
                ref alias,
                ref right,
                ..
            } = sentence
                && !applied_names.contains(alias.as_str())
                && contains_fixpoint_or_next(right)
            {
                stats.unapplied_aliases_dropped += 1;
                continue;
            }

            prepare_llvm_sentence(&mut sentence, &declared_symbols, &mut stats);
            next_sentences.push(sentence);
        }

        module.sentences = next_sentences;
    }

    if rewritten.modules.len() == 1 {
        insert_llvm_k_prelude(&mut rewritten.modules[0], &mut stats);
    }

    let digest = digest_definition(&rewritten);
    PreparedDefinition {
        target: PreparationTarget::LlvmDirect,
        definition: rewritten,
        digest,
        stats,
        assumes_free_constructors: true,
    }
}

/// Prepares a KORE [`Definition`] for the Haskell / reference-K direct backend in a single
/// fused AST pass.
///
/// Performs `hasDomainValues{}()` insertion on hooked sorts, rewrite-side wrapping with
/// requires-first ordering, and free-constructor attribute marking on unmarked non-evaluated
/// symbols whose result sorts carry no hook attribute.
#[must_use]
pub fn prepare_haskell_definition(def: &Definition) -> PreparedDefinition {
    let hooked_sorts = collect_hooked_sort_names(def);
    let evaluated_symbols = collect_evaluated_symbol_names(def);
    let equated_symbols = collect_non_evaluated_equated_symbols(def, &evaluated_symbols);
    let mut stats = PreparationStats::default();
    let mut rewritten = def.clone();

    for module in &mut rewritten.modules {
        for sentence in &mut module.sentences {
            match sentence {
                Sentence::SortDecl { attributes, .. }
                | Sentence::HookedSortDecl { attributes, .. } => {
                    maybe_add_has_domain_values(attributes, &mut stats);
                }
                Sentence::SymbolDecl {
                    symbol,
                    result_sort,
                    attributes,
                    ..
                } => {
                    maybe_mark_free_constructor(
                        false,
                        symbol.as_str(),
                        result_sort,
                        attributes,
                        &hooked_sorts,
                        &equated_symbols,
                        &mut stats,
                    );
                }
                Sentence::HookedSymbolDecl {
                    symbol,
                    result_sort,
                    attributes,
                    ..
                } => {
                    maybe_mark_free_constructor(
                        true,
                        symbol.as_str(),
                        result_sort,
                        attributes,
                        &hooked_sorts,
                        &equated_symbols,
                        &mut stats,
                    );
                }
                Sentence::Axiom { pattern, .. } => {
                    if !has_off_spine_rewrites(pattern) {
                        wrap_spine_rewrites(pattern, &mut stats);
                    }
                }
                Sentence::Import { .. } | Sentence::AliasDecl { .. } | Sentence::Claim { .. } => {}
            }
        }
    }

    let digest = digest_definition(&rewritten);
    let assumes_free_constructors = stats.free_constructors_marked > 0;
    PreparedDefinition {
        target: PreparationTarget::HaskellDirect,
        definition: rewritten,
        digest,
        stats,
        assumes_free_constructors,
    }
}

/// Canonical signature extracted from a KORE symbol or hooked-symbol declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolSignature {
    /// Declared symbol name.
    pub name: String,
    /// Number of declared sort parameters.
    pub sort_param_count: usize,
    /// Argument sorts in declaration order.
    pub arg_sorts: Vec<Sort>,
    /// Declared result sort.
    pub result_sort: Sort,
    /// Whether the symbol was declared with `hooked-symbol`.
    pub hooked: bool,
}

/// Signature mismatch detected for a symbol declared in both compared definitions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolSignatureMismatch {
    /// Symbol name present in both definitions with differing signatures.
    pub name: String,
    /// Signature declared in the left-hand definition.
    pub lhs: SymbolSignature,
    /// Signature declared in the right-hand definition.
    pub rhs: SymbolSignature,
}

/// Result of comparing symbol signatures across two KORE definitions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolSignatureParityReport {
    /// Canonical `BLAKE3` digest of the left-hand definition.
    pub lhs_digest: ContentDigest,
    /// Canonical `BLAKE3` digest of the right-hand definition.
    pub rhs_digest: ContentDigest,
    /// Domain-separated `BLAKE3` cache key for `(lhs_digest, rhs_digest)`.
    pub pair_digest: ContentDigest,
    /// Number of symbols declared in both definitions with identical signatures.
    pub matched_symbols: usize,
    /// Symbols present in both definitions whose signatures differ.
    pub mismatches: Vec<SymbolSignatureMismatch>,
    /// Symbol names declared only in the left-hand definition (sorted lexicographically).
    pub lhs_only_symbols: Vec<String>,
    /// Symbol names declared only in the right-hand definition (sorted lexicographically).
    pub rhs_only_symbols: Vec<String>,
    /// `true` when this report was served from the digest cache without recomputing.
    #[serde(skip)]
    pub cache_hit: bool,
}

impl SymbolSignatureParityReport {
    /// Returns `true` when both definitions declare the exact same symbol names and signatures.
    #[must_use]
    pub const fn is_exact_parity(&self) -> bool {
        self.mismatches.is_empty()
            && self.lhs_only_symbols.is_empty()
            && self.rhs_only_symbols.is_empty()
    }

    /// Returns `true` when any shared symbol has a differing signature between the two definitions.
    #[must_use]
    pub const fn has_signature_mismatches(&self) -> bool {
        !self.mismatches.is_empty()
    }

    /// Returns `true` when all shared symbols have identical signatures and any asymmetric symbols
    /// fall strictly within the explicitly allowed side-specific symbol lists.
    #[must_use]
    pub fn is_compatible_with_asymmetric_allowlist(
        &self,
        allowed_left_only: &[&str],
        allowed_right_only: &[&str],
    ) -> bool {
        self.mismatches.is_empty()
            && self
                .lhs_only_symbols
                .iter()
                .all(|name| allowed_left_only.contains(&name.as_str()))
            && self
                .rhs_only_symbols
                .iter()
                .all(|name| allowed_right_only.contains(&name.as_str()))
    }
}

/// Computes the domain-separated `BLAKE3` cache key for a pair of definition digests.
#[must_use]
pub fn parity_pair_digest(lhs_digest: ContentDigest, rhs_digest: ContentDigest) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(PARITY_CACHE_DOMAIN);
    hasher.update(lhs_digest.as_bytes());
    hasher.update(rhs_digest.as_bytes());
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

/// Looks up a previously cached [`SymbolSignatureParityReport`] by precomputed definition digests.
///
/// # Errors
/// Returns an error if the cached pointer or backing CAS blob fails integrity verification or I/O.
pub fn lookup_cached_symbol_signature_parity(
    lhs_digest: ContentDigest,
    rhs_digest: ContentDigest,
    cache: &CasStore,
) -> Result<Option<SymbolSignatureParityReport>, CheckError> {
    let pair_digest = parity_pair_digest(lhs_digest, rhs_digest);
    let pointer_path = parity_pointer_path(cache, &pair_digest);
    let raw_hex = match fs::read_to_string(&pointer_path) {
        Ok(text) => text,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(CheckError::Io(err)),
    };
    let blob_digest = parse_digest_hex(raw_hex.trim())?;
    let Some(mut report) =
        cache.get_typed::<SymbolSignatureParityReport>(ArtifactKind::ProjectionValue, &blob_digest)?
    else {
        return Ok(None);
    };
    if report.lhs_digest != lhs_digest
        || report.rhs_digest != rhs_digest
        || report.pair_digest != pair_digest
    {
        return Ok(None);
    }
    report.cache_hit = true;
    Ok(Some(report))
}

/// Verifies exact symbol-signature parity (symbol name, sort parameter count, argument sorts,
/// result sort, and hookedness) between `lhs` and `rhs`.
///
/// When `cache` is provided, the resulting [`SymbolSignatureParityReport`] is cached in
/// [`CasStore`] keyed by `blake3(lhs_digest || rhs_digest)` so subsequent rows skip recomputation.
///
/// # Errors
/// Returns an error if reading from or persisting to `cache` fails.
pub fn check_symbol_signature_parity(
    lhs: &Definition,
    rhs: &Definition,
    cache: Option<&CasStore>,
) -> Result<SymbolSignatureParityReport, CheckError> {
    let lhs_digest = digest_definition(lhs);
    let rhs_digest = digest_definition(rhs);
    let pair_digest = parity_pair_digest(lhs_digest, rhs_digest);

    if let Some(store) = cache
        && let Some(cached) = lookup_cached_symbol_signature_parity(lhs_digest, rhs_digest, store)?
    {
        return Ok(cached);
    }

    let lhs_symbols = extract_symbol_signatures(lhs);
    let rhs_symbols = extract_symbol_signatures(rhs);

    let mut matched_symbols = 0_usize;
    let mut mismatches = Vec::new();
    let mut lhs_only_symbols = Vec::new();
    let mut rhs_only_symbols = Vec::new();

    for (name, lhs_sig) in &lhs_symbols {
        match rhs_symbols.get(name) {
            Some(rhs_sig) if lhs_sig == rhs_sig => matched_symbols += 1,
            Some(rhs_sig) => mismatches.push(SymbolSignatureMismatch {
                name: name.clone(),
                lhs: lhs_sig.clone(),
                rhs: rhs_sig.clone(),
            }),
            None => lhs_only_symbols.push(name.clone()),
        }
    }

    for name in rhs_symbols.keys() {
        if !lhs_symbols.contains_key(name) {
            rhs_only_symbols.push(name.clone());
        }
    }

    let report = SymbolSignatureParityReport {
        lhs_digest,
        rhs_digest,
        pair_digest,
        matched_symbols,
        mismatches,
        lhs_only_symbols,
        rhs_only_symbols,
        cache_hit: false,
    };

    if let Some(store) = cache {
        let blob_digest = store.put_typed(ArtifactKind::ProjectionValue, &report)?;
        let pointer_path = parity_pointer_path(store, &pair_digest);
        atomic_write(&pointer_path, blob_digest.to_string().as_bytes())?;
    }

    Ok(report)
}

fn parity_pointer_path(store: &CasStore, pair_digest: &ContentDigest) -> PathBuf {
    let hex = pair_digest.to_string();
    store
        .root()
        .join(PARITY_CACHE_DIR)
        .join(&hex[..2])
        .join(format!("{hex}.digest"))
}

fn extract_symbol_signatures(def: &Definition) -> BTreeMap<String, SymbolSignature> {
    let mut map = BTreeMap::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    ..
                } => {
                    map.insert(
                        symbol.as_str().to_owned(),
                        SymbolSignature {
                            name: symbol.as_str().to_owned(),
                            sort_param_count: sort_vars.len(),
                            arg_sorts: arg_sorts.to_vec(),
                            result_sort: result_sort.clone(),
                            hooked: false,
                        },
                    );
                }
                Sentence::HookedSymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    ..
                } => {
                    map.insert(
                        symbol.as_str().to_owned(),
                        SymbolSignature {
                            name: symbol.as_str().to_owned(),
                            sort_param_count: sort_vars.len(),
                            arg_sorts: arg_sorts.to_vec(),
                            result_sort: result_sort.clone(),
                            hooked: true,
                        },
                    );
                }
                _ => {}
            }
        }
    }
    map
}

fn empty_attr(name: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(name),
        sort_args: Box::new([]),
        args: Box::new([]),
    }
}

fn prepare_llvm_sentence(
    sentence: &mut Sentence,
    declared_symbols: &FxHashMap<String, (usize, usize)>,
    stats: &mut PreparationStats,
) {
    match sentence {
        Sentence::SortDecl { attributes, .. } | Sentence::HookedSortDecl { attributes, .. } => {
            maybe_add_has_domain_values(attributes, stats);
        }
        Sentence::SymbolDecl {
            symbol, attributes, ..
        } => {
            maybe_align_k_sequence_attributes(symbol.as_str(), attributes, stats);
        }
        Sentence::Axiom {
            sort_vars,
            pattern,
            attributes,
        } => {
            if contains_rewrite(pattern) {
                if !has_off_spine_rewrites(pattern) {
                    let mut used_vars = collect_all_variable_names(pattern);
                    let mut next_fresh = 0_usize;
                    rewrite_spine_left_tops(pattern, &mut used_vars, &mut next_fresh, stats);
                    wrap_spine_rewrites(pattern, stats);
                }
            } else {
                normalize_equation_axiom(pattern, stats);
                if attributes.find_by_symbol("simplification").is_none()
                    && is_stated_fact(declared_symbols, sort_vars, pattern)
                    && attributes.find_by_symbol(SKIP_ATTRIBUTE).is_none()
                {
                    attributes.0.push(empty_attr(SKIP_ATTRIBUTE));
                    stats.stated_facts_skipped += 1;
                }
            }
        }
        Sentence::Import { .. }
        | Sentence::HookedSymbolDecl { .. }
        | Sentence::AliasDecl { .. }
        | Sentence::Claim { .. } => {}
    }
}

fn maybe_add_has_domain_values(attributes: &mut Attributes, stats: &mut PreparationStats) {
    if attributes.find_by_symbol("hook").is_some()
        && attributes.find_by_symbol(HAS_DOMAIN_VALUES_ATTR).is_none()
    {
        attributes.0.push(empty_attr(HAS_DOMAIN_VALUES_ATTR));
        stats.has_domain_values_added += 1;
    }
}

fn maybe_align_k_sequence_attributes(
    symbol: &str,
    attributes: &mut Attributes,
    stats: &mut PreparationStats,
) {
    if symbol != "kseq" && symbol != "dotk" {
        return;
    }
    let all_unread = attributes.0.iter().all(|attr| {
        matches!(
            attr,
            Pattern::Application {
                symbol: head,
                sort_args,
                args,
            } if sort_args.is_empty()
                && args.is_empty()
                && K_SEQUENCE_UNREAD_KEYS.contains(&head.as_str())
        )
    });
    if !all_unread {
        return;
    }
    let expected: Vec<Pattern> = K_SEQUENCE_UNREAD_KEYS
        .into_iter()
        .map(empty_attr)
        .collect();
    if attributes.0 != expected {
        attributes.0 = expected;
        stats.prelude_attributes_aligned += 1;
    }
}

fn insert_llvm_k_prelude(module: &mut Module, stats: &mut PreparationStats) {
    let prelude_items = llvm_prelude_sentences();
    let mut to_prepend = Vec::new();
    let mut has_compatible_inj = false;

    for sentence in prelude_items {
        if let Some(name) = declared_sentence_name(&sentence) {
            let mut matching_decl = module
                .sentences
                .iter()
                .filter(|existing| declared_sentence_name(existing) == Some(name));
            match (matching_decl.next(), matching_decl.next()) {
                (None, _) => {
                    if name == "inj" {
                        has_compatible_inj = true;
                    }
                    to_prepend.push(sentence);
                    stats.prelude_sentences_added += 1;
                }
                (Some(single), None) if *single == sentence => {
                    if name == "inj" {
                        has_compatible_inj = true;
                    }
                    stats.prelude_sentences_reused += 1;
                }
                _ => {
                    // Existing conflicting declaration of this name: preserve as written.
                }
            }
        } else if module.sentences.iter().any(|existing| existing == &sentence) {
            stats.prelude_sentences_reused += 1;
        } else if has_compatible_inj {
            to_prepend.push(sentence);
            stats.prelude_sentences_added += 1;
        }
    }

    for kseq_sentence in [prelude_kseq_sentence(), prelude_dotk_sentence()] {
        if module
            .sentences
            .iter()
            .any(|existing| existing == &kseq_sentence)
        {
            stats.prelude_sentences_reused += 1;
        }
    }

    if !to_prepend.is_empty() {
        module.sentences.splice(0..0, to_prepend);
    }
}

fn llvm_prelude_sentences() -> Vec<Sentence> {
    let sort_k = Sentence::SortDecl {
        name: Identifier::new("SortK"),
        sort_vars: Box::new([]),
        attributes: Attributes::new(),
    };
    let sort_k_item = Sentence::SortDecl {
        name: Identifier::new("SortKItem"),
        sort_vars: Box::new([]),
        attributes: Attributes::new(),
    };
    let inj_decl = Sentence::SymbolDecl {
        symbol: Identifier::new("inj"),
        sort_vars: Box::new([Identifier::new("From"), Identifier::new("To")]),
        arg_sorts: Box::new([Sort::variable("From")]),
        result_sort: Sort::variable("To"),
        attributes: Attributes(vec![empty_attr("sortInjection")]),
    };
    let inj_axiom = Sentence::Axiom {
        sort_vars: Box::new([
            Identifier::new("S1"),
            Identifier::new("S2"),
            Identifier::new("S3"),
            Identifier::new("R"),
        ]),
        pattern: Box::new(Pattern::Equals {
            operand_sort: Box::new(Sort::variable("S3")),
            result_sort: Sort::variable("R"),
            left: Box::new(Pattern::Application {
                symbol: Identifier::new("inj"),
                sort_args: Box::new([Sort::variable("S2"), Sort::variable("S3")]),
                args: Box::new([Pattern::Application {
                    symbol: Identifier::new("inj"),
                    sort_args: Box::new([Sort::variable("S1"), Sort::variable("S2")]),
                    args: Box::new([Pattern::ElementVariable {
                        name: Identifier::new("T"),
                        sort: Sort::variable("S1"),
                    }]),
                }]),
            }),
            right: Box::new(Pattern::Application {
                symbol: Identifier::new("inj"),
                sort_args: Box::new([Sort::variable("S1"), Sort::variable("S3")]),
                args: Box::new([Pattern::ElementVariable {
                    name: Identifier::new("T"),
                    sort: Sort::variable("S1"),
                }]),
            }),
        }),
        attributes: Attributes(vec![empty_attr("simplification")]),
    };
    vec![sort_k, sort_k_item, inj_decl, inj_axiom]
}

fn prelude_kseq_sentence() -> Sentence {
    Sentence::SymbolDecl {
        symbol: Identifier::new("kseq"),
        sort_vars: Box::new([]),
        arg_sorts: Box::new([Sort::concrete("SortKItem"), Sort::concrete("SortK")]),
        result_sort: Sort::concrete("SortK"),
        attributes: Attributes(
            K_SEQUENCE_UNREAD_KEYS
                .into_iter()
                .map(empty_attr)
                .collect(),
        ),
    }
}

fn prelude_dotk_sentence() -> Sentence {
    Sentence::SymbolDecl {
        symbol: Identifier::new("dotk"),
        sort_vars: Box::new([]),
        arg_sorts: Box::new([]),
        result_sort: Sort::concrete("SortK"),
        attributes: Attributes(
            K_SEQUENCE_UNREAD_KEYS
                .into_iter()
                .map(empty_attr)
                .collect(),
        ),
    }
}

fn declared_sentence_name(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::SortDecl { name, .. } | Sentence::HookedSortDecl { name, .. } => {
            Some(name.as_str())
        }
        Sentence::SymbolDecl { symbol, .. } | Sentence::HookedSymbolDecl { symbol, .. } => {
            Some(symbol.as_str())
        }
        Sentence::AliasDecl { alias, .. } => Some(alias.as_str()),
        Sentence::Import { .. } | Sentence::Axiom { .. } | Sentence::Claim { .. } => None,
    }
}

fn collect_applied_symbols(
    def: &Definition,
    external_patterns: &[Pattern],
) -> FxHashSet<String> {
    let mut names = FxHashSet::default();
    let mut record = |pat: &Pattern| {
        let _ = visit_pattern(pat, &mut |node| {
            match node {
                Pattern::Application { symbol, .. }
                | Pattern::LeftAssoc { symbol, .. }
                | Pattern::RightAssoc { symbol, .. } => {
                    names.insert(symbol.as_str().to_owned());
                }
                _ => {}
            }
            ControlFlow::Continue(())
        });
    };

    for attr in &def.attributes.0 {
        record(attr);
    }
    for module in &def.modules {
        for attr in &module.attributes.0 {
            record(attr);
        }
        for sentence in &module.sentences {
            for attr in &sentence.attributes().0 {
                record(attr);
            }
            match sentence {
                Sentence::AliasDecl { right, .. } => record(right),
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    record(pattern);
                }
                _ => {}
            }
        }
    }
    for pat in external_patterns {
        record(pat);
    }
    names
}

fn contains_fixpoint_or_next(pattern: &Pattern) -> bool {
    visit_pattern(pattern, &mut |node| {
        if matches!(
            node,
            Pattern::Mu { .. } | Pattern::Nu { .. } | Pattern::Next { .. }
        ) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn contains_rewrite(pattern: &Pattern) -> bool {
    visit_pattern(pattern, &mut |node| {
        if matches!(node, Pattern::Rewrites { .. }) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn has_off_spine_rewrites(pattern: &Pattern) -> bool {
    let mut stack = vec![pattern];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::Rewrites { left, right, .. } => {
                if contains_rewrite(left) || contains_rewrite(right) {
                    return true;
                }
            }
            Pattern::Implies { left, right, .. } => {
                if contains_rewrite(left) {
                    return true;
                }
                stack.push(right);
            }
            Pattern::And { args, .. } => {
                for arg in args {
                    stack.push(arg);
                }
            }
            other => {
                if contains_rewrite(other) {
                    return true;
                }
            }
        }
    }
    false
}

fn collect_all_variable_names(pattern: &Pattern) -> FxHashSet<String> {
    let mut used = FxHashSet::default();
    let _ = visit_pattern(pattern, &mut |node| {
        match node {
            Pattern::ElementVariable { name, .. } | Pattern::SetVariable { name, .. } => {
                used.insert(name.as_str().to_owned());
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => {
                used.insert(variable.name.as_str().to_owned());
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
    used
}

fn rewrite_spine_left_tops(
    pattern: &mut Pattern,
    used: &mut FxHashSet<String>,
    next_fresh: &mut usize,
    stats: &mut PreparationStats,
) {
    match pattern {
        Pattern::Rewrites { left, .. } => {
            rewrite_left_side_tops(left, used, next_fresh, stats);
        }
        Pattern::Implies { right, .. } => {
            rewrite_spine_left_tops(right, used, next_fresh, stats);
        }
        Pattern::And { args, .. } => {
            for arg in args {
                rewrite_spine_left_tops(arg, used, next_fresh, stats);
            }
        }
        _ => {}
    }
}

fn rewrite_left_side_tops(
    side: &mut Pattern,
    used: &mut FxHashSet<String>,
    next_fresh: &mut usize,
    stats: &mut PreparationStats,
) {
    match side {
        Pattern::And { args, .. } => {
            for arg in args {
                rewrite_left_side_tops(arg, used, next_fresh, stats);
            }
        }
        Pattern::Application { args, .. } => {
            for arg in args {
                rewrite_left_application_arg(arg, used, next_fresh, stats);
            }
        }
        _ => {}
    }
}

fn rewrite_left_application_arg(
    arg: &mut Pattern,
    used: &mut FxHashSet<String>,
    next_fresh: &mut usize,
    stats: &mut PreparationStats,
) {
    loop {
        let keep_idx = match arg {
            Pattern::And { sort, args } if args.len() == 2 => {
                if is_top_at(&args[0], sort) {
                    Some(1_usize)
                } else if is_top_at(&args[1], sort) {
                    Some(0_usize)
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(keep) = keep_idx else {
            break;
        };
        let placeholder = Pattern::StringLiteral(String::new());
        let mut old = std::mem::replace(arg, placeholder);
        if let Pattern::And { ref mut args, .. } = old {
            *arg = std::mem::replace(&mut args[keep], Pattern::StringLiteral(String::new()));
            stats.left_side_top_units_simplified += 1;
        }
    }

    match arg {
        Pattern::Top { sort } => {
            let fresh = allocate_fresh_top_var(used, next_fresh);
            *arg = Pattern::ElementVariable {
                name: Identifier::new(fresh),
                sort: sort.clone(),
            };
            stats.left_side_tops_named += 1;
        }
        Pattern::Application { args, .. } => {
            for child in args {
                rewrite_left_application_arg(child, used, next_fresh, stats);
            }
        }
        _ => {}
    }
}

fn allocate_fresh_top_var(used: &mut FxHashSet<String>, next_fresh: &mut usize) -> String {
    loop {
        let idx = *next_fresh;
        *next_fresh += 1;
        let candidate = format!("VarTop{idx}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
    }
}

fn wrap_spine_rewrites(pattern: &mut Pattern, stats: &mut PreparationStats) {
    match pattern {
        Pattern::Rewrites { sort, left, right } => {
            wrap_rewrite_left(left, sort, stats);
            wrap_rewrite_right(right, sort, stats);
        }
        Pattern::Implies { right, .. } => {
            wrap_spine_rewrites(right, stats);
        }
        Pattern::And { args, .. } => {
            for arg in args {
                wrap_spine_rewrites(arg, stats);
            }
        }
        _ => {}
    }
}

fn wrap_rewrite_left(side: &mut Pattern, sort: &Sort, stats: &mut PreparationStats) {
    if is_wrapped_with_top(side, sort) {
        stats.rewrite_sides_already_wrapped += 1;
        return;
    }
    if let Pattern::And {
        sort: and_sort,
        args,
    } = side
        && and_sort == sort
        && args.len() == 2
    {
        let first_req = is_requires_clause(&args[0], sort);
        let second_req = is_requires_clause(&args[1], sort);
        if first_req && !second_req {
            stats.rewrite_requires_already_first += 1;
            return;
        }
        if !first_req && second_req {
            args.swap(0, 1);
            stats.rewrite_requires_moved_first += 1;
            return;
        }
    }
    wrap_side_with_top(side, sort, stats);
}

fn wrap_rewrite_right(side: &mut Pattern, sort: &Sort, stats: &mut PreparationStats) {
    if is_wrapped_with_top(side, sort) {
        stats.rewrite_sides_already_wrapped += 1;
        return;
    }
    wrap_side_with_top(side, sort, stats);
}

fn wrap_side_with_top(side: &mut Pattern, sort: &Sort, stats: &mut PreparationStats) {
    let inner = std::mem::replace(side, Pattern::Top { sort: sort.clone() });
    *side = Pattern::And {
        sort: sort.clone(),
        args: Box::new([Pattern::Top { sort: sort.clone() }, inner]),
    };
    stats.rewrite_sides_wrapped += 1;
}

fn is_top_at(pattern: &Pattern, sort: &Sort) -> bool {
    matches!(pattern, Pattern::Top { sort: top_sort } if top_sort == sort)
}

fn is_wrapped_with_top(pattern: &Pattern, sort: &Sort) -> bool {
    matches!(
        pattern,
        Pattern::And { sort: and_sort, args }
            if and_sort == sort && args.len() == 2 && is_top_at(&args[0], sort)
    )
}

fn is_requires_clause(pattern: &Pattern, sort: &Sort) -> bool {
    matches!(
        pattern,
        Pattern::Equals {
            operand_sort,
            result_sort,
            right,
            ..
        } if result_sort == sort
            && matches!(
                right.as_ref(),
                Pattern::DomainValue { sort: dv_sort, value }
                    if dv_sort == operand_sort.as_ref() && value == "true"
            )
    )
}

fn normalize_equation_axiom(pattern: &mut Pattern, stats: &mut PreparationStats) {
    let Pattern::Implies {
        left: premise,
        right: conclusion,
        ..
    } = pattern
    else {
        return;
    };
    let Pattern::Equals {
        left: eq_lhs,
        right: eq_rhs,
        ..
    } = conclusion.as_ref()
    else {
        return;
    };
    if !matches!(eq_lhs.as_ref(), Pattern::Application { .. }) {
        return;
    }

    let mut needed = free_element_variables(eq_rhs);
    let Some((requires, arg_conj)) = split_equation_premise_mut(premise) else {
        return;
    };
    needed.extend(free_element_variables(requires));
    normalize_argument_conjunction(arg_conj, &needed, stats);
}

fn split_equation_premise_mut(premise: &mut Pattern) -> Option<(&Pattern, &mut Pattern)> {
    let Pattern::And { args, .. } = premise else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let is_owise = matches!(args[0], Pattern::Not { .. })
        && matches!(&args[1], Pattern::And { args: inner, .. } if inner.len() == 2);
    if is_owise {
        let Pattern::And { args: inner, .. } = &mut args[1] else {
            return None;
        };
        let [requires, arg_conj] = inner.as_mut() else {
            return None;
        };
        Some((requires, arg_conj))
    } else {
        let [requires, arg_conj] = args.as_mut() else {
            return None;
        };
        Some((requires, arg_conj))
    }
}

fn normalize_argument_conjunction(
    mut current: &mut Pattern,
    needed: &FxHashSet<(String, Sort)>,
    stats: &mut PreparationStats,
) {
    loop {
        let is_in_pair = matches!(
            current,
            Pattern::And { args, .. } if args.len() == 2 && matches!(args[0], Pattern::In { .. })
        );
        if is_in_pair {
            let Pattern::And { args, .. } = current else {
                return;
            };
            let [head, tail] = args.as_mut() else {
                return;
            };
            maybe_bind_membership_var(head, needed, stats);
            current = tail;
            continue;
        }

        if matches!(current, Pattern::In { .. }) {
            maybe_bind_membership_var(current, needed, stats);
            let Pattern::In { result_sort, .. } = current else {
                return;
            };
            let result_sort = result_sort.clone();
            let inner = std::mem::replace(
                current,
                Pattern::Top {
                    sort: result_sort.clone(),
                },
            );
            *current = Pattern::And {
                sort: result_sort.clone(),
                args: Box::new([inner, Pattern::Top { sort: result_sort }]),
            };
            stats.equation_arguments_terminated += 1;
        }
        return;
    }
}

fn maybe_bind_membership_var(
    pattern: &mut Pattern,
    needed: &FxHashSet<(String, Sort)>,
    stats: &mut PreparationStats,
) {
    let Pattern::In {
        operand_sort,
        left,
        right,
        ..
    } = pattern
    else {
        return;
    };
    let Pattern::ElementVariable { name, sort } = left.as_ref() else {
        return;
    };
    let key = (name.as_str().to_owned(), sort.clone());
    if !needed.contains(&key) || free_element_variables(right).contains(&key) {
        return;
    }
    let inner = std::mem::replace(
        right.as_mut(),
        Pattern::Top {
            sort: (**operand_sort).clone(),
        },
    );
    **right = Pattern::And {
        sort: (**operand_sort).clone(),
        args: Box::new([
            inner,
            Pattern::ElementVariable {
                name: name.clone(),
                sort: sort.clone(),
            },
        ]),
    };
    stats.membership_variables_bound += 1;
}

fn free_element_variables(pattern: &Pattern) -> FxHashSet<(String, Sort)> {
    enum Step<'a> {
        Enter(&'a Pattern),
        LeaveBinder,
    }

    let mut result = FxHashSet::default();
    let mut bound: Vec<(&str, &Sort)> = Vec::new();
    let mut stack = vec![Step::Enter(pattern)];

    while let Some(step) = stack.pop() {
        match step {
            Step::LeaveBinder => {
                let _ = bound.pop();
            }
            Step::Enter(node) => match node {
                Pattern::ElementVariable { name, sort } => {
                    let is_bound = bound
                        .iter()
                        .any(|&(b_name, b_sort)| b_name == name.as_str() && b_sort == sort);
                    if !is_bound {
                        result.insert((name.as_str().to_owned(), sort.clone()));
                    }
                }
                Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
                    if variable.kind == VariableKind::Element {
                        bound.push((variable.name.as_str(), &variable.sort));
                        stack.push(Step::LeaveBinder);
                    }
                    stack.push(Step::Enter(body));
                }
                Pattern::Mu { body, .. }
                | Pattern::Nu { body, .. }
                | Pattern::Not { arg: body, .. }
                | Pattern::Ceil { arg: body, .. }
                | Pattern::Floor { arg: body, .. }
                | Pattern::Next { arg: body, .. } => {
                    stack.push(Step::Enter(body));
                }
                Pattern::Application { args, .. }
                | Pattern::And { args, .. }
                | Pattern::Or { args, .. }
                | Pattern::LeftAssoc { args, .. }
                | Pattern::RightAssoc { args, .. } => {
                    for child in args.iter().rev() {
                        stack.push(Step::Enter(child));
                    }
                }
                Pattern::Implies { left, right, .. }
                | Pattern::Iff { left, right, .. }
                | Pattern::Equals { left, right, .. }
                | Pattern::In { left, right, .. }
                | Pattern::Rewrites { left, right, .. } => {
                    stack.push(Step::Enter(right));
                    stack.push(Step::Enter(left));
                }
                Pattern::SetVariable { .. }
                | Pattern::StringLiteral(_)
                | Pattern::DomainValue { .. }
                | Pattern::Top { .. }
                | Pattern::Bottom { .. } => {}
            },
        }
    }

    result
}

fn collect_symbol_arity_table(def: &Definition) -> FxHashMap<String, (usize, usize)> {
    let mut table: FxHashMap<String, (usize, usize)> = FxHashMap::default();
    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl {
                    symbol, sort_vars, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, sort_vars, ..
                } => {
                    let entry = table
                        .entry(symbol.as_str().to_owned())
                        .or_insert((0, sort_vars.len()));
                    entry.0 += 1;
                    entry.1 = sort_vars.len();
                }
                _ => {}
            }
        }
    }
    table
}

fn is_stated_fact(
    declared_symbols: &FxHashMap<String, (usize, usize)>,
    axiom_sort_vars: &[Identifier],
    pattern: &Pattern,
) -> bool {
    match pattern {
        Pattern::Exists { variable, body, .. } => {
            is_one_value_fact(declared_symbols, axiom_sort_vars, variable, body).is_some()
        }
        Pattern::Forall { .. } => {
            let mut binders: Vec<&Variable> = Vec::new();
            let mut inner = pattern;
            while let Pattern::Forall { variable, body, .. } = inner {
                binders.push(variable.as_ref());
                inner = body;
            }
            let Pattern::Exists { variable, body, .. } = inner else {
                return false;
            };
            let Some(args) = is_one_value_fact(declared_symbols, axiom_sort_vars, variable, body)
            else {
                return false;
            };
            let mut seen_binders = FxHashSet::default();
            binders.iter().all(|b| {
                b.kind == VariableKind::Element
                    && args
                        .iter()
                        .any(|(name, sort)| *name == b.name.as_str() && *sort == &b.sort)
                    && seen_binders.insert(b.name.as_str())
            })
        }
        Pattern::Not { arg, .. } => is_apart_fact(declared_symbols, arg),
        Pattern::Implies { left, right, .. } => is_one_way_fact(declared_symbols, left, right),
        _ => false,
    }
}

fn is_one_value_fact<'p>(
    declared_symbols: &FxHashMap<String, (usize, usize)>,
    axiom_sort_vars: &[Identifier],
    bound_var: &Variable,
    body: &'p Pattern,
) -> Option<Vec<(&'p str, &'p Sort)>> {
    if bound_var.kind != VariableKind::Element {
        return None;
    }
    let Pattern::Equals { left, right, .. } = body else {
        return None;
    };
    let app = match (left.as_ref(), right.as_ref()) {
        (Pattern::ElementVariable { name, sort }, other)
        | (other, Pattern::ElementVariable { name, sort })
            if name == &bound_var.name && sort == &bound_var.sort =>
        {
            other
        }
        _ => return None,
    };
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = app
    else {
        return None;
    };
    let &(decl_count, decl_sort_params) = declared_symbols.get(symbol.as_str())?;
    if decl_count != 1 || sort_args.len() != decl_sort_params {
        return None;
    }
    for sort_arg in sort_args {
        let mut all_bound = true;
        let _ = visit_sort(sort_arg, &mut |node| {
            if let Sort::Variable(var) = node
                && !axiom_sort_vars.contains(var)
            {
                all_bound = false;
                return ControlFlow::Break(());
            }
            ControlFlow::Continue(())
        });
        if !all_bound {
            return None;
        }
    }
    let vars = element_var_args(args)?;
    let mut seen = FxHashSet::default();
    seen.insert(bound_var.name.as_str());
    vars.iter()
        .all(|(name, _)| seen.insert(*name))
        .then_some(vars)
}

fn is_apart_fact(declared_symbols: &FxHashMap<String, (usize, usize)>, pattern: &Pattern) -> bool {
    let Some([left, right]) = two_conjuncts(pattern) else {
        return false;
    };
    let (Some((f, xs)), Some((g, ys))) = (
        plain_var_application(declared_symbols, left),
        plain_var_application(declared_symbols, right),
    ) else {
        return false;
    };
    if f == g {
        return false;
    }
    let mut seen = FxHashSet::default();
    xs.iter().all(|(name, _)| seen.insert(*name)) && ys.iter().all(|(name, _)| seen.insert(*name))
}

fn is_one_way_fact(
    declared_symbols: &FxHashMap<String, (usize, usize)>,
    left: &Pattern,
    right: &Pattern,
) -> bool {
    let Some([first, second]) = two_conjuncts(left) else {
        return false;
    };
    let (Some((f, xs)), Some((f_again, ys))) = (
        plain_var_application(declared_symbols, first),
        plain_var_application(declared_symbols, second),
    ) else {
        return false;
    };
    if f != f_again || xs.len() != ys.len() {
        return false;
    }
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = right
    else {
        return false;
    };
    if symbol.as_str() != f || !sort_args.is_empty() || args.len() != xs.len() {
        return false;
    }
    let mut seen = FxHashSet::default();
    if !xs.iter().all(|(name, _)| seen.insert(*name))
        || !ys.iter().all(|(name, _)| seen.insert(*name))
    {
        return false;
    }
    args.iter().zip(xs.iter().zip(&ys)).all(|(arg, (x, y))| {
        two_conjuncts(arg).is_some_and(|[a, b]| {
            let a_var = as_elem_var(a);
            let b_var = as_elem_var(b);
            (a_var == Some(*x) && b_var == Some(*y)) || (a_var == Some(*y) && b_var == Some(*x))
        })
    })
}

fn two_conjuncts(pattern: &Pattern) -> Option<[&Pattern; 2]> {
    match pattern {
        Pattern::And { args, .. } => match args.as_ref() {
            [left, right] => Some([left, right]),
            _ => None,
        },
        _ => None,
    }
}

fn as_elem_var(pattern: &Pattern) -> Option<(&str, &Sort)> {
    match pattern {
        Pattern::ElementVariable { name, sort } => Some((name.as_str(), sort)),
        _ => None,
    }
}

fn element_var_args(args: &[Pattern]) -> Option<Vec<(&str, &Sort)>> {
    args.iter().map(as_elem_var).collect()
}

fn plain_var_application<'p>(
    declared_symbols: &FxHashMap<String, (usize, usize)>,
    pattern: &'p Pattern,
) -> Option<(&'p str, Vec<(&'p str, &'p Sort)>)> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = pattern
    else {
        return None;
    };
    let &(decl_count, decl_sort_params) = declared_symbols.get(symbol.as_str())?;
    if decl_count != 1 || decl_sort_params != 0 || !sort_args.is_empty() {
        return None;
    }
    Some((symbol.as_str(), element_var_args(args)?))
}

fn collect_hooked_sort_names(def: &Definition) -> FxHashSet<String> {
    let mut sorts = FxHashSet::default();
    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SortDecl {
                    name, attributes, ..
                }
                | Sentence::HookedSortDecl {
                    name, attributes, ..
                } if attributes.find_by_symbol("hook").is_some() => {
                    sorts.insert(name.as_str().to_owned());
                }
                _ => {}
            }
        }
    }
    sorts
}

fn collect_evaluated_symbol_names(def: &Definition) -> FxHashSet<String> {
    let mut evaluated = FxHashSet::default();
    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::HookedSymbolDecl { symbol, .. } => {
                    evaluated.insert(symbol.as_str().to_owned());
                }
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                } if attributes.find_by_symbol("function").is_some()
                    || EVALUATED_SYMBOL_MARKS
                        .iter()
                        .any(|mark| attributes.find_by_symbol(mark).is_some()) =>
                {
                    evaluated.insert(symbol.as_str().to_owned());
                }
                _ => {}
            }
        }
    }
    evaluated
}

fn collect_non_evaluated_equated_symbols(
    def: &Definition,
    evaluated_symbols: &FxHashSet<String>,
) -> FxHashSet<String> {
    let mut equated = FxHashSet::default();
    for module in &def.modules {
        for sentence in &module.sentences {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let mut stack = vec![pattern.as_ref()];
            while let Some(node) = stack.pop() {
                match node {
                    Pattern::Implies { right, .. } => stack.push(right),
                    Pattern::And { args, .. } => {
                        for arg in args {
                            stack.push(arg);
                        }
                    }
                    Pattern::Equals { left, right, .. } => {
                        let left_head = application_head(left);
                        let right_head = application_head(right);
                        let left_eval =
                            left_head.is_some_and(|name| evaluated_symbols.contains(name));
                        let right_eval =
                            right_head.is_some_and(|name| evaluated_symbols.contains(name));
                        if !left_eval && !right_eval {
                            if let Some(name) = left_head {
                                equated.insert(name.to_owned());
                            }
                            if let Some(name) = right_head {
                                equated.insert(name.to_owned());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    equated
}

fn application_head(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Application { symbol, .. } => Some(symbol.as_str()),
        _ => None,
    }
}

fn maybe_mark_free_constructor(
    hooked_keyword: bool,
    symbol: &str,
    result_sort: &Sort,
    attributes: &mut Attributes,
    hooked_sorts: &FxHashSet<String>,
    equated_symbols: &FxHashSet<String>,
    stats: &mut PreparationStats,
) {
    if attributes.find_by_symbol("function").is_some()
        || attributes.find_by_symbol("constructor").is_some()
    {
        return;
    }

    if hooked_keyword
        || EVALUATED_SYMBOL_MARKS
            .iter()
            .any(|mark| attributes.find_by_symbol(mark).is_some())
    {
        stats.free_constructors_left += 1;
        return;
    }

    let all_consistent = attributes.0.iter().all(|attr| {
        matches!(
            attr,
            Pattern::Application { symbol: head, .. }
                if CONSTRUCTOR_CONSISTENT_MARKS.contains(&head.as_str())
        )
    });
    if !all_consistent {
        stats.free_constructors_left += 1;
        return;
    }

    if let Sort::Actual { name, .. } = result_sort
        && hooked_sorts.contains(name.as_str())
    {
        stats.free_constructors_left += 1;
        return;
    }

    if equated_symbols.contains(symbol) {
        stats.free_constructors_left += 1;
        return;
    }

    for mark in FREE_CONSTRUCTOR_MARKS {
        if attributes.find_by_symbol(mark).is_none() {
            attributes.0.push(empty_attr(mark));
        }
    }
    stats.free_constructors_marked += 1;
}

#[cfg(test)]
mod tests {
    use kayo_kore::{Sentence, digest_definition, parse_definition};
    use tempfile::tempdir;

    use super::{
        PreparationTarget, check_symbol_signature_parity, lookup_cached_symbol_signature_parity,
        prepare_haskell_definition, prepare_llvm_definition,
    };
    use crate::cas::CasStore;

    #[test]
    fn prepare_llvm_definition_fuses_identities_prelude_domain_values_and_skips() {
        let source = r#"
        []
        module SAMPLE
          hooked-sort SortBool{} [hook{}("BOOL.Bool")]
          hooked-sort SortInt{} [hook{}("INT.Int")]
          sort SortS{} []
          symbol c{}(SortS{}) : SortS{} [constructor{}()]
          symbol d{}(SortS{}) : SortS{} [constructor{}()]
          symbol f{}(SortS{}) : SortS{} [function{}()]
          symbol pred{}(SortS{}) : SortBool{} [function{}()]
          alias unusedLoop{}(SortS{}) : SortS{} where unusedLoop{}(X:SortS{}) := \mu{}(@A:SortS{}, \next{SortS{}}(@A:SortS{})) []
          axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(c{}(\and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())), \equals{SortBool{}, SortS{}}(pred{}(X:SortS{}), \dv{SortBool{}}("true"))),
            d{}(X:SortS{})
          ) []
          axiom{R} \implies{R}(
            \and{R}(\top{R}(), \in{SortS{}, R}(Y:SortS{}, c{}(Z:SortS{}))),
            \equals{SortS{}, R}(f{}(Y:SortS{}), Y:SortS{})
          ) []
          axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, c{}(A:SortS{}))) []
          axiom{} \not{SortS{}}(\and{SortS{}}(c{}(A:SortS{}), d{}(B:SortS{}))) []
        endmodule []
        "#;

        let def = parse_definition(source).expect("parse sample KORE definition");
        let prepared = prepare_llvm_definition(&def);

        assert_eq!(prepared.target, PreparationTarget::LlvmDirect);
        assert!(prepared.assumes_free_constructors);
        assert_eq!(prepared.digest, digest_definition(&prepared.definition));
        assert_eq!(prepared.stats.unapplied_aliases_dropped, 1);
        assert_eq!(prepared.stats.has_domain_values_added, 2);
        assert_eq!(prepared.stats.left_side_top_units_simplified, 1);
        assert_eq!(prepared.stats.left_side_tops_named, 1);
        assert_eq!(prepared.stats.rewrite_requires_moved_first, 1);
        assert_eq!(prepared.stats.rewrite_sides_wrapped, 1);
        assert_eq!(prepared.stats.equation_arguments_terminated, 1);
        assert_eq!(prepared.stats.membership_variables_bound, 1);
        assert_eq!(prepared.stats.prelude_sentences_added, 4);
        assert_eq!(prepared.stats.stated_facts_skipped, 2);

        let module = &prepared.definition.modules[0];
        assert!(
            !module
                .sentences
                .iter()
                .any(|s| matches!(s, Sentence::AliasDecl { .. }))
        );
        let skipped_axioms = module
            .sentences
            .iter()
            .filter(|s| {
                matches!(s, Sentence::Axiom { attributes, .. } if attributes.find_by_symbol("non-executable").is_some())
            })
            .count();
        assert_eq!(skipped_axioms, 2);

        // Re-running on the already-prepared definition must be idempotent.
        let second = prepare_llvm_definition(&prepared.definition);
        assert_eq!(second.digest, prepared.digest);
        assert_eq!(second.stats.has_domain_values_added, 0);
        assert_eq!(second.stats.prelude_sentences_added, 0);
        assert_eq!(second.stats.prelude_sentences_reused, 4);
        assert_eq!(second.stats.stated_facts_skipped, 0);
        assert_eq!(second.stats.rewrite_sides_wrapped, 0);
    }

    #[test]
    fn prepare_haskell_definition_marks_free_constructors_and_respects_hooked_sorts() {
        let source = r#"
        []
        module SAMPLE
          hooked-sort SortInt{} [hook{}("INT.Int")]
          sort SortState{} []
          symbol step{}(SortState{}) : SortState{} []
          symbol done{}() : SortState{} []
          symbol boxInt{}(SortInt{}) : SortInt{} []
          symbol evalFn{}(SortState{}) : SortState{} [function{}()]
          axiom{} \rewrites{SortState{}}(step{}(X:SortState{}), done{}()) []
        endmodule []
        "#;

        let def = parse_definition(source).expect("parse sample KORE definition");
        let prepared = prepare_haskell_definition(&def);

        assert_eq!(prepared.target, PreparationTarget::HaskellDirect);
        assert!(prepared.assumes_free_constructors);
        assert_eq!(prepared.digest, digest_definition(&prepared.definition));
        assert_eq!(prepared.stats.has_domain_values_added, 1);
        assert_eq!(prepared.stats.rewrite_sides_wrapped, 2);
        assert_eq!(prepared.stats.free_constructors_marked, 2);
        assert_eq!(prepared.stats.free_constructors_left, 1);

        let module = &prepared.definition.modules[0];
        let step_decl = module
            .sentences
            .iter()
            .find(|s| matches!(s, Sentence::SymbolDecl { symbol, .. } if symbol.as_str() == "step"))
            .expect("step symbol present");
        assert!(step_decl.attributes().find_by_symbol("constructor").is_some());
        assert!(step_decl.attributes().find_by_symbol("functional").is_some());
        assert!(step_decl.attributes().find_by_symbol("injective").is_some());

        let box_int_decl = module
            .sentences
            .iter()
            .find(|s| matches!(s, Sentence::SymbolDecl { symbol, .. } if symbol.as_str() == "boxInt"))
            .expect("boxInt symbol present");
        assert!(
            box_int_decl
                .attributes()
                .find_by_symbol("constructor")
                .is_none()
        );
    }

    #[test]
    fn symbol_signature_parity_detects_matches_mismatches_and_hits_cas_cache() {
        let dir = tempdir().expect("create tempdir");
        let cas = CasStore::open(dir.path().join("cas")).expect("open cas");

        let lhs_src = r"
        []
        module A
          sort SortInt{} []
          sort SortBool{} []
          symbol add{}(SortInt{}, SortInt{}) : SortInt{} []
          symbol leftOnly{}() : SortBool{} []
        endmodule []
        ";
        let rhs_same_src = r"
        []
        module B
          sort SortInt{} []
          sort SortBool{} []
          symbol add{}(SortInt{}, SortInt{}) : SortInt{} []
          symbol leftOnly{}() : SortBool{} []
        endmodule []
        ";
        let rhs_diff_src = r"
        []
        module B
          sort SortInt{} []
          sort SortBool{} []
          symbol add{S}(SortInt{}, SortInt{}) : SortBool{} []
          symbol rightOnly{}() : SortInt{} []
        endmodule []
        ";

        let lhs = parse_definition(lhs_src).expect("parse lhs");
        let rhs_same = parse_definition(rhs_same_src).expect("parse rhs_same");
        let rhs_diff = parse_definition(rhs_diff_src).expect("parse rhs_diff");

        let cold_match =
            check_symbol_signature_parity(&lhs, &rhs_same, Some(&cas)).expect("cold parity check");
        assert!(!cold_match.cache_hit);
        assert!(cold_match.is_exact_parity());
        assert_eq!(cold_match.matched_symbols, 2);

        let warm_match =
            check_symbol_signature_parity(&lhs, &rhs_same, Some(&cas)).expect("warm parity check");
        assert!(warm_match.cache_hit);
        assert!(warm_match.is_exact_parity());
        assert_eq!(warm_match.pair_digest, cold_match.pair_digest);

        let by_digests = lookup_cached_symbol_signature_parity(
            digest_definition(&lhs),
            digest_definition(&rhs_same),
            &cas,
        )
        .expect("digest lookup")
        .expect("cached report present");
        assert!(by_digests.cache_hit);
        assert_eq!(by_digests.matched_symbols, 2);

        let diff_report =
            check_symbol_signature_parity(&lhs, &rhs_diff, Some(&cas)).expect("diff parity check");
        assert!(!diff_report.cache_hit);
        assert!(!diff_report.is_exact_parity());
        assert!(diff_report.has_signature_mismatches());
        assert_eq!(diff_report.mismatches.len(), 1);
        assert_eq!(diff_report.mismatches[0].name, "add");
        assert_eq!(diff_report.lhs_only_symbols, vec!["leftOnly".to_owned()]);
        assert_eq!(diff_report.rhs_only_symbols, vec!["rightOnly".to_owned()]);
    }
}
