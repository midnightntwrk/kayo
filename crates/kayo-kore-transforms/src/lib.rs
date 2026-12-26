#![forbid(unsafe_code)]
//! Semantics-preserving KORE equivalence transforms for differential and invariance testing.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::ops::ControlFlow;
use std::str::FromStr;

use serde::{Deserialize, Serialize};

use kayo_kore::ast::{
    Attributes, Definition, Identifier, KoreError, Module, Pattern, Sentence, Sort, Variable,
    VariableKind,
};
use kayo_kore::digest::{
    ContentDigest, digest_bytes, digest_definition, digest_pattern_alpha_invariant, digest_sentence,
};
use kayo_kore::parser::{parse_definition, parse_pattern, parse_sort};
use kayo_kore::validate::validate_definition;
use kayo_kore::walk::{visit_pattern, visit_pattern_sorts, visit_sort};

/// Default number of unused sort/symbol declaration pairs inserted by
/// [`KoreTransform::InsertUnusedDeclarations`].
pub const DEFAULT_UNUSED_DECL_COUNT: usize = 64;

/// Configuration parameters for KORE equivalence transforms.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct KoreTransformConfig {
    /// Number of fresh unreferenced sort/symbol declaration pairs inserted by
    /// [`KoreTransform::InsertUnusedDeclarations`] (default: `64`).
    pub unused_decl_count: usize,
    /// Optional target module name into which new declarations/axioms are inserted when present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_module: Option<String>,
}

impl Default for KoreTransformConfig {
    fn default() -> Self {
        Self {
            unused_decl_count: DEFAULT_UNUSED_DECL_COUNT,
            target_module: None,
        }
    }
}

/// Semantics-preserving equivalence transform applicable to a KORE [`Definition`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum KoreTransform {
    /// Canonical print and re-parse testing syntax, whitespace, and formatting invariance.
    Reprint,
    /// Deterministic alpha-renaming of element and set variables within each axiom and claim.
    AlphaRename,
    /// Deterministic permutation of non-import sentences within each module.
    ReorderSentences,
    /// Deterministic commuting and reassociation of `assoc`+`comm` symbols and `\and`/`\or`.
    ReorderAssociativeCommutative,
    /// Insertion of a fresh unused sort, functional constructor symbol, and tautological axiom
    /// (or a tautological axiom alone when the definition contains a sort-variable schema).
    InsertIrrelevantAxiom,
    /// Deterministic operand commutation of symmetric `\equals` and `\in` predicates in axioms and
    /// claims, preserving `t12` equation conclusions whose head function has an ordering sibling.
    CommuteSymmetricPredicates,
    /// Idempotent operand duplication (`φ ∧ φ`, `φ ∨ φ`, or repeated `\and`/`\or` operand) in
    /// axioms and claims, respecting `FORM-BEFORE-IDEM` (`t100 (4)` errata, `t12` equations, `t02`
    /// rewrites).
    DuplicateOperand,
    /// Idempotent conjunction/disjunction with an alpha-renamed copy of a quantified subpattern,
    /// condition, or disjunct (renaming bound variables only), respecting `FORM-BEFORE-IDEM`.
    AlphaEqualCopy,
    /// Order-preserving reassociation of `\and`/`\or` chains of length `>= 3` among flat,
    /// left-nested, and right-nested forms.
    Reassociate,
    /// Twin transform turning one exact semantic attribute (excluding `function` and `priority`)
    /// into a non-exact form and pairing it against the attribute-dropped reference twin (B1M).
    InertAttribute,
    /// Insertion of `N` fresh unreferenced sort and symbol declarations (default `N = 64`),
    /// skipped beside sort-variable schemas.
    InsertUnusedDeclarations,
    /// Injective renaming of user-declared non-hooked, non-library sort names across both the
    /// definition and optional start pattern.
    RenameSorts,
}

impl KoreTransform {
    /// Returns the stable kebab-case identifier of this transform.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Reprint => "reprint",
            Self::AlphaRename => "alpha-rename",
            Self::ReorderSentences => "reorder-sentences",
            Self::ReorderAssociativeCommutative => "reorder-associative-commutative",
            Self::InsertIrrelevantAxiom => "insert-irrelevant-axiom",
            Self::CommuteSymmetricPredicates => "commute-symmetric-predicates",
            Self::DuplicateOperand => "duplicate-operand",
            Self::AlphaEqualCopy => "alpha-equal-copy",
            Self::Reassociate => "reassociate",
            Self::InertAttribute => "inert-attribute",
            Self::InsertUnusedDeclarations => "insert-unused-declarations",
            Self::RenameSorts => "rename-sorts",
        }
    }

    /// Parses a transform identifier, accepting canonical kebab-case names and short aliases
    /// (`"reorder-ac"` and `"commute-predicates"`).
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "reprint" => Some(Self::Reprint),
            "alpha-rename" => Some(Self::AlphaRename),
            "reorder-sentences" => Some(Self::ReorderSentences),
            "reorder-associative-commutative" | "reorder-ac" => {
                Some(Self::ReorderAssociativeCommutative)
            }
            "insert-irrelevant-axiom" => Some(Self::InsertIrrelevantAxiom),
            "commute-symmetric-predicates" | "commute-predicates" => {
                Some(Self::CommuteSymmetricPredicates)
            }
            "duplicate-operand" => Some(Self::DuplicateOperand),
            "alpha-equal-copy" => Some(Self::AlphaEqualCopy),
            "reassociate" => Some(Self::Reassociate),
            "inert-attribute" => Some(Self::InertAttribute),
            "insert-unused-declarations" => Some(Self::InsertUnusedDeclarations),
            "rename-sorts" => Some(Self::RenameSorts),
            _ => None,
        }
    }
}

impl FromStr for KoreTransform {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s).ok_or_else(|| format!("unknown KORE transform `{s}`"))
    }
}

impl fmt::Display for KoreTransform {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Output of applying a [`KoreTransform`] to a KORE definition.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TransformedDefinition {
    /// Transform that produced this definition.
    pub transform: KoreTransform,
    /// Seed controlling deterministic transform choices.
    pub seed: u64,
    /// Canonically printed transformed KORE definition text.
    pub kore_text: String,
    /// Short deterministic summary of the applied transformation.
    pub summary: String,
}

/// Complete twin-pair output produced by applying a [`KoreTransform`] to a KORE definition and
/// optional start pattern.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TransformedPair {
    /// Transform that produced this pair.
    pub transform: KoreTransform,
    /// Seed controlling deterministic transform choices.
    pub seed: u64,
    /// Optional explicit reference definition text (`Some` for twin transforms such as
    /// [`KoreTransform::InertAttribute`], where the reference is the attribute-dropped twin).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reference_kore_text: Option<String>,
    /// Canonically printed transformed (or perturbed) KORE definition text.
    pub transformed_kore_text: String,
    /// Optional consistently transformed start pattern text (for example under
    /// [`KoreTransform::RenameSorts`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub transformed_start_kore: Option<String>,
    /// Injective sort renaming (`original_name -> renamed_name`) for inverting sort names in
    /// downstream answers.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub sort_renaming: BTreeMap<String, String>,
    /// Number of fresh unused sort/symbol declaration pairs added (set for
    /// [`KoreTransform::InsertUnusedDeclarations`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unused_decl_count: Option<usize>,
    /// Short deterministic summary of the applied transformation.
    pub summary: String,
}

const ALL_KORE_TRANSFORMS: &[KoreTransform] = &[
    KoreTransform::Reprint,
    KoreTransform::AlphaRename,
    KoreTransform::ReorderSentences,
    KoreTransform::ReorderAssociativeCommutative,
    KoreTransform::InsertIrrelevantAxiom,
    KoreTransform::CommuteSymmetricPredicates,
    KoreTransform::DuplicateOperand,
    KoreTransform::AlphaEqualCopy,
    KoreTransform::Reassociate,
    KoreTransform::InertAttribute,
    KoreTransform::InsertUnusedDeclarations,
    KoreTransform::RenameSorts,
];

/// Returns all supported [`KoreTransform`] variants in canonical order.
#[must_use]
pub const fn all_kore_transforms() -> &'static [KoreTransform] {
    ALL_KORE_TRANSFORMS
}

/// Applies `transform` deterministically to `def` using `seed` and default [`KoreTransformConfig`].
///
/// Returns `None` when the transform is inapplicable or produces KORE identical to canonical
/// `print_definition(def)` (except for [`KoreTransform::Reprint`], which always returns the
/// canonically printed definition when no original source text is provided).
#[must_use]
pub fn apply_kore_transform(
    def: &Definition,
    transform: KoreTransform,
    seed: u64,
) -> Option<TransformedDefinition> {
    apply_kore_transform_with_config(def, transform, seed, &KoreTransformConfig::default())
}

/// Applies `transform` deterministically to `def` using `seed` and explicit `config`.
#[must_use]
pub fn apply_kore_transform_with_config(
    def: &Definition,
    transform: KoreTransform,
    seed: u64,
    config: &KoreTransformConfig,
) -> Option<TransformedDefinition> {
    let pair = apply_kore_transform_pair_with_config(def, None, transform, seed, config)?;
    Some(TransformedDefinition {
        transform: pair.transform,
        seed: pair.seed,
        kore_text: pair.transformed_kore_text,
        summary: pair.summary,
    })
}

/// Applies `transform` deterministically to `def` and optional `start` pattern using default
/// [`KoreTransformConfig`], returning a [`TransformedPair`] carrying twin reference text and sort
/// renaming maps when applicable.
#[must_use]
pub fn apply_kore_transform_pair(
    def: &Definition,
    start: Option<&Pattern>,
    transform: KoreTransform,
    seed: u64,
) -> Option<TransformedPair> {
    apply_kore_transform_pair_with_config(
        def,
        start,
        transform,
        seed,
        &KoreTransformConfig::default(),
    )
}

/// Applies `transform` deterministically to `def` and optional `start` pattern using `config`.
#[must_use]
pub fn apply_kore_transform_pair_with_config(
    def: &Definition,
    start: Option<&Pattern>,
    transform: KoreTransform,
    seed: u64,
    config: &KoreTransformConfig,
) -> Option<TransformedPair> {
    match transform {
        KoreTransform::Reprint => Some(TransformedPair {
            transform,
            seed,
            reference_kore_text: None,
            transformed_kore_text: def.to_kore_string(),
            transformed_start_kore: None,
            sort_renaming: BTreeMap::new(),
            unused_decl_count: None,
            summary: format!("reprinted {} module(s) canonically", def.modules.len()),
        }),
        KoreTransform::AlphaRename => {
            let (transformed, summary) = apply_alpha_rename(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::ReorderSentences => {
            let (transformed, summary) = apply_reorder_sentences(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::ReorderAssociativeCommutative => {
            let (transformed, summary) = apply_reorder_ac(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::InsertIrrelevantAxiom => {
            let (transformed, summary) = apply_insert_irrelevant_axiom(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::CommuteSymmetricPredicates => {
            let (transformed, summary) = apply_commute_symmetric_predicates(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::DuplicateOperand => {
            let (transformed, summary) = apply_duplicate_operand(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::AlphaEqualCopy => {
            let (transformed, summary) = apply_alpha_equal_copy(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::Reassociate => {
            let (transformed, summary) = apply_reassociate(def, seed)?;
            finish_pair(def, &transformed, transform, seed, summary)
        }
        KoreTransform::InertAttribute => apply_inert_attribute(def, seed),
        KoreTransform::InsertUnusedDeclarations => {
            apply_insert_unused_declarations(def, start, seed, config)
        }
        KoreTransform::RenameSorts => apply_rename_sorts(def, start, seed),
    }
}

/// Parses `source` and applies `transform` deterministically using `seed`.
///
/// For [`KoreTransform::Reprint`], returns `Ok(None)` when the canonically printed KORE is
/// byte-identical to `source`. For all other transforms, returns `Ok(None)` when the transformed
/// printed KORE is identical to canonical `print_definition`.
///
/// # Errors
/// Returns [`KoreError`] if `source` fails to parse as a KORE definition.
pub fn apply_kore_transform_text(
    source: &str,
    transform: KoreTransform,
    seed: u64,
) -> Result<Option<TransformedDefinition>, KoreError> {
    let pair = apply_kore_transform_pair_text_with_config(
        source,
        None,
        transform,
        seed,
        &KoreTransformConfig::default(),
    )?;
    Ok(pair.map(|p| TransformedDefinition {
        transform: p.transform,
        seed: p.seed,
        kore_text: p.transformed_kore_text,
        summary: p.summary,
    }))
}

/// Parses `source` (and optional `start_source`) and applies `transform` deterministically using
/// `seed` and default [`KoreTransformConfig`].
///
/// # Errors
/// Returns [`KoreError`] if `source` fails to parse as a KORE definition (or if `start_source`
/// fails to parse when required by `transform`).
pub fn apply_kore_transform_pair_text(
    source: &str,
    start_source: Option<&str>,
    transform: KoreTransform,
    seed: u64,
) -> Result<Option<TransformedPair>, KoreError> {
    apply_kore_transform_pair_text_with_config(
        source,
        start_source,
        transform,
        seed,
        &KoreTransformConfig::default(),
    )
}

/// Parses `source` (and optional `start_source`) and applies `transform` deterministically using
/// `seed` and `config`.
///
/// # Errors
/// Returns [`KoreError`] if `source` fails to parse as a KORE definition, or if `start_source`
/// is given and fails to parse as a KORE pattern (for every transform, so a malformed
/// `start.kore` is never silently dropped).
pub fn apply_kore_transform_pair_text_with_config(
    source: &str,
    start_source: Option<&str>,
    transform: KoreTransform,
    seed: u64,
    config: &KoreTransformConfig,
) -> Result<Option<TransformedPair>, KoreError> {
    let def = parse_definition(source)?;
    let parsed_start = start_source.map(parse_pattern).transpose()?;
    if transform == KoreTransform::Reprint {
        let kore_text = def.to_kore_string();
        if kore_text == source {
            return Ok(None);
        }
        return Ok(Some(TransformedPair {
            transform,
            seed,
            reference_kore_text: None,
            transformed_kore_text: kore_text,
            transformed_start_kore: None,
            sort_renaming: BTreeMap::new(),
            unused_decl_count: None,
            summary: format!("reprinted {} module(s) canonically", def.modules.len()),
        }));
    }
    Ok(apply_kore_transform_pair_with_config(
        &def,
        parsed_start.as_ref(),
        transform,
        seed,
        config,
    ))
}

/// Composes two injective sort renamings `first` (`orig -> mid`) then `second` (`mid -> final`).
#[must_use]
pub fn compose_sort_renamings(
    first: &BTreeMap<String, String>,
    second: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    if first.is_empty() {
        return second.clone();
    }
    if second.is_empty() {
        return first.clone();
    }
    let mut out = BTreeMap::new();
    let mut first_image = HashSet::new();
    for (orig, mid) in first {
        first_image.insert(mid.as_str());
        let final_name = second.get(mid).cloned().unwrap_or_else(|| mid.clone());
        if final_name != *orig {
            out.insert(orig.clone(), final_name);
        }
    }
    for (src, dst) in second {
        if !first_image.contains(src.as_str()) && dst != src {
            out.insert(src.clone(), dst.clone());
        }
    }
    out
}

/// Rewrites every concrete sort name occurring inside `pattern` according to `renaming`.
pub fn rename_sorts_in_pattern(pattern: &mut Pattern, renaming: &BTreeMap<String, String>) {
    if renaming.is_empty() {
        return;
    }
    rewrite_pattern_sorts(pattern, renaming);
}

fn finish_pair(
    original: &Definition,
    transformed: &Definition,
    transform: KoreTransform,
    seed: u64,
    summary: String,
) -> Option<TransformedPair> {
    let original_text = original.to_kore_string();
    let kore_text = transformed.to_kore_string();
    if kore_text == original_text {
        return None;
    }
    Some(TransformedPair {
        transform,
        seed,
        reference_kore_text: None,
        transformed_kore_text: kore_text,
        transformed_start_kore: None,
        sort_renaming: BTreeMap::new(),
        unused_decl_count: None,
        summary,
    })
}

#[derive(Clone, Copy, Debug)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    const fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_u32(&mut self) -> u32 {
        u32::try_from(self.next_u64() >> 32).unwrap_or(0)
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) != 0
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        let bound_u64 = u64::try_from(bound).unwrap_or(u64::MAX);
        let threshold = bound_u64.wrapping_neg() % bound_u64;
        loop {
            let value = self.next_u64();
            if value >= threshold {
                return usize::try_from(value % bound_u64).unwrap_or(0);
            }
        }
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

fn apply_alpha_rename(def: &Definition, seed: u64) -> Option<(Definition, String)> {
    let mut transformed = def.clone();
    let mut rng = SplitMix64::new(seed ^ 0xA1FA_5EED_0000_0001);
    let mut renamed_vars = 0_usize;
    let mut renamed_sentences = 0_usize;

    for module in &mut transformed.modules {
        for sentence in &mut module.sentences {
            let pattern = match sentence {
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    pattern.as_mut()
                }
                _ => continue,
            };
            let count = alpha_rename_pattern(pattern, &mut rng);
            if count > 0 {
                renamed_vars += count;
                renamed_sentences += 1;
            }
        }
    }

    if renamed_vars == 0 {
        return None;
    }

    let summary = format!(
        "alpha-renamed {renamed_vars} variable(s) across {renamed_sentences} sentence(s)"
    );
    Some((transformed, summary))
}

fn alpha_rename_pattern(pattern: &mut Pattern, rng: &mut SplitMix64) -> usize {
    enum Action<'a> {
        Visit(&'a mut Pattern),
        PopBinder,
    }

    let mut used = collect_pattern_var_names(pattern);
    if used.is_empty() {
        return 0;
    }

    let tag = rng.next_u32();
    let mut next_index = 0_usize;
    let mut binders: Vec<(VariableKind, String, Identifier)> = Vec::new();
    let mut free_map: HashMap<(VariableKind, String), Identifier> = HashMap::new();
    let mut stack = vec![Action::Visit(pattern)];
    let mut children = Vec::new();
    let mut renamed_distinct = 0_usize;

    while let Some(action) = stack.pop() {
        match action {
            Action::PopBinder => {
                let _ = binders.pop();
            }
            Action::Visit(node) => match node {
                Pattern::ElementVariable { name, .. } => {
                    *name = resolve_or_allocate_var(
                        VariableKind::Element,
                        name.as_str(),
                        &binders,
                        &mut free_map,
                        &mut used,
                        tag,
                        &mut next_index,
                        &mut renamed_distinct,
                    );
                }
                Pattern::SetVariable { name, .. } => {
                    *name = resolve_or_allocate_var(
                        VariableKind::Set,
                        name.as_str(),
                        &binders,
                        &mut free_map,
                        &mut used,
                        tag,
                        &mut next_index,
                        &mut renamed_distinct,
                    );
                }
                Pattern::Exists { variable, body, .. }
                | Pattern::Forall { variable, body, .. }
                | Pattern::Mu { variable, body }
                | Pattern::Nu { variable, body } => {
                    let orig = variable.name.as_str().to_owned();
                    let fresh = allocate_fresh_var(variable.kind, tag, &mut next_index, &mut used);
                    variable.name = fresh.clone();
                    renamed_distinct += 1;
                    binders.push((variable.kind, orig, fresh));
                    stack.push(Action::PopBinder);
                    stack.push(Action::Visit(body.as_mut()));
                }
                other => {
                    children.clear();
                    other.direct_children_mut(&mut children);
                    for child in children.drain(..).rev() {
                        stack.push(Action::Visit(child));
                    }
                }
            },
        }
    }

    renamed_distinct
}

#[expect(clippy::too_many_arguments, reason = "internal variable scope helper")]
fn resolve_or_allocate_var(
    kind: VariableKind,
    name: &str,
    binders: &[(VariableKind, String, Identifier)],
    free_map: &mut HashMap<(VariableKind, String), Identifier>,
    used: &mut HashSet<String>,
    tag: u32,
    next_index: &mut usize,
    renamed_distinct: &mut usize,
) -> Identifier {
    if let Some((_, _, fresh)) = binders
        .iter()
        .rev()
        .find(|(b_kind, b_orig, _)| *b_kind == kind && b_orig == name)
    {
        return fresh.clone();
    }
    let key = (kind, name.to_owned());
    if let Some(existing) = free_map.get(&key) {
        return existing.clone();
    }
    let fresh = allocate_fresh_var(kind, tag, next_index, used);
    *renamed_distinct += 1;
    free_map.insert(key, fresh.clone());
    fresh
}

fn allocate_fresh_var(
    kind: VariableKind,
    tag: u32,
    next_index: &mut usize,
    used: &mut HashSet<String>,
) -> Identifier {
    loop {
        let idx = *next_index;
        *next_index += 1;
        let candidate = match kind {
            VariableKind::Element => format!("VarKayo{tag:08x}E{idx}"),
            VariableKind::Set => format!("@SetKayo{tag:08x}S{idx}"),
        };
        if used.insert(candidate.clone()) {
            return Identifier::new(candidate);
        }
    }
}

fn collect_pattern_var_names(pattern: &Pattern) -> HashSet<String> {
    let mut names = HashSet::new();
    let _ = visit_pattern(pattern, &mut |node| {
        match node {
            Pattern::ElementVariable { name, .. } | Pattern::SetVariable { name, .. } => {
                names.insert(name.as_str().to_owned());
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => {
                names.insert(variable.name.as_str().to_owned());
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
    names
}

fn apply_reorder_sentences(def: &Definition, seed: u64) -> Option<(Definition, String)> {
    let reorderable_per_module: Vec<Vec<usize>> = def
        .modules
        .iter()
        .map(|module| {
            module
                .sentences
                .iter()
                .enumerate()
                .filter_map(|(idx, s)| (!matches!(s, Sentence::Import { .. })).then_some(idx))
                .collect()
        })
        .collect();

    if !reorderable_per_module.iter().any(|indices| indices.len() >= 2) {
        return None;
    }

    let mut rng = SplitMix64::new(seed ^ 0x5E47_E4CE_0000_0002);
    let mut transformed = def.clone();

    for _attempt in 0..8 {
        transformed = def.clone();
        for (module, slots) in transformed.modules.iter_mut().zip(&reorderable_per_module) {
            if slots.len() < 2 {
                continue;
            }
            shuffle_indexed_slots(&mut module.sentences, slots, &mut rng);
        }
        if transformed != *def {
            break;
        }
    }

    if transformed == *def {
        let mut swapped = false;
        for (module, slots) in transformed.modules.iter_mut().zip(&reorderable_per_module) {
            if swap_first_distinct_pair(&mut module.sentences, slots) {
                swapped = true;
                break;
            }
        }
        if !swapped {
            return None;
        }
    }

    let mut reordered_modules = 0_usize;
    let mut reordered_sentences = 0_usize;
    for (orig, next) in def.modules.iter().zip(&transformed.modules) {
        if orig.sentences != next.sentences {
            reordered_modules += 1;
            reordered_sentences += orig
                .sentences
                .iter()
                .zip(&next.sentences)
                .filter(|(a, b)| a != b)
                .count();
        }
    }

    let summary = format!(
        "reordered {reordered_sentences} sentence(s) across {reordered_modules} module(s)"
    );
    Some((transformed, summary))
}

fn shuffle_indexed_slots<T>(items: &mut [T], slots: &[usize], rng: &mut SplitMix64) {
    for i in (1..slots.len()).rev() {
        let j = rng.next_usize(i + 1);
        items.swap(slots[i], slots[j]);
    }
}

fn swap_first_distinct_pair<T: PartialEq>(items: &mut [T], slots: &[usize]) -> bool {
    for (pos_a, &idx_a) in slots.iter().enumerate() {
        for &idx_b in &slots[pos_a + 1..] {
            if items[idx_a] != items[idx_b] {
                items.swap(idx_a, idx_b);
                return true;
            }
        }
    }
    false
}

fn apply_reorder_ac(def: &Definition, seed: u64) -> Option<(Definition, String)> {
    let ac_symbols = collect_ac_symbols(def);
    let mut rng = SplitMix64::new(seed ^ 0xAC00_AC00_0000_0003);
    let mut transformed = def.clone();
    let mut rewritten = rewrite_ac_in_definition(&mut transformed, &ac_symbols, &mut rng, false);

    if rewritten == 0 {
        transformed = def.clone();
        let mut fallback_rng = SplitMix64::new(seed ^ 0xAC00_AC00_FFFF_0003);
        rewritten = rewrite_ac_in_definition(&mut transformed, &ac_symbols, &mut fallback_rng, true);
    }

    if rewritten == 0 {
        return None;
    }

    let summary = format!("reordered {rewritten} associative-commutative application(s)");
    Some((transformed, summary))
}

fn collect_ac_symbols(def: &Definition) -> HashSet<String> {
    let mut symbols = HashSet::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl {
                    symbol,
                    arg_sorts,
                    attributes,
                    ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol,
                    arg_sorts,
                    attributes,
                    ..
                } if arg_sorts.len() == 2
                    && has_unit_attr(attributes, "assoc")
                    && has_unit_attr(attributes, "comm") =>
                {
                    symbols.insert(symbol.as_str().to_owned());
                }
                _ => {}
            }
        }
    }
    symbols
}

fn has_unit_attr(attributes: &Attributes, name: &str) -> bool {
    attributes.iter().any(|attr| {
        matches!(
            attr,
            Pattern::Application {
                symbol,
                sort_args,
                args,
            } if symbol.as_str() == name && sort_args.is_empty() && args.is_empty()
        )
    })
}

fn rewrite_ac_in_definition(
    def: &mut Definition,
    ac_symbols: &HashSet<String>,
    rng: &mut SplitMix64,
    force_first: bool,
) -> usize {
    let mut total = 0_usize;
    for module in &mut def.modules {
        for sentence in &mut module.sentences {
            let pattern = match sentence {
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    pattern.as_mut()
                }
                Sentence::AliasDecl { right, .. } => right.as_mut(),
                _ => continue,
            };
            total += rewrite_ac_pattern(pattern, ac_symbols, rng, force_first && total == 0);
        }
    }
    total
}

#[derive(Clone)]
enum BinaryChainKind {
    App {
        symbol: Identifier,
        sort_args: Box<[Sort]>,
    },
    And {
        sort: Sort,
    },
    Or {
        sort: Sort,
    },
}

impl BinaryChainKind {
    fn matches(&self, pattern: &Pattern) -> bool {
        match (self, pattern) {
            (
                Self::App { symbol, sort_args },
                Pattern::Application {
                    symbol: s,
                    sort_args: sa,
                    args,
                },
            ) => s == symbol && sa == sort_args && args.len() == 2,
            (Self::And { sort }, Pattern::And { sort: s, args })
            | (Self::Or { sort }, Pattern::Or { sort: s, args }) => s == sort && args.len() == 2,
            _ => false,
        }
    }

    fn build_pair(&self, left: Pattern, right: Pattern) -> Pattern {
        let args = Box::new([left, right]);
        match self {
            Self::App { symbol, sort_args } => Pattern::Application {
                symbol: symbol.clone(),
                sort_args: sort_args.clone(),
                args,
            },
            Self::And { sort } => Pattern::And {
                sort: sort.clone(),
                args,
            },
            Self::Or { sort } => Pattern::Or {
                sort: sort.clone(),
                args,
            },
        }
    }
}

fn classify_binary_chain(pattern: &Pattern, ac_symbols: &HashSet<String>) -> Option<BinaryChainKind> {
    match pattern {
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } if args.len() == 2 && ac_symbols.contains(symbol.as_str()) => {
            Some(BinaryChainKind::App {
                symbol: symbol.clone(),
                sort_args: sort_args.clone(),
            })
        }
        Pattern::And { sort, args } if args.len() == 2 => {
            Some(BinaryChainKind::And { sort: sort.clone() })
        }
        Pattern::Or { sort, args } if args.len() == 2 => {
            Some(BinaryChainKind::Or { sort: sort.clone() })
        }
        _ => None,
    }
}

fn rewrite_ac_pattern(
    root: &mut Pattern,
    ac_symbols: &HashSet<String>,
    rng: &mut SplitMix64,
    mut force_first: bool,
) -> usize {
    let mut stack: Vec<&mut Pattern> = vec![root];
    let mut children = Vec::new();
    let mut rewritten = 0_usize;

    while let Some(node) = stack.pop() {
        if let Some(kind) = classify_binary_chain(node, ac_symbols) {
            let (changed, build_left, leaf_count) =
                rewrite_binary_chain(node, &kind, rng, force_first);
            if changed {
                rewritten += 1;
                force_first = false;
            }
            push_binary_chain_leaves(node, build_left, leaf_count, &mut stack);
            continue;
        }

        let is_ac_assoc = matches!(
            &*node,
            Pattern::LeftAssoc { symbol, args, .. } | Pattern::RightAssoc { symbol, args, .. }
                if args.len() >= 2 && ac_symbols.contains(symbol.as_str())
        );
        if is_ac_assoc {
            let mut changed = match node {
                Pattern::LeftAssoc { args, .. } | Pattern::RightAssoc { args, .. } => {
                    shuffle_variadic_args(args, rng, force_first)
                }
                _ => false,
            };
            let should_flip = if force_first && !changed {
                true
            } else {
                rng.next_bool()
            };
            if should_flip {
                flip_assoc_direction(node);
                changed = true;
            }
            if changed {
                rewritten += 1;
                force_first = false;
            }
            children.clear();
            node.direct_children_mut(&mut children);
            for child in children.drain(..).rev() {
                stack.push(child);
            }
            continue;
        }

        match node {
            Pattern::And { args, .. } | Pattern::Or { args, .. } => {
                if args.len() >= 3 && shuffle_variadic_args(args, rng, force_first) {
                    rewritten += 1;
                    force_first = false;
                }
                for arg in args.iter_mut().rev() {
                    stack.push(arg);
                }
            }
            other => {
                children.clear();
                other.direct_children_mut(&mut children);
                for child in children.drain(..).rev() {
                    stack.push(child);
                }
            }
        }
    }

    rewritten
}

fn rewrite_binary_chain(
    node: &mut Pattern,
    kind: &BinaryChainKind,
    rng: &mut SplitMix64,
    force_change: bool,
) -> (bool, bool, usize) {
    let was_left_nested = is_strictly_left_nested(node, kind);
    let was_right_nested = is_strictly_right_nested(node, kind);

    let taken = std::mem::replace(node, Pattern::StringLiteral(String::new()));
    let mut operands = flatten_binary_chain(taken, kind);
    let leaf_count = operands.len();

    let (changed, build_left) = if leaf_count == 2 {
        let can_swap = operands[0] != operands[1];
        let should_swap = can_swap && (force_change || rng.next_bool());
        if should_swap {
            operands.swap(0, 1);
        }
        (should_swap, true)
    } else {
        let mut perm: Vec<usize> = (0..leaf_count).collect();
        rng.shuffle(&mut perm);
        let mut perm_changed = perm
            .iter()
            .enumerate()
            .any(|(idx, &orig_idx)| operands[idx] != operands[orig_idx]);
        let mut build_left = rng.next_bool();
        let shape_changed = if build_left {
            !was_left_nested
        } else {
            !was_right_nested
        };

        if force_change && !perm_changed && !shape_changed {
            if let Some((a, b)) = find_distinct_pair(&operands) {
                perm.swap(a, b);
                perm_changed = true;
            } else {
                build_left = !was_left_nested;
            }
        }

        let final_shape_changed = if build_left {
            !was_left_nested
        } else {
            !was_right_nested
        };
        let mut ordered = Vec::with_capacity(leaf_count);
        let mut slots: Vec<Option<Pattern>> = operands.into_iter().map(Some).collect();
        for idx in perm {
            if let Some(pat) = slots[idx].take() {
                ordered.push(pat);
            }
        }
        operands = ordered;
        (perm_changed || final_shape_changed, build_left)
    };

    *node = rebuild_binary_chain(operands, kind, build_left);
    (changed, build_left, leaf_count)
}

fn is_strictly_left_nested(pattern: &Pattern, kind: &BinaryChainKind) -> bool {
    let mut cur = pattern;
    loop {
        if !kind.matches(cur) {
            return true;
        }
        let Some((left, right)) = binary_children(cur) else {
            return true;
        };
        if kind.matches(right) {
            return false;
        }
        cur = left;
    }
}

fn is_strictly_right_nested(pattern: &Pattern, kind: &BinaryChainKind) -> bool {
    let mut cur = pattern;
    loop {
        if !kind.matches(cur) {
            return true;
        }
        let Some((left, right)) = binary_children(cur) else {
            return true;
        };
        if kind.matches(left) {
            return false;
        }
        cur = right;
    }
}

fn binary_children(pattern: &Pattern) -> Option<(&Pattern, &Pattern)> {
    match pattern {
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. } => {
            if let [left, right] = args.as_ref() {
                Some((left, right))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn flatten_binary_chain(root: Pattern, kind: &BinaryChainKind) -> Vec<Pattern> {
    let mut work = vec![root];
    let mut operands = Vec::new();
    while let Some(mut cur) = work.pop() {
        if kind.matches(&cur) {
            let args = match &mut cur {
                Pattern::Application { args, .. }
                | Pattern::And { args, .. }
                | Pattern::Or { args, .. } => std::mem::replace(args, Box::new([])),
                _ => {
                    operands.push(cur);
                    continue;
                }
            };
            let mut iter = Vec::from(args).into_iter();
            if let (Some(left), Some(right)) = (iter.next(), iter.next()) {
                work.push(right);
                work.push(left);
            }
        } else {
            operands.push(cur);
        }
    }
    operands
}

fn rebuild_binary_chain(
    operands: Vec<Pattern>,
    kind: &BinaryChainKind,
    build_left: bool,
) -> Pattern {
    if build_left {
        let mut iter = operands.into_iter();
        let Some(mut acc) = iter.next() else {
            return Pattern::StringLiteral(String::new());
        };
        for item in iter {
            acc = kind.build_pair(acc, item);
        }
        acc
    } else {
        let mut iter = operands.into_iter().rev();
        let Some(mut acc) = iter.next() else {
            return Pattern::StringLiteral(String::new());
        };
        for item in iter {
            acc = kind.build_pair(item, acc);
        }
        acc
    }
}

fn push_binary_chain_leaves<'a>(
    mut cur: &'a mut Pattern,
    build_left: bool,
    leaf_count: usize,
    stack: &mut Vec<&'a mut Pattern>,
) {
    let steps = leaf_count.saturating_sub(1);
    if build_left {
        for _ in 0..steps {
            let Some((left, right)) = binary_children_mut(cur) else {
                return;
            };
            stack.push(right);
            cur = left;
        }
        stack.push(cur);
    } else {
        let mut lefts = Vec::with_capacity(steps);
        for _ in 0..steps {
            let Some((left, right)) = binary_children_mut(cur) else {
                return;
            };
            lefts.push(left);
            cur = right;
        }
        stack.push(cur);
        for left in lefts.into_iter().rev() {
            stack.push(left);
        }
    }
}

fn binary_children_mut(pattern: &mut Pattern) -> Option<(&mut Pattern, &mut Pattern)> {
    match pattern {
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. } => {
            if let [left, right] = args.as_mut() {
                Some((left, right))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn shuffle_variadic_args(args: &mut [Pattern], rng: &mut SplitMix64, force_change: bool) -> bool {
    let mut perm: Vec<usize> = (0..args.len()).collect();
    rng.shuffle(&mut perm);
    let mut changed = perm
        .iter()
        .enumerate()
        .any(|(idx, &orig_idx)| args[idx] != args[orig_idx]);
    if force_change && !changed && let Some((a, b)) = find_distinct_pair(args) {
        perm.swap(a, b);
        changed = true;
    }
    if !changed {
        return false;
    }
    let mut slots: Vec<Option<Pattern>> = args
        .iter_mut()
        .map(|slot| Some(std::mem::replace(slot, Pattern::StringLiteral(String::new()))))
        .collect();
    for (dest, src_idx) in args.iter_mut().zip(perm) {
        if let Some(pat) = slots[src_idx].take() {
            *dest = pat;
        }
    }
    true
}

fn find_distinct_pair<T: PartialEq>(items: &[T]) -> Option<(usize, usize)> {
    for (i, a) in items.iter().enumerate() {
        for (j, b) in items.iter().enumerate().skip(i + 1) {
            if a != b {
                return Some((i, j));
            }
        }
    }
    None
}

fn flip_assoc_direction(node: &mut Pattern) {
    let mut taken = std::mem::replace(node, Pattern::StringLiteral(String::new()));
    let replacement = match &mut taken {
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        } => Some(Pattern::RightAssoc {
            symbol: std::mem::replace(symbol, Identifier::new(String::new())),
            sort_args: std::mem::replace(sort_args, Box::new([])),
            args: std::mem::replace(args, Box::new([])),
        }),
        Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => Some(Pattern::LeftAssoc {
            symbol: std::mem::replace(symbol, Identifier::new(String::new())),
            sort_args: std::mem::replace(sort_args, Box::new([])),
            args: std::mem::replace(args, Box::new([])),
        }),
        _ => None,
    };
    *node = replacement.unwrap_or(taken);
}

fn apply_insert_irrelevant_axiom(def: &Definition, seed: u64) -> Option<(Definition, String)> {
    let target_idx = find_target_module_index(&def.modules)?;
    let (existing_sorts, existing_symbols) = collect_existing_sorts_and_symbols(def);

    let mut transformed = def.clone();
    let target = &mut transformed.modules[target_idx];
    let module_name = target.name.as_str().to_owned();

    if definition_has_sort_variable_schema(def) {
        let mut existing_sort_vars = existing_sorts;
        collect_existing_sort_var_names(def, &mut existing_sort_vars);
        let sort_var_name = fresh_name(&format!("KayoUnusedR{seed}"), &existing_sort_vars);
        let sort_var_id = Identifier::new(sort_var_name.clone());

        target.sentences.push(Sentence::Axiom {
            sort_vars: Box::new([sort_var_id.clone()]),
            pattern: Box::new(Pattern::Top {
                sort: Sort::Variable(sort_var_id),
            }),
            attributes: Attributes::new(),
        });

        let summary = format!(
            "inserted tautological axiom over sort variable `{sort_var_name}` into module `{module_name}` (skipped sort declaration beside sort-variable schema)"
        );
        return Some((transformed, summary));
    }

    let sort_name = fresh_name(&format!("SortKayoUnused{seed}"), &existing_sorts);
    let symbol_name = fresh_name(&format!("LblKayoUnused{seed}"), &existing_symbols);

    let sort_id = Identifier::new(sort_name.clone());
    let symbol_id = Identifier::new(symbol_name.clone());
    let unused_sort = Sort::concrete(sort_id.clone());
    let unused_app = Pattern::Application {
        symbol: symbol_id.clone(),
        sort_args: Box::new([]),
        args: Box::new([]),
    };

    target.sentences.push(Sentence::SortDecl {
        name: sort_id,
        sort_vars: Box::new([]),
        attributes: Attributes::new(),
    });
    target.sentences.push(Sentence::SymbolDecl {
        symbol: symbol_id,
        sort_vars: Box::new([]),
        arg_sorts: Box::new([]),
        result_sort: unused_sort.clone(),
        attributes: Attributes(vec![unit_attr("functional"), unit_attr("constructor")]),
    });
    target.sentences.push(Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Equals {
            operand_sort: Box::new(unused_sort),
            result_sort: Sort::variable("R"),
            left: Box::new(unused_app.clone()),
            right: Box::new(unused_app),
        }),
        attributes: Attributes::new(),
    });

    let summary = format!(
        "inserted unused sort `{sort_name}`, symbol `{symbol_name}`, and tautological axiom into module `{module_name}`"
    );
    Some((transformed, summary))
}

fn definition_has_sort_variable_schema(def: &Definition) -> bool {
    def.modules.iter().any(|module| {
        module.sentences.iter().any(|sentence| match sentence {
            Sentence::Axiom {
                sort_vars,
                pattern,
                attributes,
            } if !sort_vars.is_empty()
                && attributes.find_by_symbol("simplification").is_none() =>
            {
                axiom_has_domain_sort_var(sort_vars, pattern, attributes)
            }
            _ => false,
        })
    })
}

fn axiom_has_domain_sort_var(
    sort_vars: &[Identifier],
    pattern: &Pattern,
    attributes: &Attributes,
) -> bool {
    let bound: HashSet<&str> = sort_vars.iter().map(Identifier::as_str).collect();
    if bound.is_empty() {
        return false;
    }

    for attr in attributes {
        let attr_mentions_bound = visit_pattern_sorts(attr, &mut |sort| {
            if matches!(sort, Sort::Variable(id) if bound.contains(id.as_str())) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        })
        .is_break();
        if attr_mentions_bound {
            return true;
        }
    }

    visit_pattern(pattern, &mut |node| {
        let hits = match node {
            Pattern::ElementVariable { sort, .. }
            | Pattern::SetVariable { sort, .. }
            | Pattern::DomainValue { sort, .. }
            | Pattern::Next { sort, .. }
            | Pattern::Rewrites { sort, .. } => sort_mentions_bound(sort, &bound),
            Pattern::Application { sort_args, .. }
            | Pattern::LeftAssoc { sort_args, .. }
            | Pattern::RightAssoc { sort_args, .. } => {
                sort_args.iter().any(|s| sort_mentions_bound(s, &bound))
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => sort_mentions_bound(&variable.sort, &bound),
            Pattern::Ceil { operand_sort, .. }
            | Pattern::Floor { operand_sort, .. }
            | Pattern::Equals { operand_sort, .. }
            | Pattern::In { operand_sort, .. } => sort_mentions_bound(operand_sort, &bound),
            Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::Not { .. }
            | Pattern::And { .. }
            | Pattern::Or { .. }
            | Pattern::Implies { .. }
            | Pattern::Iff { .. }
            | Pattern::StringLiteral(_) => false,
        };
        if hits {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn sort_mentions_bound(sort: &Sort, bound: &HashSet<&str>) -> bool {
    visit_sort(sort, &mut |node| {
        if matches!(node, Sort::Variable(id) if bound.contains(id.as_str())) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn collect_existing_sort_var_names(def: &Definition, names: &mut HashSet<String>) {
    for module in &def.modules {
        for sentence in &module.sentences {
            let sort_vars: &[Identifier] = match sentence {
                Sentence::Import { .. } => &[],
                Sentence::SortDecl { sort_vars, .. }
                | Sentence::HookedSortDecl { sort_vars, .. }
                | Sentence::SymbolDecl { sort_vars, .. }
                | Sentence::HookedSymbolDecl { sort_vars, .. }
                | Sentence::AliasDecl { sort_vars, .. }
                | Sentence::Axiom { sort_vars, .. }
                | Sentence::Claim { sort_vars, .. } => sort_vars,
            };
            for var in sort_vars {
                names.insert(var.as_str().to_owned());
            }
        }
    }
}

fn find_target_module_index(modules: &[Module]) -> Option<usize> {
    if modules.is_empty() {
        return None;
    }
    if let Some(idx) = modules
        .iter()
        .rposition(|module| module.attributes.find_by_symbol("main").is_some())
    {
        return Some(idx);
    }
    Some(modules.len() - 1)
}

fn collect_existing_sorts_and_symbols(def: &Definition) -> (HashSet<String>, HashSet<String>) {
    let mut sorts = HashSet::new();
    let mut symbols = HashSet::new();

    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::Import { .. } => {}
                Sentence::SortDecl { name, .. } | Sentence::HookedSortDecl { name, .. } => {
                    sorts.insert(name.as_str().to_owned());
                }
                Sentence::SymbolDecl {
                    symbol,
                    arg_sorts,
                    result_sort,
                    ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol,
                    arg_sorts,
                    result_sort,
                    ..
                } => {
                    symbols.insert(symbol.as_str().to_owned());
                    for sort in arg_sorts {
                        collect_sort_names(sort, &mut sorts);
                    }
                    collect_sort_names(result_sort, &mut sorts);
                }
                Sentence::AliasDecl {
                    alias,
                    arg_sorts,
                    result_sort,
                    left,
                    right,
                    ..
                } => {
                    symbols.insert(alias.as_str().to_owned());
                    for sort in arg_sorts {
                        collect_sort_names(sort, &mut sorts);
                    }
                    collect_sort_names(result_sort, &mut sorts);
                    collect_pattern_sorts_and_symbols(left, &mut sorts, &mut symbols);
                    collect_pattern_sorts_and_symbols(right, &mut sorts, &mut symbols);
                }
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    collect_pattern_sorts_and_symbols(pattern, &mut sorts, &mut symbols);
                }
            }
        }
    }

    (sorts, symbols)
}

fn collect_sort_names(sort: &Sort, sorts: &mut HashSet<String>) {
    let _ = visit_sort(sort, &mut |node| {
        if let Sort::Actual { name, .. } = node {
            sorts.insert(name.as_str().to_owned());
        }
        ControlFlow::Continue(())
    });
}

fn collect_pattern_sorts_and_symbols(
    pattern: &Pattern,
    sorts: &mut HashSet<String>,
    symbols: &mut HashSet<String>,
) {
    let _ = visit_pattern_sorts(pattern, &mut |sort| {
        if let Sort::Actual { name, .. } = sort {
            sorts.insert(name.as_str().to_owned());
        }
        ControlFlow::Continue(())
    });
    let _ = visit_pattern(pattern, &mut |node| {
        if let Pattern::Application { symbol, .. }
        | Pattern::LeftAssoc { symbol, .. }
        | Pattern::RightAssoc { symbol, .. } = node
        {
            symbols.insert(symbol.as_str().to_owned());
        }
        ControlFlow::Continue(())
    });
}

fn fresh_name(base: &str, existing: &HashSet<String>) -> String {
    if !existing.contains(base) {
        return base.to_owned();
    }
    let mut suffix = 1_usize;
    loop {
        let candidate = format!("{base}N{suffix}");
        if !existing.contains(&candidate) {
            return candidate;
        }
        suffix += 1;
    }
}

fn unit_attr(name: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(name),
        sort_args: Box::new([]),
        args: Box::new([]),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum EquationPriority {
    /// A single canonical non-negative decimal priority number (no leading zeros; `"0"` for zero).
    Exact(String),
    /// Multiple distinct candidate numbers (`t410` / `t424` / `t425`) or a malformed/unread mark.
    OpenOrUnread,
}

fn apply_commute_symmetric_predicates(
    def: &Definition,
    seed: u64,
) -> Option<(Definition, String)> {
    let protected = collect_protected_equation_conclusions(def);
    let mut rng = SplitMix64::new(seed ^ 0xE01A_C0DE_0000_0004);
    let mut transformed = def.clone();
    let mut commuted =
        commute_predicates_in_definition(&mut transformed, &protected, &mut rng, false);

    if commuted == 0 {
        transformed = def.clone();
        let mut fallback_rng = SplitMix64::new(seed ^ 0xE01A_C0DE_FFFF_0004);
        commuted =
            commute_predicates_in_definition(&mut transformed, &protected, &mut fallback_rng, true);
    }

    if commuted == 0 {
        return None;
    }

    let summary = format!("commuted {commuted} symmetric predicate(s)");
    Some((transformed, summary))
}

fn collect_function_symbols(def: &Definition) -> HashSet<String> {
    let mut symbols = HashSet::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, attributes, ..
                } if attributes.find_by_symbol("function").is_some() => {
                    symbols.insert(symbol.as_str().to_owned());
                }
                _ => {}
            }
        }
    }
    symbols
}

fn function_app_head<'a>(pattern: &'a Pattern, function_symbols: &HashSet<String>) -> Option<&'a str> {
    match pattern {
        Pattern::Application {
            symbol, sort_args, ..
        } if sort_args.is_empty() && function_symbols.contains(symbol.as_str()) => {
            Some(symbol.as_str())
        }
        _ => None,
    }
}

fn parse_priority_numeral(raw: &str) -> Option<String> {
    if raw.is_empty() {
        return None;
    }
    let digits = if let Some(rest) = raw.strip_prefix('+') {
        if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        rest
    } else if let Some(rest) = raw.strip_prefix('-') {
        if rest.is_empty() || !rest.bytes().all(|b| b == b'0') {
            return None;
        }
        "0"
    } else {
        if !raw.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        raw
    };
    let trimmed = digits.trim_start_matches('0');
    Some(if trimmed.is_empty() {
        "0".to_owned()
    } else {
        trimmed.to_owned()
    })
}

fn equation_priority(attributes: &Attributes) -> EquationPriority {
    let mut numbers: HashSet<String> = HashSet::new();
    let mut has_owise = false;

    for attr in attributes {
        let Pattern::Application {
            symbol,
            sort_args,
            args,
        } = attr
        else {
            continue;
        };
        match symbol.as_str() {
            "priority" => {
                if !sort_args.is_empty() {
                    return EquationPriority::OpenOrUnread;
                }
                let [Pattern::StringLiteral(raw)] = args.as_ref() else {
                    return EquationPriority::OpenOrUnread;
                };
                let Some(num) = parse_priority_numeral(raw) else {
                    return EquationPriority::OpenOrUnread;
                };
                numbers.insert(num);
            }
            "owise" => {
                if sort_args.is_empty() && args.is_empty() {
                    has_owise = true;
                } else {
                    return EquationPriority::OpenOrUnread;
                }
            }
            "anywhere" => {
                return EquationPriority::OpenOrUnread;
            }
            _ => {}
        }
    }

    if numbers.is_empty() {
        return EquationPriority::Exact(if has_owise { "200" } else { "50" }.to_owned());
    }
    if numbers.len() > 1 {
        return EquationPriority::OpenOrUnread;
    }
    let Some(only) = numbers.into_iter().next() else {
        return EquationPriority::OpenOrUnread;
    };
    if has_owise && only != "200" {
        return EquationPriority::OpenOrUnread;
    }
    EquationPriority::Exact(only)
}

fn priorities_may_order(a: &EquationPriority, b: &EquationPriority) -> bool {
    match (a, b) {
        (EquationPriority::Exact(pa), EquationPriority::Exact(pb)) => pa != pb,
        _ => true,
    }
}

/// Identifies axioms of `kk:t12-eq-priority-owise`'s equation form whose conclusion `\equals`
/// must not be commuted because flipping it would change the theory under `t12` bullet 5:
/// either its head function has another `t12` equation axiom whose priority orders against it,
/// or its right-hand side is an application of a function symbol that has another `t12` equation
/// axiom whose priority would order against the flipped sentence.
fn collect_protected_equation_conclusions(def: &Definition) -> HashSet<(usize, usize)> {
    let function_symbols = collect_function_symbols(def);
    if function_symbols.is_empty() {
        return HashSet::new();
    }

    let mut equations_by_fn: HashMap<String, Vec<(usize, usize, EquationPriority)>> =
        HashMap::new();
    for (mod_idx, module) in def.modules.iter().enumerate() {
        for (sent_idx, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if attributes.find_by_symbol("simplification").is_some() {
                continue;
            }
            let Pattern::Implies { right, .. } = pattern.as_ref() else {
                continue;
            };
            let Pattern::Equals { left, .. } = right.as_ref() else {
                continue;
            };
            if let Some(head) = function_app_head(left, &function_symbols) {
                equations_by_fn.entry(head.to_owned()).or_default().push((
                    mod_idx,
                    sent_idx,
                    equation_priority(attributes),
                ));
            }
        }
    }

    let mut protected = HashSet::new();
    for (mod_idx, module) in def.modules.iter().enumerate() {
        for (sent_idx, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if attributes.find_by_symbol("simplification").is_some() {
                continue;
            }
            let Pattern::Implies { right, .. } = pattern.as_ref() else {
                continue;
            };
            let Pattern::Equals {
                left, right: rhs, ..
            } = right.as_ref()
            else {
                continue;
            };

            let prio = equation_priority(attributes);
            let has_ordering_sibling = |head: &str| {
                equations_by_fn.get(head).is_some_and(|siblings| {
                    siblings.iter().any(|(other_mod, other_sent, other_prio)| {
                        (*other_mod != mod_idx || *other_sent != sent_idx)
                            && priorities_may_order(&prio, other_prio)
                    })
                })
            };

            let left_ordered =
                function_app_head(left, &function_symbols).is_some_and(has_ordering_sibling);
            let right_ordered =
                function_app_head(rhs, &function_symbols).is_some_and(has_ordering_sibling);
            if left_ordered || right_ordered {
                protected.insert((mod_idx, sent_idx));
            }
        }
    }

    protected
}

fn commute_predicates_in_definition(
    def: &mut Definition,
    protected_conclusions: &HashSet<(usize, usize)>,
    rng: &mut SplitMix64,
    force_first: bool,
) -> usize {
    let mut total = 0_usize;
    for (mod_idx, module) in def.modules.iter_mut().enumerate() {
        for (sent_idx, sentence) in module.sentences.iter_mut().enumerate() {
            let pattern = match sentence {
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    pattern.as_mut()
                }
                _ => continue,
            };
            if protected_conclusions.contains(&(mod_idx, sent_idx))
                && let Pattern::Implies {
                    left: premise,
                    right: conclusion,
                    ..
                } = pattern
            {
                let c_prem = commute_predicates_pattern(premise, rng, force_first && total == 0);
                total += c_prem;
                if let Pattern::Equals { left, right, .. } = conclusion.as_mut() {
                    let c_left = commute_predicates_pattern(left, rng, force_first && total == 0);
                    total += c_left;
                    let c_right = commute_predicates_pattern(right, rng, force_first && total == 0);
                    total += c_right;
                } else {
                    total += commute_predicates_pattern(conclusion, rng, force_first && total == 0);
                }
                continue;
            }
            total += commute_predicates_pattern(pattern, rng, force_first && total == 0);
        }
    }
    total
}

fn commute_predicates_pattern(
    root: &mut Pattern,
    rng: &mut SplitMix64,
    mut force_first: bool,
) -> usize {
    let mut stack: Vec<&mut Pattern> = vec![root];
    let mut children = Vec::new();
    let mut commuted = 0_usize;

    while let Some(node) = stack.pop() {
        match node {
            Pattern::Equals { left, right, .. } | Pattern::In { left, right, .. } => {
                if left != right && (force_first || rng.next_bool()) {
                    std::mem::swap(left, right);
                    commuted += 1;
                    force_first = false;
                }
                stack.push(right.as_mut());
                stack.push(left.as_mut());
            }
            other => {
                children.clear();
                other.direct_children_mut(&mut children);
                for child in children.drain(..).rev() {
                    stack.push(child);
                }
            }
        }
    }

    commuted
}

// -------------------------------------------------------------------------------------------------
// DuplicateOperand (`duplicate-operand`)
// -------------------------------------------------------------------------------------------------

fn known_pattern_sort(pattern: &Pattern) -> Option<Sort> {
    match pattern {
        Pattern::ElementVariable { sort, .. }
        | Pattern::SetVariable { sort, .. }
        | Pattern::DomainValue { sort, .. }
        | Pattern::Top { sort }
        | Pattern::Bottom { sort }
        | Pattern::Not { sort, .. }
        | Pattern::And { sort, .. }
        | Pattern::Or { sort, .. }
        | Pattern::Implies { sort, .. }
        | Pattern::Iff { sort, .. }
        | Pattern::Exists { sort, .. }
        | Pattern::Forall { sort, .. }
        | Pattern::Next { sort, .. }
        | Pattern::Rewrites { sort, .. } => Some(sort.clone()),
        Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => Some(variable.sort.clone()),
        Pattern::Ceil { result_sort, .. }
        | Pattern::Floor { result_sort, .. }
        | Pattern::Equals { result_sort, .. }
        | Pattern::In { result_sort, .. } => Some(result_sort.clone()),
        Pattern::StringLiteral(_)
        | Pattern::Application { .. }
        | Pattern::LeftAssoc { .. }
        | Pattern::RightAssoc { .. } => None,
    }
}

struct FormBeforeIdemContext {
    unit_symbols: HashSet<String>,
    set_concat_or_idem_symbols: HashSet<String>,
    sort_injection_symbols: HashSet<String>,
    alias_heads: HashMap<String, String>,
}

impl FormBeforeIdemContext {
    fn from_definition(def: &Definition) -> Self {
        let mut unit_symbols = HashSet::new();
        let mut set_concat_or_idem_symbols = HashSet::new();
        let mut sort_injection_symbols = HashSet::new();
        let mut alias_heads = HashMap::new();

        for module in &def.modules {
            for sentence in &module.sentences {
                match sentence {
                    Sentence::SymbolDecl {
                        symbol, attributes, ..
                    }
                    | Sentence::HookedSymbolDecl {
                        symbol, attributes, ..
                    } => {
                        if attributes.find_by_symbol("unit").is_some() {
                            unit_symbols.insert(symbol.as_str().to_owned());
                        }
                        if attributes.find_by_symbol("idem").is_some()
                            || attributes.string_arg("hook") == Some("SET.concat")
                        {
                            set_concat_or_idem_symbols.insert(symbol.as_str().to_owned());
                        }
                        if attributes.find_by_symbol("sortInjection").is_some() {
                            sort_injection_symbols.insert(symbol.as_str().to_owned());
                        }
                    }
                    Sentence::AliasDecl { alias, right, .. } => {
                        if let Pattern::Application { symbol, .. } = right.as_ref() {
                            alias_heads.insert(alias.as_str().to_owned(), symbol.as_str().to_owned());
                        }
                    }
                    _ => {}
                }
            }
        }

        Self {
            unit_symbols,
            set_concat_or_idem_symbols,
            sort_injection_symbols,
            alias_heads,
        }
    }

    fn is_unit_app(&self, pattern: &Pattern) -> bool {
        let Pattern::Application { symbol, .. } = pattern else {
            return false;
        };
        if self.unit_symbols.contains(symbol.as_str()) {
            return true;
        }
        self.alias_heads
            .get(symbol.as_str())
            .is_some_and(|expanded| self.unit_symbols.contains(expanded))
    }

    fn unit_app_head<'a>(&self, pattern: &'a Pattern) -> Option<&'a str> {
        let Pattern::Application { symbol, .. } = pattern else {
            return None;
        };
        self.unit_symbols
            .contains(symbol.as_str())
            .then_some(symbol.as_str())
    }
}

fn is_set_concat_idempotency_erratum(ctx: &FormBeforeIdemContext, pattern: &Pattern) -> bool {
    let Pattern::Equals { left, right, .. } = pattern else {
        return false;
    };
    let matches_side = |app: &Pattern, var: &Pattern| {
        let (
            Pattern::Application { symbol, args, .. },
            Pattern::ElementVariable {
                name: v_name,
                sort: v_sort,
            },
        ) = (app, var)
        else {
            return false;
        };
        if !ctx.set_concat_or_idem_symbols.contains(symbol.as_str()) {
            return false;
        }
        matches!(
            args.as_ref(),
            [
                Pattern::ElementVariable { name: n1, sort: s1 },
                Pattern::ElementVariable { name: n2, sort: s2 },
            ] if n1 == v_name && s1 == v_sort && n2 == v_name && s2 == v_sort
        )
    };
    matches_side(left, right) || matches_side(right, left)
}

fn is_cell_collection_injection_no_junk(ctx: &FormBeforeIdemContext, pattern: &Pattern) -> bool {
    let Pattern::Or { args, .. } = pattern else {
        return false;
    };
    let is_exists_inj = |pat: &Pattern| {
        matches!(
            pat,
            Pattern::Exists { body, .. }
                if matches!(
                    body.as_ref(),
                    Pattern::Application { symbol, .. }
                        if ctx.sort_injection_symbols.contains(symbol.as_str())
                )
        )
    };
    match args.as_ref() {
        [a, b] => {
            (is_exists_inj(a) && matches!(b, Pattern::Bottom { .. }))
                || (is_exists_inj(b) && matches!(a, Pattern::Bottom { .. }))
        }
        _ => false,
    }
}

/// Returns `true` when `sentence` matches an erratum form keyed on its exact written shape
/// (`t100 (4)(a)/(b)` constructor-unit no-confusion, `t35` `SET.concat` idempotency, or
/// cell-collection injection no-junk) under ruling `FORM-BEFORE-IDEM`.
fn is_erratum_sentence(ctx: &FormBeforeIdemContext, sentence: &Sentence) -> bool {
    let Sentence::Axiom { pattern, .. } = sentence else {
        return false;
    };
    match pattern.as_ref() {
        // t100 (4)(a): \not(\and(c(X..), d(Y..))) where c or d carries `unit`.
        Pattern::Not { arg, .. } => matches!(
            arg.as_ref(),
            Pattern::And { args, .. } if args.iter().any(|op| ctx.is_unit_app(op))
        ),
        // t100 (4)(b): \implies(\and(c(X..), c(Y..)), c(\and(X0, Y0), ...)) where c carries `unit`.
        Pattern::Implies { left, right, .. } => {
            let Some(head) = ctx.unit_app_head(right) else {
                return false;
            };
            matches!(
                left.as_ref(),
                Pattern::And { args, .. }
                    if args.len() == 2
                        && ctx.unit_app_head(&args[0]) == Some(head)
                        && ctx.unit_app_head(&args[1]) == Some(head)
            )
        }
        // t35 unconditional SET.concat / idem idempotency erratum.
        p if is_set_concat_idempotency_erratum(ctx, p) => true,
        // Cell-collection injection no-junk erratum.
        p if is_cell_collection_injection_no_junk(ctx, p) => true,
        _ => false,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KeyedSentenceShape {
    /// `t12` equation shape: `\implies(req, \equals(lhs, rhs))`,
    /// `\implies(req, \and(\equals(lhs, rhs), ens))`, or bare `\equals(lhs, rhs)`.
    Equation,
    /// `t02` rewrite shape: `\rewrites(lhs, rhs)`, `\implies(req, \rewrites(lhs, rhs))`,
    /// `\rewrites(\and(lhs, req), \and(rhs, ens))`, or `\implies(lhs, \next(rhs))`.
    Rewrite,
    /// Ordinary sentence without an entry-keyed outer form.
    Other,
}

fn peel_outer_forall(mut pattern: &Pattern) -> &Pattern {
    while let Pattern::Forall { body, .. } = pattern {
        pattern = body;
    }
    pattern
}

fn peel_outer_forall_mut(mut pattern: &mut Pattern) -> &mut Pattern {
    while matches!(pattern, Pattern::Forall { .. }) {
        let Pattern::Forall { body, .. } = pattern else {
            unreachable!();
        };
        pattern = body.as_mut();
    }
    pattern
}

fn is_equation_conclusion(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Equals { .. } => true,
        Pattern::And { args, .. } => args.iter().any(|arg| matches!(arg, Pattern::Equals { .. })),
        _ => false,
    }
}

fn classify_keyed_sentence_shape(root: &Pattern) -> KeyedSentenceShape {
    match peel_outer_forall(root) {
        Pattern::Rewrites { .. } => KeyedSentenceShape::Rewrite,
        Pattern::Implies { right, .. }
            if matches!(right.as_ref(), Pattern::Rewrites { .. } | Pattern::Next { .. }) =>
        {
            KeyedSentenceShape::Rewrite
        }
        Pattern::Equals { .. } => KeyedSentenceShape::Equation,
        Pattern::Implies { right, .. } if is_equation_conclusion(right) => {
            KeyedSentenceShape::Equation
        }
        _ => KeyedSentenceShape::Other,
    }
}

fn push_equation_equals_operands<'a>(left: &'a Pattern, right: &'a Pattern, stack: &mut Vec<&'a Pattern>) {
    match (left, right) {
        (Pattern::Application { args, .. }, _) => {
            stack.push(right);
            for arg in args.iter().rev() {
                stack.push(arg);
            }
        }
        (_, Pattern::Application { args, .. }) => {
            for arg in args.iter().rev() {
                stack.push(arg);
            }
            stack.push(left);
        }
        _ => {
            stack.push(right);
            stack.push(left);
        }
    }
}

fn push_equation_equals_operands_mut<'a>(
    left: &'a mut Pattern,
    right: &'a mut Pattern,
    stack: &mut Vec<&'a mut Pattern>,
) {
    let left_is_app = matches!(left, Pattern::Application { .. });
    let right_is_app = matches!(right, Pattern::Application { .. });
    if left_is_app {
        stack.push(right);
        if let Pattern::Application { args, .. } = left {
            for arg in args.iter_mut().rev() {
                stack.push(arg);
            }
        }
    } else if right_is_app {
        if let Pattern::Application { args, .. } = right {
            for arg in args.iter_mut().rev() {
                stack.push(arg);
            }
        }
        stack.push(left);
    } else {
        stack.push(right);
        stack.push(left);
    }
}

fn push_rewrite_side_operands<'a>(side: &'a Pattern, peel_exists: bool, stack: &mut Vec<&'a Pattern>) {
    let mut cur = side;
    if peel_exists {
        while let Pattern::Exists { body, .. } = cur {
            cur = body;
        }
    }
    if let Pattern::And { args, .. } = cur {
        for arg in args.iter().rev() {
            stack.push(arg);
        }
    } else {
        stack.push(cur);
    }
}

fn push_rewrite_side_operands_mut<'a>(
    mut side: &'a mut Pattern,
    peel_exists: bool,
    stack: &mut Vec<&'a mut Pattern>,
) {
    if peel_exists {
        while matches!(side, Pattern::Exists { .. }) {
            let Pattern::Exists { body, .. } = side else {
                unreachable!();
            };
            side = body.as_mut();
        }
    }
    if let Pattern::And { args, .. } = side {
        for arg in args.iter_mut().rev() {
            stack.push(arg);
        }
    } else {
        stack.push(side);
    }
}

fn wrap_idempotent(sort: Sort, first: Pattern, second: Pattern, use_or: bool) -> Pattern {
    let args = Box::new([first, second]);
    if use_or {
        Pattern::Or { sort, args }
    } else {
        Pattern::And { sort, args }
    }
}

fn apply_duplicate_operand(def: &Definition, seed: u64) -> Option<(Definition, String)> {
    let ctx = FormBeforeIdemContext::from_definition(def);
    let mut rng = SplitMix64::new(seed ^ 0xD009_09E4_0000_0005);
    let mut transformed = def.clone();
    let mut duplicated = 0_usize;

    for module in &mut transformed.modules {
        for sentence in &mut module.sentences {
            if is_erratum_sentence(&ctx, sentence) {
                continue;
            }
            let pattern = match sentence {
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    pattern.as_mut()
                }
                _ => continue,
            };
            if duplicate_one_operand_in_sentence(pattern, &mut rng) {
                duplicated += 1;
            }
        }
    }

    if duplicated == 0 {
        return None;
    }

    let summary = format!("duplicated an idempotent operand in {duplicated} sentence(s)");
    Some((transformed, summary))
}

fn count_dup_sites(root: &Pattern) -> usize {
    let mut count = 0_usize;
    let shape = classify_keyed_sentence_shape(root);
    let inner = peel_outer_forall(root);

    let mut stack: Vec<&Pattern> = Vec::new();
    let mut children = Vec::new();

    match shape {
        KeyedSentenceShape::Equation => match inner {
            Pattern::Implies { left, right, .. } => {
                count += 1; // premise `req` wrap site
                match right.as_ref() {
                    Pattern::Equals {
                        left: eq_lhs,
                        right: eq_rhs,
                        ..
                    } => push_equation_equals_operands(eq_lhs, eq_rhs, &mut stack),
                    Pattern::And { args, .. } => {
                        for arg in args.iter().rev() {
                            if let Pattern::Equals {
                                left: eq_lhs,
                                right: eq_rhs,
                                ..
                            } = arg
                            {
                                push_equation_equals_operands(eq_lhs, eq_rhs, &mut stack);
                            } else {
                                stack.push(arg);
                            }
                        }
                    }
                    other => stack.push(other),
                }
                stack.push(left);
            }
            Pattern::Equals {
                left: eq_lhs,
                right: eq_rhs,
                ..
            } => push_equation_equals_operands(eq_lhs, eq_rhs, &mut stack),
            _ => {}
        },
        KeyedSentenceShape::Rewrite => match inner {
            Pattern::Rewrites { left, right, .. } => {
                push_rewrite_side_operands(right, true, &mut stack);
                push_rewrite_side_operands(left, false, &mut stack);
            }
            Pattern::Implies { left, right, .. } => match right.as_ref() {
                Pattern::Rewrites {
                    left: rw_lhs,
                    right: rw_rhs,
                    ..
                } => {
                    count += 1; // conditional rewrite premise `req` wrap site
                    push_rewrite_side_operands(rw_rhs, true, &mut stack);
                    push_rewrite_side_operands(rw_lhs, false, &mut stack);
                    stack.push(left);
                }
                Pattern::Next { arg: next_rhs, .. } => {
                    push_rewrite_side_operands(next_rhs, true, &mut stack);
                    push_rewrite_side_operands(left, false, &mut stack);
                }
                _ => {}
            },
            _ => {}
        },
        KeyedSentenceShape::Other => {
            if known_pattern_sort(root).is_some() {
                count += 1;
            }
            stack.push(root);
        }
    }

    while let Some(node) = stack.pop() {
        match node {
            Pattern::And { args, .. } | Pattern::Or { args, .. } if !args.is_empty() => {
                count += 1;
            }
            Pattern::Implies { .. } => {
                count += 1;
            }
            _ => {}
        }
        children.clear();
        node.direct_children(&mut children);
        for child in children.drain(..).rev() {
            stack.push(child);
        }
    }
    count
}

#[expect(
    clippy::too_many_lines,
    reason = "cohesive FORM-BEFORE-IDEM site selection across equation, rewrite, and general sentences"
)]
fn duplicate_one_operand_in_sentence(root: &mut Pattern, rng: &mut SplitMix64) -> bool {
    let total_sites = count_dup_sites(root);
    if total_sites == 0 {
        return false;
    }
    let chosen = rng.next_usize(total_sites);
    let mode = rng.next_usize(3);
    let mut site_idx = 0_usize;

    let shape = classify_keyed_sentence_shape(root);
    let mut stack: Vec<&mut Pattern> = Vec::new();
    let mut children = Vec::new();

    match shape {
        KeyedSentenceShape::Equation => match peel_outer_forall_mut(root) {
            Pattern::Implies {
                sort, left, right, ..
            } => {
                if site_idx == chosen {
                    let orig =
                        std::mem::replace(left.as_mut(), Pattern::StringLiteral(String::new()));
                    let copy = orig.clone();
                    **left = wrap_idempotent(sort.clone(), orig, copy, mode % 2 == 1);
                    return true;
                }
                site_idx += 1;
                match right.as_mut() {
                    Pattern::Equals {
                        left: eq_lhs,
                        right: eq_rhs,
                        ..
                    } => push_equation_equals_operands_mut(eq_lhs, eq_rhs, &mut stack),
                    Pattern::And { args, .. } => {
                        for arg in args.iter_mut().rev() {
                            if let Pattern::Equals {
                                left: eq_lhs,
                                right: eq_rhs,
                                ..
                            } = arg
                            {
                                push_equation_equals_operands_mut(eq_lhs, eq_rhs, &mut stack);
                            } else {
                                stack.push(arg);
                            }
                        }
                    }
                    other => stack.push(other),
                }
                stack.push(left.as_mut());
            }
            Pattern::Equals {
                left: eq_lhs,
                right: eq_rhs,
                ..
            } => push_equation_equals_operands_mut(eq_lhs, eq_rhs, &mut stack),
            _ => {}
        },
        KeyedSentenceShape::Rewrite => match peel_outer_forall_mut(root) {
            Pattern::Rewrites { left, right, .. } => {
                push_rewrite_side_operands_mut(right.as_mut(), true, &mut stack);
                push_rewrite_side_operands_mut(left.as_mut(), false, &mut stack);
            }
            Pattern::Implies {
                sort, left, right, ..
            } => match right.as_mut() {
                Pattern::Rewrites {
                    left: rw_lhs,
                    right: rw_rhs,
                    ..
                } => {
                    if site_idx == chosen {
                        let orig =
                            std::mem::replace(left.as_mut(), Pattern::StringLiteral(String::new()));
                        let copy = orig.clone();
                        **left = wrap_idempotent(sort.clone(), orig, copy, mode % 2 == 1);
                        return true;
                    }
                    site_idx += 1;
                    push_rewrite_side_operands_mut(rw_rhs.as_mut(), true, &mut stack);
                    push_rewrite_side_operands_mut(rw_lhs.as_mut(), false, &mut stack);
                    stack.push(left.as_mut());
                }
                Pattern::Next { arg: next_rhs, .. } => {
                    push_rewrite_side_operands_mut(next_rhs.as_mut(), true, &mut stack);
                    push_rewrite_side_operands_mut(left.as_mut(), false, &mut stack);
                }
                _ => {}
            },
            _ => {}
        },
        KeyedSentenceShape::Other => {
            if let Some(sort) = known_pattern_sort(root) {
                if site_idx == chosen {
                    let orig = std::mem::replace(root, Pattern::StringLiteral(String::new()));
                    let copy = orig.clone();
                    *root = wrap_idempotent(sort, orig, copy, mode % 2 == 1);
                    return true;
                }
                site_idx += 1;
            }
            stack.push(root);
        }
    }

    while let Some(node) = stack.pop() {
        let is_candidate = matches!(
            node,
            Pattern::And { args, .. } | Pattern::Or { args, .. } if !args.is_empty()
        ) || matches!(node, Pattern::Implies { .. });

        if is_candidate {
            if site_idx == chosen {
                apply_dup_at_node(node, mode, rng);
                return true;
            }
            site_idx += 1;
        }

        children.clear();
        node.direct_children_mut(&mut children);
        for child in children.drain(..).rev() {
            stack.push(child);
        }
    }
    false
}

fn apply_dup_at_node(node: &mut Pattern, mode: usize, rng: &mut SplitMix64) {
    match node {
        Pattern::And { sort, args } | Pattern::Or { sort, args } if !args.is_empty() => {
            let pick = rng.next_usize(args.len());
            match mode {
                0 => {
                    let mut next = Vec::with_capacity(args.len() + 1);
                    let existing = std::mem::replace(args, Box::new([]));
                    for (idx, item) in Vec::from(existing).into_iter().enumerate() {
                        if idx == pick {
                            next.push(item.clone());
                        }
                        next.push(item);
                    }
                    *args = next.into_boxed_slice();
                }
                1 => {
                    let orig = std::mem::replace(&mut args[pick], Pattern::StringLiteral(String::new()));
                    let copy = orig.clone();
                    args[pick] = wrap_idempotent(sort.clone(), orig, copy, false);
                }
                _ => {
                    let orig = std::mem::replace(&mut args[pick], Pattern::StringLiteral(String::new()));
                    let copy = orig.clone();
                    args[pick] = wrap_idempotent(sort.clone(), orig, copy, true);
                }
            }
        }
        Pattern::Implies { sort, left, .. } => {
            let orig = std::mem::replace(left.as_mut(), Pattern::StringLiteral(String::new()));
            let copy = orig.clone();
            **left = wrap_idempotent(sort.clone(), orig, copy, mode % 2 == 1);
        }
        _ => {}
    }
}

// -------------------------------------------------------------------------------------------------
// AlphaEqualCopy (`alpha-equal-copy`)
// -------------------------------------------------------------------------------------------------

fn pattern_has_binder(pattern: &Pattern) -> bool {
    visit_pattern(pattern, &mut |node| {
        if matches!(
            node,
            Pattern::Exists { .. }
                | Pattern::Forall { .. }
                | Pattern::Mu { .. }
                | Pattern::Nu { .. }
        ) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn alpha_rename_bound_only(
    pattern: &mut Pattern,
    used: &mut HashSet<String>,
    rng: &mut SplitMix64,
) -> usize {
    enum Action<'a> {
        Visit(&'a mut Pattern),
        PopBinder,
    }

    let tag = rng.next_u32();
    let mut next_index = 0_usize;
    let mut binders: Vec<(VariableKind, String, Identifier)> = Vec::new();
    let mut stack = vec![Action::Visit(pattern)];
    let mut children = Vec::new();
    let mut renamed = 0_usize;

    while let Some(action) = stack.pop() {
        match action {
            Action::PopBinder => {
                let _ = binders.pop();
            }
            Action::Visit(node) => match node {
                Pattern::ElementVariable { name, .. } => {
                    if let Some((_, _, fresh)) = binders
                        .iter()
                        .rev()
                        .find(|(k, orig, _)| *k == VariableKind::Element && orig == name.as_str())
                    {
                        *name = fresh.clone();
                    }
                }
                Pattern::SetVariable { name, .. } => {
                    if let Some((_, _, fresh)) = binders
                        .iter()
                        .rev()
                        .find(|(k, orig, _)| *k == VariableKind::Set && orig == name.as_str())
                    {
                        *name = fresh.clone();
                    }
                }
                Pattern::Exists { variable, body, .. }
                | Pattern::Forall { variable, body, .. }
                | Pattern::Mu { variable, body }
                | Pattern::Nu { variable, body } => {
                    let orig = variable.name.as_str().to_owned();
                    let fresh = allocate_fresh_var(variable.kind, tag, &mut next_index, used);
                    variable.name = fresh.clone();
                    renamed += 1;
                    binders.push((variable.kind, orig, fresh));
                    stack.push(Action::PopBinder);
                    stack.push(Action::Visit(body.as_mut()));
                }
                other => {
                    children.clear();
                    other.direct_children_mut(&mut children);
                    for child in children.drain(..).rev() {
                        stack.push(Action::Visit(child));
                    }
                }
            },
        }
    }

    renamed
}

fn apply_alpha_equal_copy(def: &Definition, seed: u64) -> Option<(Definition, String)> {
    let ctx = FormBeforeIdemContext::from_definition(def);
    let mut rng = SplitMix64::new(seed ^ 0xA1FA_C097_0000_0006);
    let mut transformed = def.clone();
    let mut copied = 0_usize;

    for module in &mut transformed.modules {
        for sentence in &mut module.sentences {
            if is_erratum_sentence(&ctx, sentence) {
                continue;
            }
            let pattern = match sentence {
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    pattern.as_mut()
                }
                _ => continue,
            };
            if alpha_equal_copy_in_sentence(pattern, &mut rng) {
                copied += 1;
            }
        }
    }

    if copied == 0 {
        return None;
    }

    let summary = format!("added an alpha-equal quantified copy in {copied} sentence(s)");
    Some((transformed, summary))
}

fn is_alpha_copy_candidate(node: &Pattern) -> bool {
    match node {
        Pattern::And { args, .. } | Pattern::Or { args, .. } => {
            args.iter().any(pattern_has_binder)
        }
        Pattern::Implies { left, .. } => pattern_has_binder(left),
        Pattern::Exists { .. }
        | Pattern::Forall { .. }
        | Pattern::Mu { .. }
        | Pattern::Nu { .. } => true,
        _ => false,
    }
}

fn count_alpha_copy_sites(root: &Pattern) -> usize {
    let mut count = 0_usize;
    let shape = classify_keyed_sentence_shape(root);
    let inner = peel_outer_forall(root);
    let mut stack: Vec<&Pattern> = Vec::new();
    let mut children = Vec::new();

    match shape {
        KeyedSentenceShape::Equation => match inner {
            Pattern::Implies { left, right, .. } => {
                if pattern_has_binder(left) {
                    count += 1;
                }
                match right.as_ref() {
                    Pattern::Equals {
                        left: eq_lhs,
                        right: eq_rhs,
                        ..
                    } => push_equation_equals_operands(eq_lhs, eq_rhs, &mut stack),
                    Pattern::And { args, .. } => {
                        for arg in args.iter().rev() {
                            if let Pattern::Equals {
                                left: eq_lhs,
                                right: eq_rhs,
                                ..
                            } = arg
                            {
                                push_equation_equals_operands(eq_lhs, eq_rhs, &mut stack);
                            } else {
                                stack.push(arg);
                            }
                        }
                    }
                    other => stack.push(other),
                }
                stack.push(left);
            }
            Pattern::Equals {
                left: eq_lhs,
                right: eq_rhs,
                ..
            } => push_equation_equals_operands(eq_lhs, eq_rhs, &mut stack),
            _ => {}
        },
        KeyedSentenceShape::Rewrite => match inner {
            Pattern::Rewrites { left, right, .. } => {
                push_rewrite_side_operands(right, true, &mut stack);
                push_rewrite_side_operands(left, false, &mut stack);
            }
            Pattern::Implies { left, right, .. } => match right.as_ref() {
                Pattern::Rewrites {
                    left: rw_lhs,
                    right: rw_rhs,
                    ..
                } => {
                    if pattern_has_binder(left) {
                        count += 1;
                    }
                    push_rewrite_side_operands(rw_rhs, true, &mut stack);
                    push_rewrite_side_operands(rw_lhs, false, &mut stack);
                    stack.push(left);
                }
                Pattern::Next { arg: next_rhs, .. } => {
                    push_rewrite_side_operands(next_rhs, true, &mut stack);
                    push_rewrite_side_operands(left, false, &mut stack);
                }
                _ => {}
            },
            _ => {}
        },
        KeyedSentenceShape::Other => {
            stack.push(root);
        }
    }

    while let Some(node) = stack.pop() {
        if is_alpha_copy_candidate(node) {
            count += 1;
        }
        children.clear();
        node.direct_children(&mut children);
        for child in children.drain(..).rev() {
            stack.push(child);
        }
    }
    count
}

#[expect(
    clippy::too_many_lines,
    reason = "cohesive FORM-BEFORE-IDEM alpha-copy site selection across equation, rewrite, and general sentences"
)]
fn alpha_equal_copy_in_sentence(root: &mut Pattern, rng: &mut SplitMix64) -> bool {
    if !pattern_has_binder(root) {
        return false;
    }
    let total_sites = count_alpha_copy_sites(root);
    if total_sites == 0 {
        return false;
    }

    let mut used = collect_pattern_var_names(root);
    let chosen = rng.next_usize(total_sites);
    let mode = rng.next_usize(3);
    let mut site_idx = 0_usize;

    let shape = classify_keyed_sentence_shape(root);
    let mut stack: Vec<&mut Pattern> = Vec::new();
    let mut children = Vec::new();

    match shape {
        KeyedSentenceShape::Equation => match peel_outer_forall_mut(root) {
            Pattern::Implies {
                sort, left, right, ..
            } => {
                if pattern_has_binder(left) {
                    if site_idx == chosen {
                        let orig = std::mem::replace(
                            left.as_mut(),
                            Pattern::StringLiteral(String::new()),
                        );
                        let mut copy = orig.clone();
                        let _ = alpha_rename_bound_only(&mut copy, &mut used, rng);
                        **left = wrap_idempotent(sort.clone(), orig, copy, mode % 2 == 1);
                        return true;
                    }
                    site_idx += 1;
                }
                match right.as_mut() {
                    Pattern::Equals {
                        left: eq_lhs,
                        right: eq_rhs,
                        ..
                    } => push_equation_equals_operands_mut(eq_lhs, eq_rhs, &mut stack),
                    Pattern::And { args, .. } => {
                        for arg in args.iter_mut().rev() {
                            if let Pattern::Equals {
                                left: eq_lhs,
                                right: eq_rhs,
                                ..
                            } = arg
                            {
                                push_equation_equals_operands_mut(eq_lhs, eq_rhs, &mut stack);
                            } else {
                                stack.push(arg);
                            }
                        }
                    }
                    other => stack.push(other),
                }
                stack.push(left.as_mut());
            }
            Pattern::Equals {
                left: eq_lhs,
                right: eq_rhs,
                ..
            } => push_equation_equals_operands_mut(eq_lhs, eq_rhs, &mut stack),
            _ => {}
        },
        KeyedSentenceShape::Rewrite => match peel_outer_forall_mut(root) {
            Pattern::Rewrites { left, right, .. } => {
                push_rewrite_side_operands_mut(right.as_mut(), true, &mut stack);
                push_rewrite_side_operands_mut(left.as_mut(), false, &mut stack);
            }
            Pattern::Implies {
                sort, left, right, ..
            } => match right.as_mut() {
                Pattern::Rewrites {
                    left: rw_lhs,
                    right: rw_rhs,
                    ..
                } => {
                    if pattern_has_binder(left) {
                        if site_idx == chosen {
                            let orig = std::mem::replace(
                                left.as_mut(),
                                Pattern::StringLiteral(String::new()),
                            );
                            let mut copy = orig.clone();
                            let _ = alpha_rename_bound_only(&mut copy, &mut used, rng);
                            **left = wrap_idempotent(sort.clone(), orig, copy, mode % 2 == 1);
                            return true;
                        }
                        site_idx += 1;
                    }
                    push_rewrite_side_operands_mut(rw_rhs.as_mut(), true, &mut stack);
                    push_rewrite_side_operands_mut(rw_lhs.as_mut(), false, &mut stack);
                    stack.push(left.as_mut());
                }
                Pattern::Next { arg: next_rhs, .. } => {
                    push_rewrite_side_operands_mut(next_rhs.as_mut(), true, &mut stack);
                    push_rewrite_side_operands_mut(left.as_mut(), false, &mut stack);
                }
                _ => {}
            },
            _ => {}
        },
        KeyedSentenceShape::Other => {
            stack.push(root);
        }
    }

    while let Some(node) = stack.pop() {
        if is_alpha_copy_candidate(node) {
            if site_idx == chosen {
                apply_alpha_copy_at_node(node, mode, &mut used, rng);
                return true;
            }
            site_idx += 1;
        }
        children.clear();
        node.direct_children_mut(&mut children);
        for child in children.drain(..).rev() {
            stack.push(child);
        }
    }
    false
}

fn apply_alpha_copy_at_node(
    node: &mut Pattern,
    mode: usize,
    used: &mut HashSet<String>,
    rng: &mut SplitMix64,
) {
    match node {
        Pattern::And { sort, args } | Pattern::Or { sort, args } => {
            let eligible: Vec<usize> = args
                .iter()
                .enumerate()
                .filter_map(|(idx, arg)| pattern_has_binder(arg).then_some(idx))
                .collect();
            if eligible.is_empty() {
                return;
            }
            let pick = eligible[rng.next_usize(eligible.len())];
            match mode {
                0 => {
                    let mut next = Vec::with_capacity(args.len() + 1);
                    let existing = std::mem::replace(args, Box::new([]));
                    for (idx, item) in Vec::from(existing).into_iter().enumerate() {
                        if idx == pick {
                            let mut copy = item.clone();
                            let _ = alpha_rename_bound_only(&mut copy, used, rng);
                            next.push(item);
                            next.push(copy);
                        } else {
                            next.push(item);
                        }
                    }
                    *args = next.into_boxed_slice();
                }
                1 => {
                    let orig =
                        std::mem::replace(&mut args[pick], Pattern::StringLiteral(String::new()));
                    let mut copy = orig.clone();
                    let _ = alpha_rename_bound_only(&mut copy, used, rng);
                    args[pick] = wrap_idempotent(sort.clone(), orig, copy, false);
                }
                _ => {
                    let orig =
                        std::mem::replace(&mut args[pick], Pattern::StringLiteral(String::new()));
                    let mut copy = orig.clone();
                    let _ = alpha_rename_bound_only(&mut copy, used, rng);
                    args[pick] = wrap_idempotent(sort.clone(), orig, copy, true);
                }
            }
        }
        Pattern::Implies { sort, left, .. } => {
            let orig = std::mem::replace(left.as_mut(), Pattern::StringLiteral(String::new()));
            let mut copy = orig.clone();
            let _ = alpha_rename_bound_only(&mut copy, used, rng);
            **left = wrap_idempotent(sort.clone(), orig, copy, mode % 2 == 1);
        }
        Pattern::Exists { sort, .. } | Pattern::Forall { sort, .. } => {
            let s = sort.clone();
            let orig = std::mem::replace(node, Pattern::StringLiteral(String::new()));
            let mut copy = orig.clone();
            let _ = alpha_rename_bound_only(&mut copy, used, rng);
            *node = wrap_idempotent(s, orig, copy, mode % 2 == 1);
        }
        Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
            let s = variable.sort.clone();
            let orig = std::mem::replace(node, Pattern::StringLiteral(String::new()));
            let mut copy = orig.clone();
            let _ = alpha_rename_bound_only(&mut copy, used, rng);
            *node = wrap_idempotent(s, orig, copy, mode % 2 == 1);
        }
        _ => {}
    }
}

// -------------------------------------------------------------------------------------------------
// Reassociate (`reassociate`)
// -------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReassocShape {
    Flat,
    LeftNested,
    RightNested,
    Mixed,
}

#[derive(Clone)]
enum ConnectiveKind {
    And(Sort),
    Or(Sort),
}

impl ConnectiveKind {
    fn from_pattern(pattern: &Pattern) -> Option<Self> {
        match pattern {
            Pattern::And { sort, args } if args.len() >= 2 => Some(Self::And(sort.clone())),
            Pattern::Or { sort, args } if args.len() >= 2 => Some(Self::Or(sort.clone())),
            _ => None,
        }
    }

    fn matches(&self, pattern: &Pattern) -> bool {
        match (self, pattern) {
            (Self::And(sort), Pattern::And { sort: s, args })
            | (Self::Or(sort), Pattern::Or { sort: s, args }) => s == sort && args.len() >= 2,
            _ => false,
        }
    }

    fn build(&self, args: Vec<Pattern>) -> Pattern {
        let boxed = args.into_boxed_slice();
        match self {
            Self::And(sort) => Pattern::And {
                sort: sort.clone(),
                args: boxed,
            },
            Self::Or(sort) => Pattern::Or {
                sort: sort.clone(),
                args: boxed,
            },
        }
    }

    fn build_pair(&self, left: Pattern, right: Pattern) -> Pattern {
        self.build(vec![left, right])
    }
}

fn apply_reassociate(def: &Definition, seed: u64) -> Option<(Definition, String)> {
    let mut rng = SplitMix64::new(seed ^ 0x4EA5_50C1_0000_0007);
    let mut transformed = def.clone();
    let mut reassociated = 0_usize;

    for module in &mut transformed.modules {
        for sentence in &mut module.sentences {
            let pattern = match sentence {
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    pattern.as_mut()
                }
                Sentence::AliasDecl { right, .. } => right.as_mut(),
                _ => continue,
            };
            reassociated += reassociate_pattern(pattern, &mut rng);
        }
    }

    if reassociated == 0 {
        return None;
    }

    let summary = format!("reassociated {reassociated} \\and/\\or chain(s)");
    Some((transformed, summary))
}

fn count_connective_leaves(root: &Pattern, kind: &ConnectiveKind) -> usize {
    let mut work = vec![root];
    let mut leaves = 0_usize;
    while let Some(node) = work.pop() {
        if kind.matches(node) {
            match node {
                Pattern::And { args, .. } | Pattern::Or { args, .. } => {
                    for arg in args.iter().rev() {
                        work.push(arg);
                    }
                }
                _ => leaves += 1,
            }
        } else {
            leaves += 1;
        }
    }
    leaves
}

fn classify_connective_shape(root: &Pattern, kind: &ConnectiveKind) -> ReassocShape {
    match root {
        Pattern::And { args, .. } | Pattern::Or { args, .. } => {
            if args.len() >= 3 && !args.iter().any(|arg| kind.matches(arg)) {
                return ReassocShape::Flat;
            }
        }
        _ => return ReassocShape::Mixed,
    }
    if is_connective_left_nested(root, kind) {
        return ReassocShape::LeftNested;
    }
    if is_connective_right_nested(root, kind) {
        return ReassocShape::RightNested;
    }
    ReassocShape::Mixed
}

fn is_connective_left_nested(mut cur: &Pattern, kind: &ConnectiveKind) -> bool {
    loop {
        if !kind.matches(cur) {
            return true;
        }
        let Some((left, right)) = binary_children(cur) else {
            return false;
        };
        if kind.matches(right) {
            return false;
        }
        cur = left;
    }
}

fn is_connective_right_nested(mut cur: &Pattern, kind: &ConnectiveKind) -> bool {
    loop {
        if !kind.matches(cur) {
            return true;
        }
        let Some((left, right)) = binary_children(cur) else {
            return false;
        };
        if kind.matches(left) {
            return false;
        }
        cur = right;
    }
}

fn flatten_connective_chain(root: Pattern, kind: &ConnectiveKind) -> Vec<Pattern> {
    let mut work = vec![root];
    let mut leaves = Vec::new();
    while let Some(mut cur) = work.pop() {
        if kind.matches(&cur) {
            let args = match &mut cur {
                Pattern::And { args, .. } | Pattern::Or { args, .. } => {
                    std::mem::replace(args, Box::new([]))
                }
                _ => {
                    leaves.push(cur);
                    continue;
                }
            };
            for arg in Vec::from(args).into_iter().rev() {
                work.push(arg);
            }
        } else {
            leaves.push(cur);
        }
    }
    leaves
}

fn rebuild_connective_chain(
    leaves: Vec<Pattern>,
    kind: &ConnectiveKind,
    target: ReassocShape,
) -> Pattern {
    match target {
        ReassocShape::Flat | ReassocShape::Mixed => kind.build(leaves),
        ReassocShape::LeftNested => {
            let mut iter = leaves.into_iter();
            let Some(mut acc) = iter.next() else {
                return Pattern::StringLiteral(String::new());
            };
            for item in iter {
                acc = kind.build_pair(acc, item);
            }
            acc
        }
        ReassocShape::RightNested => {
            let mut iter = leaves.into_iter().rev();
            let Some(mut acc) = iter.next() else {
                return Pattern::StringLiteral(String::new());
            };
            for item in iter {
                acc = kind.build_pair(item, acc);
            }
            acc
        }
    }
}

fn push_reassoc_leaves<'a>(
    node: &'a mut Pattern,
    target: ReassocShape,
    leaf_count: usize,
    stack: &mut Vec<&'a mut Pattern>,
) {
    match target {
        ReassocShape::Flat | ReassocShape::Mixed => match node {
            Pattern::And { args, .. } | Pattern::Or { args, .. } => {
                for arg in args.iter_mut().rev() {
                    stack.push(arg);
                }
            }
            _ => {}
        },
        ReassocShape::LeftNested => push_binary_chain_leaves(node, true, leaf_count, stack),
        ReassocShape::RightNested => push_binary_chain_leaves(node, false, leaf_count, stack),
    }
}

fn reassociate_pattern(root: &mut Pattern, rng: &mut SplitMix64) -> usize {
    let mut stack: Vec<&mut Pattern> = vec![root];
    let mut children = Vec::new();
    let mut reassociated = 0_usize;

    while let Some(node) = stack.pop() {
        if let Some(kind) = ConnectiveKind::from_pattern(node) {
            let leaf_count = count_connective_leaves(node, &kind);
            if leaf_count >= 3 {
                let current = classify_connective_shape(node, &kind);
                let choices: &[ReassocShape] = match current {
                    ReassocShape::Flat => &[ReassocShape::LeftNested, ReassocShape::RightNested],
                    ReassocShape::LeftNested => &[ReassocShape::RightNested, ReassocShape::Flat],
                    ReassocShape::RightNested => &[ReassocShape::LeftNested, ReassocShape::Flat],
                    ReassocShape::Mixed => &[
                        ReassocShape::Flat,
                        ReassocShape::LeftNested,
                        ReassocShape::RightNested,
                    ],
                };
                let target = choices[rng.next_usize(choices.len())];
                let taken = std::mem::replace(node, Pattern::StringLiteral(String::new()));
                let leaves = flatten_connective_chain(taken, &kind);
                *node = rebuild_connective_chain(leaves, &kind, target);
                reassociated += 1;
                push_reassoc_leaves(node, target, leaf_count, &mut stack);
                continue;
            }
        }
        children.clear();
        node.direct_children_mut(&mut children);
        for child in children.drain(..).rev() {
            stack.push(child);
        }
    }

    reassociated
}

// -------------------------------------------------------------------------------------------------
// InertAttribute (`inert-attribute`)
// -------------------------------------------------------------------------------------------------

/// Semantic KORE attributes requiring exact declared form (`function` is explicitly excluded
/// because it is read by-name per `t811-by-name`, and `priority` is explicitly excluded because
/// `t409 (4)` treats non-exact `priority` forms as unstated rather than absent).
const SEMANTIC_EXACT_ATTRIBUTES: &[&str] = &[
    "sortInjection",
    "constructor",
    "functional",
    "total",
    "injective",
    "anywhere",
    "comm",
    "assoc",
    "idem",
    "unit",
    "element",
    "simplification",
    "symbol-overload",
    "overload",
    "hasDomainValues",
    "hook",
    "subsort",
    "macro",
    "macro-rec",
    "alias",
    "alias-rec",
    "non-executable",
    "owise",
    "binder",
];

fn is_semantic_exact_attribute(name: &str) -> bool {
    SEMANTIC_EXACT_ATTRIBUTES.contains(&name)
}

#[derive(Clone)]
enum AttrPerturbation {
    SortParam(Identifier),
    StringArg,
    SymbolArg,
}

impl AttrPerturbation {
    const fn label(&self) -> &'static str {
        match self {
            Self::SortParam(_) => "extra-sort-param",
            Self::StringArg => "extra-string-arg",
            Self::SymbolArg => "extra-symbol-arg",
        }
    }
}

fn find_concrete_zero_arity_sort(def: &Definition, preferred_mod: usize) -> Option<Identifier> {
    if let Some(module) = def.modules.get(preferred_mod) {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SortDecl {
                    name, sort_vars, ..
                }
                | Sentence::HookedSortDecl {
                    name, sort_vars, ..
                } if sort_vars.is_empty() => return Some(name.clone()),
                _ => {}
            }
        }
    }
    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SortDecl {
                    name, sort_vars, ..
                }
                | Sentence::HookedSortDecl {
                    name, sort_vars, ..
                } if sort_vars.is_empty() => return Some(name.clone()),
                _ => {}
            }
        }
    }
    None
}

fn apply_inert_attribute(def: &Definition, seed: u64) -> Option<TransformedPair> {
    let mut candidates: Vec<(usize, usize, usize, String)> = Vec::new();
    for (mod_idx, module) in def.modules.iter().enumerate() {
        for (sent_idx, sentence) in module.sentences.iter().enumerate() {
            for (attr_idx, attr) in sentence.attributes().iter().enumerate() {
                if let Pattern::Application { symbol, .. } = attr
                    && is_semantic_exact_attribute(symbol.as_str())
                {
                    candidates.push((mod_idx, sent_idx, attr_idx, symbol.as_str().to_owned()));
                }
            }
        }
    }

    if candidates.is_empty() {
        return None;
    }

    let mut rng = SplitMix64::new(seed ^ 0x14E4_7A77_0000_0008);
    let pick = rng.next_usize(candidates.len());
    let (mod_idx, sent_idx, attr_idx, attr_name) = &candidates[pick];

    let mut dropped = def.clone();
    let _ = dropped.modules[*mod_idx].sentences[*sent_idx]
        .attributes_mut()
        .0
        .remove(*attr_idx);

    let mut perturbed = def.clone();
    let target_attr = &mut perturbed.modules[*mod_idx].sentences[*sent_idx]
        .attributes_mut()
        .0[*attr_idx];

    let mut modes: Vec<AttrPerturbation> = Vec::with_capacity(3);
    if let Some(sort_id) = find_concrete_zero_arity_sort(def, *mod_idx) {
        modes.push(AttrPerturbation::SortParam(sort_id));
    }
    let skip_string_arg = attr_name == "simplification"
        && matches!(target_attr, Pattern::Application { args, .. } if args.is_empty());
    if !skip_string_arg {
        modes.push(AttrPerturbation::StringArg);
    }
    modes.push(AttrPerturbation::SymbolArg);

    let mode = &modes[rng.next_usize(modes.len())];
    if let Pattern::Application {
        sort_args, args, ..
    } = target_attr
    {
        match mode {
            AttrPerturbation::SortParam(sort_id) => {
                let mut next_sorts = Vec::from(std::mem::replace(sort_args, Box::new([])));
                next_sorts.push(Sort::concrete(sort_id.clone()));
                *sort_args = next_sorts.into_boxed_slice();
            }
            AttrPerturbation::StringArg => {
                let mut next_args = Vec::from(std::mem::replace(args, Box::new([])));
                next_args.push(Pattern::StringLiteral("inert".to_owned()));
                *args = next_args.into_boxed_slice();
            }
            AttrPerturbation::SymbolArg => {
                let mut next_args = Vec::from(std::mem::replace(args, Box::new([])));
                next_args.push(unit_attr("inert"));
                *args = next_args.into_boxed_slice();
            }
        }
    }

    let ref_text = dropped.to_kore_string();
    let perturbed_text = perturbed.to_kore_string();
    if ref_text == perturbed_text {
        return None;
    }

    let module_name = def.modules[*mod_idx].name.as_str();
    let summary = format!(
        "perturbed semantic attribute `{attr_name}` ({}) in module `{module_name}` vs dropped twin",
        mode.label()
    );
    Some(TransformedPair {
        transform: KoreTransform::InertAttribute,
        seed,
        reference_kore_text: Some(ref_text),
        transformed_kore_text: perturbed_text,
        transformed_start_kore: None,
        sort_renaming: BTreeMap::new(),
        unused_decl_count: None,
        summary,
    })
}

// -------------------------------------------------------------------------------------------------
// InsertUnusedDeclarations (`insert-unused-declarations`)
// -------------------------------------------------------------------------------------------------

fn find_target_module_index_for_config(
    modules: &[Module],
    target_module: Option<&str>,
) -> Option<usize> {
    if let Some(name) = target_module
        && let Some(idx) = modules.iter().position(|m| m.name.as_str() == name)
    {
        return Some(idx);
    }
    find_target_module_index(modules)
}

fn apply_insert_unused_declarations(
    def: &Definition,
    start: Option<&Pattern>,
    seed: u64,
    config: &KoreTransformConfig,
) -> Option<TransformedPair> {
    let count = config.unused_decl_count;
    if count == 0 || definition_has_sort_variable_schema(def) {
        return None;
    }
    let target_idx =
        find_target_module_index_for_config(&def.modules, config.target_module.as_deref())?;
    let (mut existing_sorts, mut existing_symbols) = collect_existing_sorts_and_symbols(def);
    if let Some(start_pat) = start {
        collect_pattern_sorts_and_symbols(start_pat, &mut existing_sorts, &mut existing_symbols);
    }

    let mut transformed = def.clone();
    let target = &mut transformed.modules[target_idx];
    let module_name = target.name.as_str().to_owned();

    for idx in 0..count {
        let sort_name = fresh_name(&format!("SortKayoUnusedDecl{seed}I{idx}"), &existing_sorts);
        existing_sorts.insert(sort_name.clone());
        let sym_name = fresh_name(&format!("LblKayoUnusedDecl{seed}I{idx}"), &existing_symbols);
        existing_symbols.insert(sym_name.clone());

        let sort_id = Identifier::new(sort_name);
        let sym_id = Identifier::new(sym_name);
        let sort_expr = Sort::concrete(sort_id.clone());

        target.sentences.push(Sentence::SortDecl {
            name: sort_id,
            sort_vars: Box::new([]),
            attributes: Attributes::new(),
        });
        target.sentences.push(Sentence::SymbolDecl {
            symbol: sym_id,
            sort_vars: Box::new([]),
            arg_sorts: Box::new([]),
            result_sort: sort_expr,
            attributes: Attributes::new(),
        });
    }

    let kore_text = transformed.to_kore_string();
    let summary = format!(
        "inserted {count} fresh unused sort/symbol declaration pair(s) into module `{module_name}`"
    );
    Some(TransformedPair {
        transform: KoreTransform::InsertUnusedDeclarations,
        seed,
        reference_kore_text: None,
        transformed_kore_text: kore_text,
        transformed_start_kore: None,
        sort_renaming: BTreeMap::new(),
        unused_decl_count: Some(count),
        summary,
    })
}

// -------------------------------------------------------------------------------------------------
// RenameSorts (`rename-sorts`)
// -------------------------------------------------------------------------------------------------

/// Standard K library and hooked domain sorts that must never be renamed by
/// [`KoreTransform::RenameSorts`].
const PROTECTED_LIBRARY_SORTS: &[&str] = &[
    "SortBool",
    "SortInt",
    "SortString",
    "SortStringBuffer",
    "SortBytes",
    "SortMInt",
    "SortFloat",
    "SortList",
    "SortMap",
    "SortSet",
    "SortRangeMap",
    "SortRange",
    "SortBuffer",
    "SortArray",
    "SortK",
    "SortKItem",
    "SortKConfigVar",
    "SortId",
    "SortJSON",
    "SortJSONs",
    "SortJSONKey",
    "SortIOError",
    "SortIOInt",
    "SortIOString",
    "SortIOFile",
    "SortFFIType",
    "SortEndianness",
    "SortSignedness",
    "SortKCell",
    "SortGeneratedTopCell",
    "SortGeneratedCounterCell",
];

/// Returns `true` when `name` has the `Sort<digits>` width-mark shape (`kk:t800-mint-kore-width (2)`).
fn is_width_mark_sort_name(name: &str) -> bool {
    name.strip_prefix("Sort")
        .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

fn collect_mint_width_param_sorts_in_sort(
    sort: &Sort,
    mint_sorts: &HashSet<String>,
    protected: &mut HashSet<String>,
) {
    let _ = visit_sort(sort, &mut |node| {
        if let Sort::Actual { name, args } = node
            && mint_sorts.contains(name.as_str())
        {
            for arg in args {
                collect_sort_names(arg, protected);
            }
        }
        ControlFlow::Continue(())
    });
}

fn collect_mint_width_param_sorts_in_pattern(
    pattern: &Pattern,
    mint_sorts: &HashSet<String>,
    protected: &mut HashSet<String>,
) {
    let _ = visit_pattern_sorts(pattern, &mut |sort| {
        collect_mint_width_param_sorts_in_sort(sort, mint_sorts, protected);
        ControlFlow::Continue(())
    });
}

fn collect_mint_width_param_sorts_in_attrs(
    attributes: &Attributes,
    mint_sorts: &HashSet<String>,
    protected: &mut HashSet<String>,
) {
    for attr in attributes {
        collect_mint_width_param_sorts_in_pattern(attr, mint_sorts, protected);
    }
}

fn collect_protected_sorts_for_rename(
    def: &Definition,
    start: Option<&Pattern>,
) -> (HashSet<String>, HashSet<String>) {
    let mut protected: HashSet<String> = PROTECTED_LIBRARY_SORTS
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    let mut mint_sorts: HashSet<String> = HashSet::from(["SortMInt".to_owned()]);

    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::HookedSortDecl {
                    name, attributes, ..
                } => {
                    protected.insert(name.as_str().to_owned());
                    if attributes.string_arg("hook") == Some("MINT.MInt") {
                        mint_sorts.insert(name.as_str().to_owned());
                    }
                }
                Sentence::SortDecl {
                    name, attributes, ..
                } => {
                    if attributes.find_by_symbol("hook").is_some()
                        || attributes.find_by_symbol("nat").is_some()
                    {
                        protected.insert(name.as_str().to_owned());
                    }
                    if attributes.string_arg("hook") == Some("MINT.MInt") {
                        mint_sorts.insert(name.as_str().to_owned());
                    }
                }
                _ => {}
            }
        }
    }

    collect_mint_width_param_sorts_in_attrs(&def.attributes, &mint_sorts, &mut protected);
    for module in &def.modules {
        collect_mint_width_param_sorts_in_attrs(&module.attributes, &mint_sorts, &mut protected);
        for sentence in &module.sentences {
            collect_mint_width_param_sorts_in_attrs(
                sentence.attributes(),
                &mint_sorts,
                &mut protected,
            );
            match sentence {
                Sentence::SymbolDecl {
                    arg_sorts,
                    result_sort,
                    ..
                }
                | Sentence::HookedSymbolDecl {
                    arg_sorts,
                    result_sort,
                    ..
                } => {
                    for s in arg_sorts {
                        collect_mint_width_param_sorts_in_sort(s, &mint_sorts, &mut protected);
                    }
                    collect_mint_width_param_sorts_in_sort(result_sort, &mint_sorts, &mut protected);
                }
                Sentence::AliasDecl {
                    arg_sorts,
                    result_sort,
                    left,
                    right,
                    ..
                } => {
                    for s in arg_sorts {
                        collect_mint_width_param_sorts_in_sort(s, &mint_sorts, &mut protected);
                    }
                    collect_mint_width_param_sorts_in_sort(result_sort, &mint_sorts, &mut protected);
                    collect_mint_width_param_sorts_in_pattern(left, &mint_sorts, &mut protected);
                    collect_mint_width_param_sorts_in_pattern(right, &mint_sorts, &mut protected);
                }
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    collect_mint_width_param_sorts_in_pattern(pattern, &mint_sorts, &mut protected);
                }
                Sentence::Import { .. }
                | Sentence::SortDecl { .. }
                | Sentence::HookedSortDecl { .. } => {}
            }
        }
    }
    if let Some(start_pat) = start {
        collect_mint_width_param_sorts_in_pattern(start_pat, &mint_sorts, &mut protected);
    }

    let (mut occupied, existing_symbols) = collect_existing_sorts_and_symbols(def);
    // Keep shared sort/symbol/alias names consistent (skip renaming any sort whose identifier also
    // names a symbol or alias, preserving `kk:t414-duplicate-declaration` refusals such as `n23`).
    protected.extend(existing_symbols.iter().cloned());
    occupied.extend(existing_symbols);
    collect_existing_sort_var_names(def, &mut occupied);
    if let Some(start_pat) = start {
        let mut start_sorts = HashSet::new();
        let mut start_syms = HashSet::new();
        collect_pattern_sorts_and_symbols(start_pat, &mut start_sorts, &mut start_syms);
        protected.extend(start_syms.iter().cloned());
        occupied.extend(start_sorts);
        occupied.extend(start_syms);
    }

    (protected, occupied)
}

fn apply_rename_sorts(
    def: &Definition,
    start: Option<&Pattern>,
    seed: u64,
) -> Option<TransformedPair> {
    let (protected, mut occupied) = collect_protected_sorts_for_rename(def, start);
    let mut candidates: Vec<String> = Vec::new();
    let mut seen_candidates: HashSet<String> = HashSet::new();

    for module in &def.modules {
        for sentence in &module.sentences {
            if let Sentence::SortDecl { name, .. } = sentence {
                let s = name.as_str();
                if !protected.contains(s)
                    && !is_width_mark_sort_name(s)
                    && seen_candidates.insert(s.to_owned())
                {
                    candidates.push(s.to_owned());
                }
            }
        }
    }

    if candidates.is_empty() {
        return None;
    }

    let mut rng = SplitMix64::new(seed ^ 0x5047_4E41_0000_0009);
    let tag = rng.next_u32();
    let mut renaming: BTreeMap<String, String> = BTreeMap::new();

    for (idx, orig) in candidates.iter().enumerate() {
        let base = format!("SortKayoRen{tag:08x}S{idx}");
        let fresh = fresh_name(&base, &occupied);
        occupied.insert(fresh.clone());
        renaming.insert(orig.clone(), fresh);
    }

    let mut transformed = def.clone();
    rewrite_definition_sorts(&mut transformed, &renaming);
    let kore_text = transformed.to_kore_string();
    if kore_text == def.to_kore_string() {
        return None;
    }

    let transformed_start_kore = start.map(|pat| {
        let mut next_pat = pat.clone();
        rewrite_pattern_sorts(&mut next_pat, &renaming);
        next_pat.to_kore_string()
    });

    let summary = format!("injectively renamed {} user sort(s)", renaming.len());
    Some(TransformedPair {
        transform: KoreTransform::RenameSorts,
        seed,
        reference_kore_text: None,
        transformed_kore_text: kore_text,
        transformed_start_kore,
        sort_renaming: renaming,
        unused_decl_count: None,
        summary,
    })
}

fn rewrite_definition_sorts(def: &mut Definition, renaming: &BTreeMap<String, String>) {
    rewrite_attributes_sorts(&mut def.attributes, renaming);
    for module in &mut def.modules {
        rewrite_attributes_sorts(&mut module.attributes, renaming);
        for sentence in &mut module.sentences {
            match sentence {
                Sentence::Import { attributes, .. }
                | Sentence::HookedSortDecl { attributes, .. } => {
                    rewrite_attributes_sorts(attributes, renaming);
                }
                Sentence::SortDecl {
                    name, attributes, ..
                } => {
                    if let Some(next) = renaming.get(name.as_str()) {
                        *name = Identifier::new(next.clone());
                    }
                    rewrite_attributes_sorts(attributes, renaming);
                }
                Sentence::SymbolDecl {
                    arg_sorts,
                    result_sort,
                    attributes,
                    ..
                }
                | Sentence::HookedSymbolDecl {
                    arg_sorts,
                    result_sort,
                    attributes,
                    ..
                } => {
                    for s in arg_sorts.iter_mut() {
                        rewrite_sort(s, renaming);
                    }
                    rewrite_sort(result_sort, renaming);
                    rewrite_attributes_sorts(attributes, renaming);
                }
                Sentence::AliasDecl {
                    arg_sorts,
                    result_sort,
                    left,
                    right,
                    attributes,
                    ..
                } => {
                    for s in arg_sorts.iter_mut() {
                        rewrite_sort(s, renaming);
                    }
                    rewrite_sort(result_sort, renaming);
                    rewrite_pattern_sorts(left, renaming);
                    rewrite_pattern_sorts(right, renaming);
                    rewrite_attributes_sorts(attributes, renaming);
                }
                Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                }
                | Sentence::Claim {
                    pattern,
                    attributes,
                    ..
                } => {
                    rewrite_pattern_sorts(pattern, renaming);
                    rewrite_attributes_sorts(attributes, renaming);
                }
            }
        }
    }
}

fn rewrite_attributes_sorts(attributes: &mut Attributes, renaming: &BTreeMap<String, String>) {
    for attr in &mut attributes.0 {
        rewrite_pattern_sorts(attr, renaming);
    }
}

fn rewrite_sort(root: &mut Sort, renaming: &BTreeMap<String, String>) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        if let Sort::Actual { name, args } = node {
            if let Some(next) = renaming.get(name.as_str()) {
                *name = Identifier::new(next.clone());
            }
            for arg in args.iter_mut().rev() {
                stack.push(arg);
            }
        }
    }
}

fn rewrite_pattern_sorts(root: &mut Pattern, renaming: &BTreeMap<String, String>) {
    let mut stack = vec![root];
    let mut children = Vec::new();
    while let Some(node) = stack.pop() {
        match node {
            Pattern::ElementVariable { sort, .. }
            | Pattern::SetVariable { sort, .. }
            | Pattern::DomainValue { sort, .. }
            | Pattern::Top { sort }
            | Pattern::Bottom { sort }
            | Pattern::Not { sort, .. }
            | Pattern::And { sort, .. }
            | Pattern::Or { sort, .. }
            | Pattern::Implies { sort, .. }
            | Pattern::Iff { sort, .. }
            | Pattern::Next { sort, .. }
            | Pattern::Rewrites { sort, .. } => rewrite_sort(sort, renaming),
            Pattern::Application { sort_args, .. }
            | Pattern::LeftAssoc { sort_args, .. }
            | Pattern::RightAssoc { sort_args, .. } => {
                for s in sort_args.iter_mut() {
                    rewrite_sort(s, renaming);
                }
            }
            Pattern::Exists { sort, variable, .. } | Pattern::Forall { sort, variable, .. } => {
                rewrite_sort(sort, renaming);
                rewrite_sort(&mut variable.sort, renaming);
            }
            Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
                rewrite_sort(&mut variable.sort, renaming);
            }
            Pattern::Ceil {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Floor {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Equals {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                ..
            } => {
                rewrite_sort(operand_sort, renaming);
                rewrite_sort(result_sort, renaming);
            }
            Pattern::StringLiteral(_) => {}
        }
        children.clear();
        node.direct_children_mut(&mut children);
        for child in children.drain(..).rev() {
            stack.push(child);
        }
    }
}

// -------------------------------------------------------------------------------------------------
// Transform oracle: digest relations and rulings
// -------------------------------------------------------------------------------------------------

/// Relation between the `kayo-kore` digests of a reference definition and its transformed twin.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DigestRelation {
    /// Definition digests are equal.
    Equal,
    /// Sentence digests are equal in order when axiom and claim variables are compared by position.
    EqualModuloVariableNames,
    /// Each module has the same multiset of sentence digests.
    EqualModuloSentenceOrder,
    /// Each module keeps every reference sentence in order and adds at least one sentence overall.
    AddsSentences,
    /// Definition digests are equal after the sort renaming of the pair is inverted.
    EqualModuloSortNames,
    /// Definition digests differ.
    Different,
}

impl KoreTransform {
    /// Returns the digest relation that every output of this transform must satisfy.
    #[must_use]
    pub const fn digest_relation(self) -> DigestRelation {
        match self {
            Self::Reprint => DigestRelation::Equal,
            Self::AlphaRename => DigestRelation::EqualModuloVariableNames,
            Self::ReorderSentences => DigestRelation::EqualModuloSentenceOrder,
            Self::InsertIrrelevantAxiom | Self::InsertUnusedDeclarations => {
                DigestRelation::AddsSentences
            }
            Self::RenameSorts => DigestRelation::EqualModuloSortNames,
            Self::ReorderAssociativeCommutative
            | Self::CommuteSymmetricPredicates
            | Self::DuplicateOperand
            | Self::AlphaEqualCopy
            | Self::Reassociate
            | Self::InertAttribute => DigestRelation::Different,
        }
    }
}

/// Ruling of a KORE evaluator on one definition and start pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KoreRuling {
    /// Final patterns of the run, compared as a set modulo bound variable names.
    Finals(Vec<Pattern>),
    /// A value of `sort` that the named entry leaves without a spelling.
    Unwritable {
        /// Sort of the value.
        sort: Sort,
        /// Entry that leaves the value without a spelling.
        entry: String,
    },
    /// Ticket of a case that the evaluator does not decide.
    Unsupported(String),
    /// Any other end, compared by text.
    Other(String),
    /// Static or dynamic refusal code.
    Refused(String),
}

impl KoreRuling {
    /// Parses the `Result<Str, Str>` answer of the `eval_kore_source` entrypoint of `kore-in-kayo`.
    ///
    /// # Errors
    /// Returns [`KoreError`] if a final pattern or a sort in the answer is not KORE.
    pub fn from_end(end: Result<&str, &str>) -> Result<Self, KoreError> {
        let text = match end {
            Ok(text) => text,
            Err(code) => return Ok(Self::Refused(code.to_owned())),
        };
        if let Some(finals) = text
            .strip_prefix("finals:[")
            .and_then(|rest| rest.strip_suffix(']'))
        {
            let mut list = parse_pattern(&format!("\\and{{SortFinals{{}}}}({finals})"))?;
            if let Pattern::And { args, .. } = &mut list {
                return Ok(Self::Finals(std::mem::take(args).into_vec()));
            }
        }
        if let Some((sort, entry)) = text
            .strip_prefix("unwritable:")
            .and_then(|rest| rest.split_once(':'))
        {
            return Ok(Self::Unwritable {
                sort: parse_sort(sort)?,
                entry: entry.to_owned(),
            });
        }
        if let Some(ticket) = text.strip_prefix("unsupported:") {
            return Ok(Self::Unsupported(ticket.to_owned()));
        }
        Ok(Self::Other(text.to_owned()))
    }

    /// Returns `true` if both rulings state the same end.
    #[must_use]
    pub fn agrees_with(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Finals(left), Self::Finals(right)) => {
                let digests = |finals: &[Pattern]| -> BTreeSet<ContentDigest> {
                    finals.iter().map(digest_pattern_alpha_invariant).collect()
                };
                digests(left) == digests(right)
            }
            _ => self == other,
        }
    }

    fn rename_sorts(&mut self, renaming: &BTreeMap<String, String>) {
        match self {
            Self::Finals(finals) => {
                for pattern in finals {
                    rewrite_pattern_sorts(pattern, renaming);
                }
            }
            Self::Unwritable { sort, .. } => rewrite_sort(sort, renaming),
            Self::Unsupported(_) | Self::Other(_) | Self::Refused(_) => {}
        }
    }
}

/// Outcome of [`check_pair_rulings`] on a pair without a violation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PairRuling {
    /// Both definitions have this ruling.
    Same(KoreRuling),
    /// The evaluator does not decide at least one definition, so the rulings are not compared.
    Undecided {
        /// Ruling on the reference definition.
        reference: KoreRuling,
        /// Ruling on the transformed definition, with the sort renaming inverted.
        transformed: KoreRuling,
    },
}

/// Violation found by [`check_pair_digests`] or [`check_pair_rulings`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransformViolation {
    /// `kayo-kore` rejects a definition of the pair.
    Kore(KoreError),
    /// The digests do not satisfy the relation declared by the transform.
    Digest {
        /// Transform that produced the pair.
        transform: KoreTransform,
        /// Relation that does not hold.
        expected: DigestRelation,
    },
    /// The evaluator rules differently on the two definitions.
    Ruling {
        /// Transform that produced the pair.
        transform: KoreTransform,
        /// Ruling on the reference definition.
        reference: Box<KoreRuling>,
        /// Ruling on the transformed definition, with the sort renaming inverted.
        transformed: Box<KoreRuling>,
    },
}

impl From<KoreError> for TransformViolation {
    fn from(error: KoreError) -> Self {
        Self::Kore(error)
    }
}

impl fmt::Display for TransformViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Kore(error) => write!(f, "kayo-kore rejects a transformed definition: {error}"),
            Self::Digest {
                transform,
                expected,
            } => write!(f, "`{transform}` violates digest relation {expected:?}"),
            Self::Ruling {
                transform,
                reference,
                transformed,
            } => write!(
                f,
                "`{transform}` changes the ruling from {reference:?} to {transformed:?}"
            ),
        }
    }
}

impl std::error::Error for TransformViolation {}

/// Checks that `pair` validates in `kayo-kore` and satisfies
/// [`KoreTransform::digest_relation`] against its reference definition.
///
/// `source` is the definition text the pair was made from.
/// The reference is `pair.reference_kore_text` when present, and `source` otherwise.
///
/// # Errors
/// Returns [`TransformViolation::Kore`] or [`TransformViolation::Digest`].
pub fn check_pair_digests(source: &str, pair: &TransformedPair) -> Result<(), TransformViolation> {
    let reference = parse_definition(pair.reference_kore_text.as_deref().unwrap_or(source))?;
    let mut transformed = parse_definition(&pair.transformed_kore_text)?;
    validate_definition(&reference)?;
    validate_definition(&transformed)?;

    let expected = pair.transform.digest_relation();
    let holds = match expected {
        DigestRelation::Equal => digest_definition(&reference) == digest_definition(&transformed),
        DigestRelation::Different => {
            digest_definition(&reference) != digest_definition(&transformed)
        }
        DigestRelation::EqualModuloSortNames => {
            rewrite_definition_sorts(&mut transformed, &invert_renaming(&pair.sort_renaming));
            digest_definition(&reference) == digest_definition(&transformed)
        }
        DigestRelation::EqualModuloVariableNames => {
            modules_agree(&reference, &transformed, |left, right| {
                left.iter()
                    .map(digest_sentence_modulo_variable_names)
                    .eq(right.iter().map(digest_sentence_modulo_variable_names))
            })
        }
        DigestRelation::EqualModuloSentenceOrder => {
            modules_agree(&reference, &transformed, |left, right| {
                let sorted = |sentences: &[Sentence]| {
                    let mut digests: Vec<_> = sentences.iter().map(digest_sentence).collect();
                    digests.sort_unstable();
                    digests
                };
                sorted(left) == sorted(right)
            })
        }
        DigestRelation::AddsSentences => {
            let count = |def: &Definition| -> usize {
                def.modules.iter().map(|m| m.sentences.len()).sum()
            };
            count(&transformed) > count(&reference)
                && modules_agree(&reference, &transformed, |left, right| {
                    let mut kept = right.iter().map(digest_sentence);
                    left.iter()
                        .map(digest_sentence)
                        .all(|digest| kept.any(|next| next == digest))
                })
        }
    };
    if holds {
        Ok(())
    } else {
        Err(TransformViolation::Digest {
            transform: pair.transform,
            expected,
        })
    }
}

/// Checks that `rule` gives the same ruling on both definitions of `pair`.
///
/// [`KoreRuling::Unsupported`] makes no claim about a definition, so it never violates the check.
/// It is reported as [`PairRuling::Undecided`].
///
/// `rule` receives a definition text and the start pattern text.
/// The sort renaming of the pair is inverted in the second ruling before the comparison.
///
/// # Errors
/// Returns [`TransformViolation::Ruling`] if the rulings differ, and the errors of `rule`.
pub fn check_pair_rulings(
    source: &str,
    start: &str,
    pair: &TransformedPair,
    mut rule: impl FnMut(&str, &str) -> Result<KoreRuling, KoreError>,
) -> Result<PairRuling, TransformViolation> {
    let reference = rule(pair.reference_kore_text.as_deref().unwrap_or(source), start)?;
    let mut transformed = rule(
        &pair.transformed_kore_text,
        pair.transformed_start_kore.as_deref().unwrap_or(start),
    )?;
    transformed.rename_sorts(&invert_renaming(&pair.sort_renaming));
    let undecided = [&reference, &transformed]
        .iter()
        .any(|ruling| matches!(ruling, KoreRuling::Unsupported(_)));
    if undecided {
        Ok(PairRuling::Undecided {
            reference,
            transformed,
        })
    } else if reference.agrees_with(&transformed) {
        Ok(PairRuling::Same(reference))
    } else {
        Err(TransformViolation::Ruling {
            transform: pair.transform,
            reference: Box::new(reference),
            transformed: Box::new(transformed),
        })
    }
}

fn invert_renaming(renaming: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    renaming
        .iter()
        .map(|(original, renamed)| (renamed.clone(), original.clone()))
        .collect()
}

fn modules_agree(
    reference: &Definition,
    transformed: &Definition,
    sentences_agree: impl Fn(&[Sentence], &[Sentence]) -> bool,
) -> bool {
    reference.attributes == transformed.attributes
        && reference.modules.len() == transformed.modules.len()
        && reference
            .modules
            .iter()
            .zip(&transformed.modules)
            .all(|(left, right)| {
                left.name == right.name
                    && left.attributes == right.attributes
                    && sentences_agree(&left.sentences, &right.sentences)
            })
}

/// Digests `sentence`, comparing the variables of an axiom or claim by position instead of name.
///
/// Free variables are bound in the order of their first free occurrence before the
/// alpha-invariant pattern digest is taken.
/// Every other sentence is digested exactly.
#[must_use]
pub fn digest_sentence_modulo_variable_names(sentence: &Sentence) -> ContentDigest {
    let mut head = sentence.clone();
    let (Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. }) = &mut head else {
        return digest_sentence(sentence);
    };
    let sort = Sort::concrete("SortClosed");
    let mut closed = std::mem::replace(pattern.as_mut(), Pattern::Top { sort: sort.clone() });
    for variable in free_variables_by_occurrence(&closed).into_iter().rev() {
        let (variable, body) = (Box::new(variable), Box::new(closed));
        closed = match variable.kind {
            VariableKind::Element => Pattern::Forall {
                sort: sort.clone(),
                variable,
                body,
            },
            VariableKind::Set => Pattern::Mu { variable, body },
        };
    }
    let mut bytes = digest_sentence(&head).as_bytes().to_vec();
    bytes.extend_from_slice(digest_pattern_alpha_invariant(&closed).as_bytes());
    digest_bytes(&bytes)
}

fn free_variables_by_occurrence(pattern: &Pattern) -> Vec<Variable> {
    enum Step<'a> {
        Enter(&'a Pattern),
        Leave,
    }
    let mut free: Vec<Variable> = Vec::new();
    let mut seen: HashSet<Variable> = HashSet::new();
    let mut bound: Vec<&Variable> = Vec::new();
    let mut work = vec![Step::Enter(pattern)];
    let mut children = Vec::new();
    while let Some(step) = work.pop() {
        let Step::Enter(node) = step else {
            bound.pop();
            continue;
        };
        let occurrence = match node {
            Pattern::ElementVariable { name, sort } => {
                Some(Variable::element(name.clone(), sort.clone()))
            }
            Pattern::SetVariable { name, sort } => Some(Variable::set(name.clone(), sort.clone())),
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => {
                bound.push(variable);
                work.push(Step::Leave);
                None
            }
            _ => None,
        };
        if let Some(variable) = occurrence
            && !bound.contains(&&variable)
            && seen.insert(variable.clone())
        {
            free.push(variable);
        }
        children.clear();
        node.direct_children(&mut children);
        work.extend(children.iter().rev().map(|&child| Step::Enter(child)));
    }
    free
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::{
        DEFAULT_UNUSED_DECL_COUNT, DigestRelation, KoreRuling, KoreTransform, KoreTransformConfig,
        PairRuling, TransformViolation, all_kore_transforms, apply_kore_transform,
        apply_kore_transform_pair, apply_kore_transform_pair_text, apply_kore_transform_pair_with_config,
        apply_kore_transform_text, check_pair_digests, check_pair_rulings, compose_sort_renamings,
        digest_sentence_modulo_variable_names,
    };
    use kayo_kore::{
        Pattern, Sentence, digest_pattern_alpha_invariant, parse_definition, parse_pattern,
        parse_sentence, validate_definition,
    };

    const SAMPLE_SOURCE: &str = r#"
    // Sample definition with formatting and comments
    [source{}("sample")]

    module BASE
      sort SortInt{} []
      sort SortBool{} []
      symbol zero{}() : SortInt{} [functional{}(), constructor{}()]
      symbol one{}() : SortInt{} [functional{}(), constructor{}()]
      symbol two{}() : SortInt{} [functional{}(), constructor{}()]
      symbol add{}(SortInt{}, SortInt{}) : SortInt{} [assoc{}(), comm{}(), functional{}()]
      symbol sub{}(SortInt{}, SortInt{}) : SortInt{} [functional{}()]
      symbol cat{}(SortInt{}, SortInt{}) : SortInt{} [assoc{}()]
    endmodule []

    module MAIN
      import BASE []
      axiom{R}
        \and{R}(
          \equals{SortInt{}, R}(
            add{}(zero{}(), add{}(one{}(), two{}())),
            add{}(sub{}(two{}(), one{}()), zero{}())
          ),
          \or{R}(
            \equals{SortInt{}, R}(X:SortInt{}, cat{}(one{}(), two{}())),
            \exists{R}(
              X:SortInt{},
              \forall{R}(
                Y:SortInt{},
                \equals{SortInt{}, R}(add{}(X:SortInt{}, Y:SortInt{}), Z:SortInt{})
              )
            )
          )
        )
        [label{}("ax1")]
      claim{R}
        \mu{}(
          @S:SortInt{},
          \or{SortInt{}}(
            @S:SortInt{},
            \nu{}(@S:SortInt{}, \and{SortInt{}}(@S:SortInt{}, @Free:SortInt{}))
          )
        )
        [label{}("cl1")]
    endmodule [main{}()]
    "#;

    #[test]
    fn all_transforms_parse_and_validate() {
        let rich_source = r#"
        // Rich sample definition exercising all 12 transforms
        [source{}("sample")]

        module BASE
          sort SortUser{} []
          hooked-sort SortInt{} [hook{}("INT.Int")]
          symbol u0{}() : SortUser{} [functional{}(), constructor{}()]
          symbol u1{}() : SortUser{} [functional{}(), constructor{}()]
          symbol u2{}() : SortUser{} [functional{}(), constructor{}()]
          symbol add{}(SortUser{}, SortUser{}) : SortUser{} [assoc{}(), comm{}(), functional{}()]
        endmodule []

        module MAIN
          import BASE []
          axiom{R}
            \and{R}(
              \equals{SortUser{}, R}(add{}(u0{}(), u1{}()), u2{}()),
              \equals{SortUser{}, R}(u1{}(), u2{}()),
              \exists{R}(
                X:SortUser{},
                \equals{SortUser{}, R}(X:SortUser{}, u0{}())
              )
            )
            [label{}("ax1")]
        endmodule [main{}()]
        "#;

        assert_eq!(all_kore_transforms().len(), 12);
        for &transform in all_kore_transforms() {
            assert_eq!(KoreTransform::parse(transform.as_str()), Some(transform));
            assert_eq!(transform.as_str().parse::<KoreTransform>(), Ok(transform));
            let pair = apply_kore_transform_pair_text(rich_source, None, transform, 42)
                .expect("rich source parses cleanly")
                .expect("rich definition should transform");
            assert_eq!(pair.transform, transform);
            assert_eq!(pair.seed, 42);
            assert!(!pair.summary.is_empty());

            let reparsed = parse_definition(&pair.transformed_kore_text)
                .expect("transformed KORE should parse cleanly");
            validate_definition(&reparsed).expect("transformed KORE should validate cleanly");
            if let Some(ref_text) = &pair.reference_kore_text {
                let ref_parsed =
                    parse_definition(ref_text).expect("reference twin KORE should parse cleanly");
                validate_definition(&ref_parsed)
                    .expect("reference twin KORE should validate cleanly");
                assert_ne!(ref_text, &pair.transformed_kore_text);
            }
        }
        assert_eq!(
            KoreTransform::parse("commute-predicates"),
            Some(KoreTransform::CommuteSymmetricPredicates)
        );
        assert_eq!(
            "commute-predicates".parse::<KoreTransform>(),
            Ok(KoreTransform::CommuteSymmetricPredicates)
        );
        assert_eq!(
            KoreTransform::parse("reorder-ac"),
            Some(KoreTransform::ReorderAssociativeCommutative)
        );
        assert_eq!(KoreTransform::parse("unknown-transform"), None);
        assert!("unknown-transform".parse::<KoreTransform>().is_err());
    }

    #[test]
    fn malformed_start_kore_fails_closed_for_every_transform() {
        for &transform in all_kore_transforms() {
            assert!(
                apply_kore_transform_pair_text(SAMPLE_SOURCE, Some("Lblgo{}(("), transform, 7)
                    .is_err(),
                "{transform:?} must reject a malformed start pattern"
            );
        }
    }

    #[test]
    fn reprint_detects_non_canonical_and_returns_none_for_canonical() {
        let reprinted = apply_kore_transform_text(SAMPLE_SOURCE, KoreTransform::Reprint, 7)
            .expect("source parses")
            .expect("non-canonical source differs from canonical print");
        let second = apply_kore_transform_text(&reprinted.kore_text, KoreTransform::Reprint, 7)
            .expect("canonical parses");
        assert!(second.is_none());

        let def = parse_definition(&reprinted.kore_text).expect("parses");
        let direct = apply_kore_transform(&def, KoreTransform::Reprint, 7)
            .expect("direct Reprint always returns canonical text");
        assert_eq!(direct.kore_text, reprinted.kore_text);
    }

    fn elem_var_name(pat: &Pattern) -> &str {
        match pat {
            Pattern::ElementVariable { name, .. } => name.as_str(),
            _ => panic!("expected element variable"),
        }
    }

    fn eq_pair(pat: &Pattern) -> (&Pattern, &Pattern) {
        match pat {
            Pattern::Equals { left, right, .. } => (left, right),
            _ => panic!("expected equality pattern"),
        }
    }

    #[test]
    fn alpha_rename_preserves_element_scoping_and_avoids_collisions() {
        let source = r"
        []
        module SCOPE
          sort S{} []
          symbol p{}(S{}) : S{} []
          symbol q{}(S{}, S{}) : S{} []
          axiom{R}
            \and{R}(
              \equals{S{}, R}(X:S{}, Y:S{}),
              \exists{R}(
                X:S{},
                \and{R}(
                  \equals{S{}, R}(X:S{}, Y:S{}),
                  \forall{R}(X:S{}, \equals{S{}, R}(X:S{}, Y:S{})),
                  \equals{S{}, R}(X:S{}, p{}(X:S{}))
                )
              ),
              \equals{S{}, R}(X:S{}, q{}(X:S{}, Y:S{}))
            )
            []
          axiom{R}
            \exists{R}(A:S{}, \forall{R}(B:S{}, \equals{S{}, R}(A:S{}, B:S{})))
            []
        endmodule []
        ";
        let orig = parse_definition(source).expect("parses");
        validate_definition(&orig).expect("validates");

        let transformed = apply_kore_transform(&orig, KoreTransform::AlphaRename, 123)
            .expect("alpha rename should apply");
        let next = parse_definition(&transformed.kore_text).expect("reparses");
        validate_definition(&next).expect("validates");

        let Sentence::Axiom { pattern: ax0, .. } = &next.modules[0].sentences[3] else {
            panic!("expected first axiom");
        };
        let Pattern::And { args: top_args, .. } = ax0.as_ref() else {
            panic!("expected top conjunction");
        };
        let (outer_first, outer_other) = eq_pair(&top_args[0]);
        let Pattern::Exists { variable: exists_var, body: exists_body, .. } = &top_args[1] else {
            panic!("expected exists");
        };
        let Pattern::And { args: inner_args, .. } = exists_body.as_ref() else {
            panic!("expected inner conjunction");
        };
        let (bound_ref_one, inner_other_one) = eq_pair(&inner_args[0]);
        let Pattern::Forall { variable: forall_var, body: forall_body, .. } = &inner_args[1] else {
            panic!("expected forall");
        };
        let (forall_bound_ref, inner_other_two) = eq_pair(forall_body);
        let (bound_ref_two, _) = eq_pair(&inner_args[2]);
        let (trailing_first, _) = eq_pair(&top_args[2]);

        let free_first = elem_var_name(outer_first);
        let free_other = elem_var_name(outer_other);
        let exists_name = exists_var.name.as_str();
        let forall_name = forall_var.name.as_str();

        assert_ne!(free_first, "X");
        assert_ne!(free_other, "Y");
        assert_ne!(free_first, exists_name);
        assert_ne!(free_first, forall_name);
        assert_ne!(exists_name, forall_name);
        assert_eq!(elem_var_name(trailing_first), free_first);
        assert_eq!(elem_var_name(bound_ref_one), exists_name);
        assert_eq!(elem_var_name(bound_ref_two), exists_name);
        assert_eq!(elem_var_name(forall_bound_ref), forall_name);
        assert_eq!(elem_var_name(inner_other_one), free_other);
        assert_eq!(elem_var_name(inner_other_two), free_other);
    }

    #[test]
    fn alpha_rename_preserves_closed_alpha_digest_and_repeats_without_collision() {
        let source = r"
        []
        module CLOSED
          sort S{} []
          axiom{R} \exists{R}(A:S{}, \forall{R}(B:S{}, \equals{S{}, R}(A:S{}, B:S{}))) []
        endmodule []
        ";
        let orig = parse_definition(source).expect("parses");
        let first = apply_kore_transform(&orig, KoreTransform::AlphaRename, 123)
            .expect("first alpha rename applies");
        let next = parse_definition(&first.kore_text).expect("reparses");
        validate_definition(&next).expect("validates");

        let Sentence::Axiom { pattern: orig_closed, .. } = &orig.modules[0].sentences[1] else {
            panic!("expected closed axiom");
        };
        let Sentence::Axiom { pattern: next_closed, .. } = &next.modules[0].sentences[1] else {
            panic!("expected renamed closed axiom");
        };
        assert_ne!(orig_closed, next_closed);
        assert_eq!(
            digest_pattern_alpha_invariant(orig_closed),
            digest_pattern_alpha_invariant(next_closed)
        );

        let second = apply_kore_transform(&next, KoreTransform::AlphaRename, 123)
            .expect("second alpha rename with same seed avoids existing generated names");
        let second_def = parse_definition(&second.kore_text).expect("reparses");
        validate_definition(&second_def).expect("validates");
        assert_ne!(second.kore_text, first.kore_text);
    }

    #[test]
    fn alpha_rename_preserves_set_variable_scoping() {
        let source = r"
        []
        module SETSCOPE
          sort S{} []
          axiom{}
            \mu{}(
              @S:S{},
              \and{S{}}(
                @S:S{},
                \nu{}(@S:S{}, \and{S{}}(@S:S{}, @Outer:S{})),
                @Outer:S{}
              )
            )
            []
        endmodule []
        ";
        let orig = parse_definition(source).expect("parses");
        validate_definition(&orig).expect("validates");

        let transformed = apply_kore_transform(&orig, KoreTransform::AlphaRename, 321)
            .expect("alpha rename should apply");
        let next = parse_definition(&transformed.kore_text).expect("reparses");
        validate_definition(&next).expect("validates");

        let Sentence::Axiom {
            pattern: set_ax, ..
        } = &next.modules[0].sentences[1]
        else {
            panic!("expected axiom");
        };
        let Pattern::Mu {
            variable: mu_var,
            body: mu_body,
        } = set_ax.as_ref()
        else {
            panic!("expected mu");
        };
        assert!(mu_var.name.as_str().starts_with('@'));
        assert_ne!(mu_var.name.as_str(), "@S");

        let Pattern::And { args: mu_args, .. } = mu_body.as_ref() else {
            panic!("expected mu body conjunction");
        };
        let Pattern::SetVariable { name: mu_ref, .. } = &mu_args[0] else {
            panic!("expected set variable");
        };
        assert_eq!(mu_ref, &mu_var.name);

        let Pattern::Nu {
            variable: nu_var,
            body: nu_body,
        } = &mu_args[1]
        else {
            panic!("expected nu");
        };
        assert!(nu_var.name.as_str().starts_with('@'));
        assert_ne!(nu_var.name, mu_var.name);

        let Pattern::And { args: nu_args, .. } = nu_body.as_ref() else {
            panic!("expected nu body conjunction");
        };
        let Pattern::SetVariable { name: nu_ref, .. } = &nu_args[0] else {
            panic!("expected inner set variable");
        };
        let Pattern::SetVariable {
            name: free_set_in_nu,
            ..
        } = &nu_args[1]
        else {
            panic!("expected free set variable");
        };
        let Pattern::SetVariable {
            name: free_set_outer,
            ..
        } = &mu_args[2]
        else {
            panic!("expected outer free set variable");
        };
        assert_eq!(nu_ref, &nu_var.name);
        assert_eq!(free_set_in_nu, free_set_outer);
        assert_ne!(free_set_outer.as_str(), "@Outer");
    }

    #[test]
    fn alpha_rename_returns_none_when_no_variables_present() {
        let source = "[] module M sort S{} [] symbol a{}() : S{} [] axiom{} a{}() [] endmodule []";
        let def = parse_definition(source).expect("parses");
        assert!(apply_kore_transform(&def, KoreTransform::AlphaRename, 0).is_none());
    }

    #[test]
    fn reorder_ac_rewrites_ac_symbols_and_connectives_but_not_non_commutative() {
        let source = r"
        []
        module AC
          sort S{} []
          symbol a{}() : S{} []
          symbol b{}() : S{} []
          symbol c{}() : S{} []
          symbol add{}(S{}, S{}) : S{} [assoc{}(), comm{}()]
          symbol sub{}(S{}, S{}) : S{} []
          symbol assocOnly{}(S{}, S{}) : S{} [assoc{}()]
          symbol commOnly{}(S{}, S{}) : S{} [comm{}()]
          axiom{} add{}(a{}(), b{}()) []
          axiom{} sub{}(a{}(), b{}()) []
          axiom{} assocOnly{}(a{}(), b{}()) []
          axiom{} commOnly{}(a{}(), b{}()) []
          axiom{} \and{S{}}(a{}(), b{}()) []
          axiom{} \or{S{}}(a{}(), \or{S{}}(b{}(), c{}())) []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_sum_reordered = false;
        let mut saw_conj_reordered = false;
        let mut saw_disj_reordered = false;

        for seed in 0..16_u64 {
            let transformed =
                apply_kore_transform(&def, KoreTransform::ReorderAssociativeCommutative, seed)
                    .expect("AC transform should always change at least one site");
            let next = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&next).expect("validates");

            let sentences = &next.modules[0].sentences;
            assert_eq!(sentences[9].to_kore_string(), "axiom{} sub{}(a{}(), b{}()) []");
            assert_eq!(
                sentences[10].to_kore_string(),
                "axiom{} assocOnly{}(a{}(), b{}()) []"
            );
            assert_eq!(
                sentences[11].to_kore_string(),
                "axiom{} commOnly{}(a{}(), b{}()) []"
            );

            if sentences[8].to_kore_string() == "axiom{} add{}(b{}(), a{}()) []" {
                saw_sum_reordered = true;
            }
            if sentences[12].to_kore_string() == "axiom{} \\and{S{}}(b{}(), a{}()) []" {
                saw_conj_reordered = true;
            }
            if sentences[13].to_kore_string() != def.modules[0].sentences[13].to_kore_string() {
                saw_disj_reordered = true;
            }
        }

        assert!(saw_sum_reordered, "expected AC symbol `add` to be reordered");
        assert!(saw_conj_reordered, "expected `\\and` to be reordered");
        assert!(saw_disj_reordered, "expected `\\or` chain to be reordered");
    }

    #[test]
    fn reorder_ac_reassociates_ac_chains_and_left_assoc_sugar() {
        let source = r"
        []
        module CHAIN
          sort S{} []
          symbol a{}() : S{} []
          symbol b{}() : S{} []
          symbol c{}() : S{} []
          symbol add{}(S{}, S{}) : S{} [assoc{}(), comm{}()]
          axiom{} add{}(a{}(), add{}(b{}(), c{}())) []
          axiom{} \left-assoc{}(add{}(a{}(), b{}(), c{}())) []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_left_reassoc = false;
        let mut saw_right_assoc_sugar = false;
        for seed in 0..24_u64 {
            let transformed =
                apply_kore_transform(&def, KoreTransform::ReorderAssociativeCommutative, seed)
                    .expect("chain should reorder");
            let next = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&next).expect("validates");

            let ax0 = next.modules[0].sentences[5].to_kore_string();
            if ax0.contains("add{}(add{}") {
                saw_left_reassoc = true;
            }
            let ax1 = next.modules[0].sentences[6].to_kore_string();
            if ax1.contains("\\right-assoc{}") {
                saw_right_assoc_sugar = true;
            }
        }

        assert!(saw_left_reassoc, "expected right-nested chain to reassociate left");
        assert!(saw_right_assoc_sugar, "expected \\left-assoc to flip to \\right-assoc");
    }

    #[test]
    fn reorder_ac_returns_none_when_only_non_commutative_symbols_exist() {
        let source = r"
        []
        module NOAC
          sort S{} []
          symbol a{}() : S{} []
          symbol b{}() : S{} []
          symbol sub{}(S{}, S{}) : S{} []
          axiom{} sub{}(a{}(), b{}()) []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        assert!(
            apply_kore_transform(&def, KoreTransform::ReorderAssociativeCommutative, 1).is_none()
        );
    }

    #[test]
    fn reorder_sentences_preserves_multiset_and_imports_while_changing_order() {
        let def = parse_definition(SAMPLE_SOURCE).expect("parses");
        let transformed = apply_kore_transform(&def, KoreTransform::ReorderSentences, 99)
            .expect("reorder sentences should apply");
        let next = parse_definition(&transformed.kore_text).expect("reparses");
        validate_definition(&next).expect("validates");

        assert_ne!(def.modules, next.modules);
        for (orig_mod, next_mod) in def.modules.iter().zip(&next.modules) {
            assert_eq!(orig_mod.name, next_mod.name);
            assert_eq!(orig_mod.attributes, next_mod.attributes);
            assert_eq!(orig_mod.sentences.len(), next_mod.sentences.len());

            // Imports stay at their original leading positions.
            for (idx, sentence) in orig_mod.sentences.iter().enumerate() {
                if matches!(sentence, Sentence::Import { .. }) {
                    assert_eq!(&next_mod.sentences[idx], sentence);
                }
            }

            let mut orig_counts: BTreeMap<String, usize> = BTreeMap::new();
            for sentence in &orig_mod.sentences {
                *orig_counts.entry(sentence.to_kore_string()).or_insert(0) += 1;
            }
            let mut next_counts: BTreeMap<String, usize> = BTreeMap::new();
            for sentence in &next_mod.sentences {
                *next_counts.entry(sentence.to_kore_string()).or_insert(0) += 1;
            }
            assert_eq!(orig_counts, next_counts);
        }
    }

    #[test]
    fn reorder_sentences_returns_none_when_fewer_than_two_reorderable() {
        let source = r"
        []
        module A
          sort S{} []
        endmodule []
        module B
          import A []
          symbol f{}() : S{} []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");
        assert!(apply_kore_transform(&def, KoreTransform::ReorderSentences, 0).is_none());
    }

    #[test]
    fn insert_irrelevant_axiom_avoids_existing_sort_and_symbol_collisions() {
        let source = r"
        []
        module COLLIDE
          sort SortKayoUnused42{} []
          symbol LblKayoUnused42{}() : SortKayoUnused42{} [functional{}(), constructor{}()]
        endmodule [main{}()]
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let transformed = apply_kore_transform(&def, KoreTransform::InsertIrrelevantAxiom, 42)
            .expect("insert irrelevant axiom should apply");
        assert!(transformed.kore_text.contains("SortKayoUnused42N1"));
        assert!(transformed.kore_text.contains("LblKayoUnused42N1"));

        let reparsed = parse_definition(&transformed.kore_text).expect("reparses");
        validate_definition(&reparsed).expect("validates without duplicate sort/symbol error");
        assert_eq!(reparsed.modules[0].sentences.len(), 5);
    }

    #[test]
    fn commute_symmetric_predicates_flips_equals_and_in_nested_in_connectives() {
        let source = r"
        []
        module SYM
          sort S{} []
          symbol a{}() : S{} []
          symbol b{}() : S{} []
          symbol c{}() : S{} []
          axiom{R}
            \implies{R}(
              \and{R}(
                \equals{S{}, R}(a{}(), b{}()),
                \in{S{}, R}(X:S{}, b{}())
              ),
              \or{R}(
                \equals{S{}, R}(b{}(), c{}()),
                \in{S{}, R}(a{}(), c{}())
              )
            )
            []
          claim{R}
            \in{S{}, R}(c{}(), a{}())
            []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_equals_flipped = false;
        let mut saw_in_axiom_flipped = false;
        let mut saw_in_claim_flipped = false;

        for seed in 0..32_u64 {
            let transformed =
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .expect("symmetric predicate commutation should apply");
            assert_eq!(
                transformed.transform,
                KoreTransform::CommuteSymmetricPredicates
            );
            assert_eq!(
                transformed.transform.as_str(),
                "commute-symmetric-predicates"
            );
            let next = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&next).expect("validates");

            let ax_text = next.modules[0].sentences[4].to_kore_string();
            let cl_text = next.modules[0].sentences[5].to_kore_string();
            if ax_text.contains(r"\equals{S{}, R}(b{}(), a{}())")
                || ax_text.contains(r"\equals{S{}, R}(c{}(), b{}())")
            {
                saw_equals_flipped = true;
            }
            if ax_text.contains(r"\in{S{}, R}(b{}(), X:S{})")
                || ax_text.contains(r"\in{S{}, R}(c{}(), a{}())")
            {
                saw_in_axiom_flipped = true;
            }
            if cl_text == r"claim{R} \in{S{}, R}(a{}(), c{}()) []" {
                saw_in_claim_flipped = true;
            }
        }

        assert!(saw_equals_flipped, "expected nested \\equals to commute");
        assert!(saw_in_axiom_flipped, "expected nested \\in in axiom to commute");
        assert!(saw_in_claim_flipped, "expected \\in in claim to commute");
    }

    #[test]
    fn commute_symmetric_predicates_skips_identical_operands() {
        let source = r"
        []
        module IDENTICAL
          sort S{} []
          symbol a{}() : S{} []
          axiom{R} \and{R}(\equals{S{}, R}(a{}(), a{}()), \in{S{}, R}(X:S{}, X:S{})) []
          claim{R} \equals{S{}, R}(a{}(), a{}()) []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        for seed in 0..16_u64 {
            assert!(
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .is_none(),
                "identical operand pairs must not produce a transform for seed {seed}"
            );
        }
    }

    #[test]
    fn commute_symmetric_predicates_is_deterministic_and_seed_sensitive() {
        let source = r"
        []
        module DET
          sort S{} []
          symbol a{}() : S{} []
          symbol b{}() : S{} []
          symbol c{}() : S{} []
          symbol d{}() : S{} []
          axiom{R}
            \and{R}(
              \equals{S{}, R}(a{}(), b{}()),
              \equals{S{}, R}(b{}(), c{}()),
              \in{S{}, R}(c{}(), d{}()),
              \in{S{}, R}(a{}(), d{}())
            )
            []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut distinct = std::collections::BTreeSet::new();
        for seed in 0..16_u64 {
            let first =
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .expect("transforms");
            let second =
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .expect("transforms deterministically");
            assert_eq!(first, second);
            distinct.insert(first.kore_text);
        }
        assert!(
            distinct.len() >= 2,
            "expected different seeds to yield multiple commuted variants"
        );
    }

    #[test]
    fn commute_preserves_equation_conclusions_with_ordering_siblings() {
        let source = r#"
        []
        module T12-ORDERED
          sort S{} []
          symbol a{}() : S{} [constructor{}(), functional{}()]
          symbol b{}() : S{} [constructor{}(), functional{}()]
          symbol f{}(S{}) : S{} [function{}()]
          symbol g{}(S{}) : S{} [function{}()]
          symbol h{}(S{}, S{}) : S{} [function{}()]
          symbol k{}(S{}, S{}) : S{} [function{}()]
          // f: priority 40 vs unmarked 50, with commutable premise predicates
          axiom{R} \implies{R}(\and{R}(\equals{S{}, R}(X:S{}, a{}()), \in{S{}, R}(X:S{}, a{}())), \equals{S{}, R}(f{}(X:S{}), a{}())) [priority{}("40")]
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(X:S{}), b{}())) []
          // g: unmarked 50 vs owise 200
          axiom{R} \implies{R}(\equals{S{}, R}(X:S{}, a{}()), \equals{S{}, R}(g{}(X:S{}), a{}())) []
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(g{}(X:S{}), b{}())) [owise{}()]
          // h/k: two-function-head c1995 shape (h has priority 40 sibling)
          axiom{R} \implies{R}(\in{S{}, R}(X0:S{}, a{}()), \equals{S{}, R}(h{}(X0:S{}, X1:S{}), X1:S{})) [priority{}("40")]
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(h{}(X0:S{}, X1:S{}), k{}(X0:S{}, X0:S{}))) []
          // symmetric RHS check: k has no ordering sibling of its own, but RHS applies h which has priority 40
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(k{}(X0:S{}, X1:S{}), h{}(X0:S{}, X1:S{}))) []
          // bare equality of f is NOT a t12 equation axiom and MAY be commuted
          axiom{R} \equals{S{}, R}(f{}(b{}()), b{}()) []
        endmodule []
        "#;
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_premise_equals_flipped = false;
        let mut saw_premise_in_flipped = false;
        let mut saw_bare_equals_flipped = false;

        for seed in 0..32_u64 {
            let transformed =
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .expect("premise and bare equalities remain commutable");
            let next = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&next).expect("validates");

            let sents = &next.modules[0].sentences;
            // All 7 ordered equation axioms must preserve their conclusion \equals orientation.
            for (idx, sent) in sents.iter().enumerate().take(14).skip(7) {
                let Sentence::Axiom { pattern, .. } = sent else {
                    panic!("expected axiom at {idx}");
                };
                let Pattern::Implies { right, .. } = pattern.as_ref() else {
                    panic!("expected implies at {idx}");
                };
                let Pattern::Equals { left, .. } = right.as_ref() else {
                    panic!("expected equals conclusion at {idx}");
                };
                let expected_head = match idx {
                    7 | 8 => "f",
                    9 | 10 => "g",
                    11 | 12 => "h",
                    13 => "k",
                    _ => unreachable!(),
                };
                assert!(
                    matches!(left.as_ref(), Pattern::Application { symbol, .. } if symbol.as_str() == expected_head),
                    "seed {seed} flipped protected equation conclusion at sentence {idx}: {}",
                    sent.to_kore_string()
                );
            }

            let ax_f40 = sents[7].to_kore_string();
            if ax_f40.contains(r"\equals{S{}, R}(a{}(), X:S{})") {
                saw_premise_equals_flipped = true;
            }
            if ax_f40.contains(r"\in{S{}, R}(a{}(), X:S{})") {
                saw_premise_in_flipped = true;
            }
            if sents[14].to_kore_string() == r"axiom{R} \equals{S{}, R}(b{}(), f{}(b{}())) []" {
                saw_bare_equals_flipped = true;
            }
        }

        assert!(saw_premise_equals_flipped, "expected premise \\equals to commute");
        assert!(saw_premise_in_flipped, "expected premise \\in to commute");
        assert!(saw_bare_equals_flipped, "expected bare equality to commute");
    }

    #[test]
    fn commute_returns_none_when_only_protected_conclusions_exist() {
        let source = r#"
        []
        module ONLY-ORDERED
          sort S{} []
          symbol a{}() : S{} []
          symbol b{}() : S{} []
          symbol f{}(S{}) : S{} [function{}()]
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(a{}()), a{}())) [priority{}("40")]
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(b{}()), b{}())) []
        endmodule []
        "#;
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        for seed in 0..16_u64 {
            assert!(
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .is_none(),
                "must not flip protected conclusions even on fallback pass (seed {seed})"
            );
        }
    }

    #[test]
    fn commute_still_flips_equal_priority_equations_overloads_ctor_eqs_and_simplifications() {
        let source = r#"
        []
        module STILL-COMMUTABLE
          sort S{} []
          sort T{} []
          symbol inj{From, To}(From) : To [sortInjection{}()]
          symbol a{}() : S{} [constructor{}(), functional{}()]
          symbol b{}() : S{} [constructor{}(), functional{}()]
          symbol c{}(S{}, S{}) : S{} [idem{}()]
          symbol g{}(T{}) : T{} [constructor{}(), functional{}()]
          symbol p{}(S{}) : T{} [constructor{}(), functional{}()]
          symbol f{}(S{}) : S{} [function{}()]
          symbol solo{}(S{}) : S{} [function{}()]
          // Two same-priority (50) equations of f (c9110/c9111 shape)
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(a{}()), b{}())) []
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(b{}()), a{}())) []
          // Single equation of solo with a priority-40 simplification claim beside it (simplification is not a competitor)
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(solo{}(a{}()), b{}())) []
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(solo{}(b{}()), a{}())) [simplification{}(), priority{}("40")]
          // Overload axiom (INV-B shape)
          axiom{R} \equals{T{}, R}(g{}(inj{S{}, T{}}(X:S{})), p{}(X:S{})) [symbol-overload{}(g{}(), p{}())]
          // Constructor equation (INV-C shape)
          axiom{R} \equals{S{}, R}(c{}(a{}(), a{}()), b{}()) []
        endmodule []
        "#;
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut flipped = [false; 6];
        for seed in 0..48_u64 {
            let transformed =
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .expect("unprotected predicates should commute");
            let next = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&next).expect("validates");

            for (offset, flag) in flipped.iter_mut().enumerate() {
                let idx = 10 + offset;
                if next.modules[0].sentences[idx] != def.modules[0].sentences[idx] {
                    *flag = true;
                }
            }
        }

        assert!(flipped[0], "expected first same-priority equation of f to commute");
        assert!(flipped[1], "expected second same-priority equation of f to commute");
        assert!(flipped[2], "expected solo equation beside simplification to commute");
        assert!(flipped[3], "expected simplification axiom to commute");
        assert!(flipped[4], "expected overload axiom to commute");
        assert!(flipped[5], "expected constructor equation to commute");
    }

    #[test]
    fn commute_priority_parsing_handles_canonical_equal_and_open_marks() {
        let source = r#"
        []
        module PRIO-MARKS
          sort S{} []
          symbol a{}() : S{} []
          symbol b{}() : S{} []
          symbol eqsame{}(S{}) : S{} [function{}()]
          symbol eqopen{}(S{}) : S{} [function{}()]
          // Same canonical priority 50 ("+050" == unmarked 50) -> NOT ordering siblings
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(eqsame{}(a{}()), b{}())) [priority{}("+050")]
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(eqsame{}(b{}()), a{}())) []
          // Open priority (priority 40 beside owise 200) + unmarked sibling -> protected
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(eqopen{}(a{}()), b{}())) [priority{}("40"), owise{}()]
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(eqopen{}(b{}()), a{}())) []
        endmodule []
        "#;
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_same_flipped = [false; 2];
        for seed in 0..32_u64 {
            let transformed =
                apply_kore_transform(&def, KoreTransform::CommuteSymmetricPredicates, seed)
                    .expect("eqsame equations should still commute");
            let next = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&next).expect("validates");

            let sents = &next.modules[0].sentences;
            if sents[5] != def.modules[0].sentences[5] {
                saw_same_flipped[0] = true;
            }
            if sents[6] != def.modules[0].sentences[6] {
                saw_same_flipped[1] = true;
            }
            assert_eq!(sents[7], def.modules[0].sentences[7], "open-priority eq must not flip");
            assert_eq!(sents[8], def.modules[0].sentences[8], "sibling of open-priority eq must not flip");
        }
        assert!(saw_same_flipped[0] && saw_same_flipped[1]);
    }

    #[test]
    fn insert_irrelevant_axiom_skips_new_sort_beside_sort_variable_schema() {
        let source = r"
        []
        module SCHEMA
          sort S{} []
          sort A{} []
          symbol inj{U, V}(U) : V [sortInjection{}(), functional{}()]
          symbol a{}() : A{} [functional{}()]
          symbol go{}() : S{} [constructor{}(), functional{}()]
          symbol box{}(A{}) : S{} [constructor{}(), functional{}()]
          axiom{D} \rewrites{S{}}(go{}(), box{}(inj{D, A{}}(inj{A{}, D}(a{}())))) []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let t0 = apply_kore_transform(&def, KoreTransform::InsertIrrelevantAxiom, 0)
            .expect("should insert tautology without adding a sort");
        let t1 = apply_kore_transform(&def, KoreTransform::InsertIrrelevantAxiom, 1)
            .expect("should insert distinct tautology for seed 1");
        assert_ne!(t0.kore_text, t1.kore_text);

        let reparsed = parse_definition(&t0.kore_text).expect("reparses");
        validate_definition(&reparsed).expect("validates");

        let orig_sort_count = def.modules[0]
            .sentences
            .iter()
            .filter(|s| matches!(s, Sentence::SortDecl { .. } | Sentence::HookedSortDecl { .. }))
            .count();
        let next_sort_count = reparsed.modules[0]
            .sentences
            .iter()
            .filter(|s| matches!(s, Sentence::SortDecl { .. } | Sentence::HookedSortDecl { .. }))
            .count();
        assert_eq!(orig_sort_count, next_sort_count, "must not insert a new sort beside schema");
        assert_eq!(
            reparsed.modules[0].sentences.len(),
            def.modules[0].sentences.len() + 1,
            "should insert only a tautological axiom"
        );
        assert!(
            matches!(
                reparsed.modules[0].sentences.last(),
                Some(Sentence::Axiom { pattern, .. }) if matches!(pattern.as_ref(), Pattern::Top { .. })
            ),
            "inserted sentence should be a \\top tautology"
        );
    }

    #[test]
    fn insert_irrelevant_axiom_still_inserts_sort_with_predicate_result_or_simplification_sort_vars() {
        let source = r"
        []
        module PRED-ONLY
          sort S{} []
          symbol inj{U, V}(U) : V [sortInjection{}(), functional{}()]
          symbol a{}() : S{} [constructor{}(), functional{}()]
          // Pure predicate result sort variable R
          axiom{R} \exists{R}(Val:S{}, \equals{S{}, R}(Val:S{}, a{}())) [functional{}()]
          // Standard kompile simplification claim with sort parameters (not a theory sentence)
          axiom{S1, S2, S3, R} \equals{S3, R}(inj{S2, S3}(inj{S1, S2}(T:S1)), inj{S1, S3}(T:S1)) [simplification{}()]
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let transformed = apply_kore_transform(&def, KoreTransform::InsertIrrelevantAxiom, 7)
            .expect("should insert fresh sort, symbol, and tautology");
        assert!(transformed.kore_text.contains("SortKayoUnused7"));
        assert!(transformed.kore_text.contains("LblKayoUnused7"));

        let reparsed = parse_definition(&transformed.kore_text).expect("reparses");
        validate_definition(&reparsed).expect("validates");
        assert_eq!(
            reparsed.modules[0].sentences.len(),
            def.modules[0].sentences.len() + 3
        );
    }

    #[test]
    fn insert_irrelevant_axiom_skips_new_sort_for_operand_or_attribute_sort_vars() {
        let operand_source = r#"
        []
        module OP-SCHEMA
          sort S{} []
          axiom{Z} \equals{Z, Z}(\dv{Z}("1"), \dv{Z}("2")) []
        endmodule []
        "#;
        let attr_source = r"
        []
        module ATTR-SCHEMA
          sort S{} []
          axiom{X} \top{X}() [subsort{X, S{}}()]
        endmodule []
        ";

        for source in [operand_source, attr_source] {
            let def = parse_definition(source).expect("parses");
            validate_definition(&def).expect("validates");
            let transformed = apply_kore_transform(&def, KoreTransform::InsertIrrelevantAxiom, 0)
                .expect("should insert tautology");
            assert!(!transformed.kore_text.contains("SortKayoUnused"));
            let reparsed = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&reparsed).expect("validates");
        }
    }

    #[test]
    fn transforms_are_deterministic_for_identical_inputs() {
        for &transform in all_kore_transforms() {
            for seed in [0_u64, 1, 42, u64::MAX] {
                let first = apply_kore_transform_text(SAMPLE_SOURCE, transform, seed)
                    .expect("first run parses");
                let second = apply_kore_transform_text(SAMPLE_SOURCE, transform, seed)
                    .expect("second run parses");
                assert_eq!(
                    first, second,
                    "determinism mismatch for {transform} with seed {seed}"
                );
            }
        }
    }

    #[test]
    fn duplicate_operand_produces_idempotent_and_or_and_repeated_operands_preserving_t02_t12() {
        let source = r#"
        []
        module DUP
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}(), functional{}()]
          symbol b{}() : SortS{} [constructor{}(), functional{}()]
          symbol f{}(SortS{}) : SortS{} [function{}()]
          axiom{} \rewrites{SortS{}}(\and{SortS{}}(a{}(), \top{SortS{}}()), b{}()) []
          axiom{R} \implies{R}(\and{R}(\equals{SortS{}, R}(X:SortS{}, a{}()), \top{R}()), \equals{SortS{}, R}(f{}(X:SortS{}), b{}())) [priority{}("40")]
          axiom{R} \or{R}(\equals{SortS{}, R}(a{}(), b{}()), \equals{SortS{}, R}(b{}(), a{}())) []
        endmodule []
        "#;
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_repeated_and = false;
        let mut saw_wrapped_and = false;
        let mut saw_wrapped_or = false;

        for seed in 0..32_u64 {
            let transformed = apply_kore_transform(&def, KoreTransform::DuplicateOperand, seed)
                .expect("duplicate-operand applies");
            let reparsed = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&reparsed).expect("validates");

            let sents = &reparsed.modules[0].sentences;
            assert!(
                matches!(&sents[4], Sentence::Axiom { pattern, .. } if matches!(pattern.as_ref(), Pattern::Rewrites { .. })),
                "rewrite axiom must preserve top-level \\rewrites"
            );
            assert!(
                matches!(
                    &sents[5],
                    Sentence::Axiom { pattern, .. }
                        if matches!(
                            pattern.as_ref(),
                            Pattern::Implies { right, .. }
                                if matches!(
                                    right.as_ref(),
                                    Pattern::Equals { left, .. }
                                        if matches!(left.as_ref(), Pattern::Application { symbol, .. } if symbol.as_str() == "f")
                                )
                        )
                ),
                "t12 equation must preserve \\implies(_, \\equals(f(..), _)) outer form"
            );

            let rw_str = sents[4].to_kore_string();
            let eq_str = sents[5].to_kore_string();
            let or_str = sents[6].to_kore_string();
            if eq_str.contains(r"\equals{SortS{}, R}(X:SortS{}, a{}()), \equals{SortS{}, R}(X:SortS{}, a{}())")
                || eq_str.contains(r"\top{R}(), \top{R}()")
            {
                saw_repeated_and = true;
            }
            if rw_str.contains(r"\and{SortS{}}(a{}(), a{}())")
                || eq_str.contains(r"\and{R}(\and{R}(")
                || or_str.contains(r"\and{R}(")
            {
                saw_wrapped_and = true;
            }
            if rw_str.contains(r"\or{SortS{}}(")
                || eq_str.contains(r"\or{R}(")
                || or_str.contains(r"\or{R}(\or{R}(")
            {
                saw_wrapped_or = true;
            }
        }

        assert!(saw_repeated_and, "expected repeated operand in \\and list");
        assert!(saw_wrapped_and, "expected \\and(phi, phi) wrapping");
        assert!(saw_wrapped_or, "expected \\or(phi, phi) wrapping");

        let no_axioms = parse_definition("[] module M sort SortS{} [] endmodule []").expect("parses");
        assert!(apply_kore_transform(&no_axioms, KoreTransform::DuplicateOperand, 0).is_none());
    }

    #[test]
    fn alpha_equal_copy_renames_bound_vars_only_and_preserves_free_vars() {
        let source = r"
        []
        module ALPHACOPY
          sort SortS{} []
          symbol p{}(SortS{}, SortS{}) : SortS{} []
          axiom{R}
            \implies{R}(
              \exists{R}(X:SortS{}, \equals{SortS{}, R}(p{}(X:SortS{}, FreeY:SortS{}), FreeY:SortS{})),
              \top{R}()
            )
            []
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        for seed in 0..16_u64 {
            let transformed = apply_kore_transform(&def, KoreTransform::AlphaEqualCopy, seed)
                .expect("alpha-equal-copy applies");
            let reparsed = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&reparsed).expect("validates");

            let Sentence::Axiom { pattern, .. } = &reparsed.modules[0].sentences[2] else {
                panic!("expected axiom");
            };
            let Pattern::Implies { left, .. } = pattern.as_ref() else {
                panic!("expected implies");
            };
            let (first_copy, second_copy) = match left.as_ref() {
                Pattern::And { args, .. } | Pattern::Or { args, .. } if args.len() == 2 => {
                    (&args[0], &args[1])
                }
                other => panic!("expected idempotent pair in premise, got {other:?}"),
            };
            assert_ne!(first_copy, second_copy, "copy must have distinct bound var name");
            assert_eq!(
                digest_pattern_alpha_invariant(first_copy),
                digest_pattern_alpha_invariant(second_copy),
                "copy must be alpha-equivalent to original"
            );
            assert!(
                second_copy.to_kore_string().contains("FreeY:SortS{}"),
                "free variable FreeY must not be renamed in alpha-equal copy: {}",
                second_copy.to_kore_string()
            );
        }

        let no_binders = parse_definition(
            "[] module NB sort SortS{} [] symbol a{}() : SortS{} [] axiom{R} \\equals{SortS{}, R}(X:SortS{}, a{}()) [] endmodule []",
        )
        .expect("parses");
        assert!(apply_kore_transform(&no_binders, KoreTransform::AlphaEqualCopy, 0).is_none());
    }

    #[test]
    fn reassociate_moves_between_flat_left_and_right_nested_preserving_leaf_order() {
        let flat_src = r"
        []
        module REASSOC
          sort SortS{} []
          symbol a{}() : SortS{} []
          symbol b{}() : SortS{} []
          symbol c{}() : SortS{} []
          axiom{} \and{SortS{}}(a{}(), b{}(), c{}()) []
          axiom{} \or{SortS{}}(\or{SortS{}}(a{}(), b{}()), c{}()) []
        endmodule []
        ";
        let def = parse_definition(flat_src).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_left_and = false;
        let mut saw_right_and = false;
        let mut saw_flat_or = false;
        let mut saw_right_or = false;

        for seed in 0..32_u64 {
            let transformed = apply_kore_transform(&def, KoreTransform::Reassociate, seed)
                .expect("reassociate applies");
            let reparsed = parse_definition(&transformed.kore_text).expect("reparses");
            validate_definition(&reparsed).expect("validates");

            let ax_and = reparsed.modules[0].sentences[4].to_kore_string();
            let ax_or = reparsed.modules[0].sentences[5].to_kore_string();

            if ax_and == r"axiom{} \and{SortS{}}(\and{SortS{}}(a{}(), b{}()), c{}()) []" {
                saw_left_and = true;
            } else if ax_and == r"axiom{} \and{SortS{}}(a{}(), \and{SortS{}}(b{}(), c{}())) []" {
                saw_right_and = true;
            } else {
                panic!("unexpected reassociated \\and: {ax_and}");
            }

            if ax_or == r"axiom{} \or{SortS{}}(a{}(), b{}(), c{}()) []" {
                saw_flat_or = true;
            } else if ax_or == r"axiom{} \or{SortS{}}(a{}(), \or{SortS{}}(b{}(), c{}())) []" {
                saw_right_or = true;
            } else {
                panic!("unexpected reassociated \\or: {ax_or}");
            }
        }

        assert!(saw_left_and, "expected flat \\and to become left-nested");
        assert!(saw_right_and, "expected flat \\and to become right-nested");
        assert!(saw_flat_or, "expected left-nested \\or to flatten");
        assert!(saw_right_or, "expected left-nested \\or to become right-nested");

        let binary_only = parse_definition(
            "[] module BIN sort SortS{} [] symbol a{}() : SortS{} [] symbol b{}() : SortS{} [] axiom{} \\and{SortS{}}(a{}(), b{}()) [] endmodule []",
        )
        .expect("parses");
        assert!(apply_kore_transform(&binary_only, KoreTransform::Reassociate, 0).is_none());
    }

    #[test]
    fn inert_attribute_pairs_non_exact_form_against_dropped_twin_and_skips_function() {
        let source = r"
        []
        module INERT
          sort SortS{} [hasDomainValues{}()]
          symbol f{}(SortS{}) : SortS{} [function{}()]
          axiom{R} \top{R}() [symbol-overload{}()]
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let mut saw_hdv = false;
        let mut saw_ovl = false;
        let mut saw_sort_param = false;
        let mut saw_string_arg = false;
        let mut saw_symbol_arg = false;

        for seed in 0..48_u64 {
            let pair = apply_kore_transform_pair(&def, None, KoreTransform::InertAttribute, seed)
                .expect("inert-attribute applies");
            let ref_text = pair
                .reference_kore_text
                .as_ref()
                .expect("inert-attribute must emit dropped reference twin");
            assert_ne!(ref_text, &pair.transformed_kore_text);

            let ref_def = parse_definition(ref_text).expect("dropped twin parses");
            let pert_def = parse_definition(&pair.transformed_kore_text).expect("perturbed parses");
            validate_definition(&ref_def).expect("dropped twin validates");
            validate_definition(&pert_def).expect("perturbed validates");

            // `function` is governed by t811-by-name and must never be dropped or perturbed.
            assert!(ref_text.contains("function{}()"));
            assert!(pair.transformed_kore_text.contains("function{}()"));

            if pair.summary.contains("`hasDomainValues`") {
                saw_hdv = true;
                assert!(!ref_text.contains("hasDomainValues"));
                assert!(pair.transformed_kore_text.contains("hasDomainValues"));
            }
            if pair.summary.contains("`symbol-overload`") {
                saw_ovl = true;
                assert!(!ref_text.contains("symbol-overload"));
                assert!(pair.transformed_kore_text.contains("symbol-overload"));
            }
            if pair.summary.contains("extra-sort-param") {
                saw_sort_param = true;
            }
            if pair.summary.contains("extra-string-arg") {
                saw_string_arg = true;
            }
            if pair.summary.contains("extra-symbol-arg") {
                saw_symbol_arg = true;
            }
        }

        assert!(saw_hdv, "expected hasDomainValues to be perturbed");
        assert!(saw_ovl, "expected symbol-overload to be perturbed");
        assert!(saw_sort_param, "expected extra-sort-param perturbation");
        assert!(saw_string_arg, "expected extra-string-arg perturbation");
        assert!(saw_symbol_arg, "expected extra-symbol-arg perturbation");

        let only_function = parse_definition(
            "[] module FN sort SortS{} [] symbol f{}() : SortS{} [function{}(), location{}(\"x\")] endmodule []",
        )
        .expect("parses");
        assert!(
            apply_kore_transform_pair(&only_function, None, KoreTransform::InertAttribute, 0)
                .is_none(),
            "function and non-semantic attributes must be skipped"
        );
    }

    #[test]
    fn insert_unused_declarations_inserts_n_fresh_pairs_and_skips_schema_definitions() {
        let source = r"
        []
        module BASE
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}(), functional{}()]
        endmodule []
        ";
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");

        let default_pair =
            apply_kore_transform_pair(&def, None, KoreTransform::InsertUnusedDeclarations, 0)
                .expect("default N=64 applies");
        assert_eq!(default_pair.unused_decl_count, Some(DEFAULT_UNUSED_DECL_COUNT));
        let default_def = parse_definition(&default_pair.transformed_kore_text).expect("reparses");
        validate_definition(&default_def).expect("validates");
        assert_eq!(
            default_def.modules[0].sentences.len(),
            def.modules[0].sentences.len() + 2 * DEFAULT_UNUSED_DECL_COUNT
        );

        let custom_cfg = KoreTransformConfig {
            unused_decl_count: 8,
            target_module: Some("BASE".to_owned()),
        };
        let custom_pair = apply_kore_transform_pair_with_config(
            &def,
            None,
            KoreTransform::InsertUnusedDeclarations,
            3,
            &custom_cfg,
        )
        .expect("custom N=8 applies");
        assert_eq!(custom_pair.unused_decl_count, Some(8));
        let custom_def = parse_definition(&custom_pair.transformed_kore_text).expect("reparses");
        validate_definition(&custom_def).expect("validates");
        assert_eq!(
            custom_def.modules[0].sentences.len(),
            def.modules[0].sentences.len() + 16
        );

        let schema_def = parse_definition(
            r"[]
            module SCHEMA
              sort SortS{} []
              symbol inj{U, V}(U) : V [sortInjection{}()]
              symbol a{}() : SortS{} []
              axiom{D} \rewrites{SortS{}}(a{}(), inj{D, SortS{}}(inj{SortS{}, D}(a{}()))) []
            endmodule []",
        )
        .expect("parses");
        assert!(
            apply_kore_transform_pair(&schema_def, None, KoreTransform::InsertUnusedDeclarations, 0)
                .is_none(),
            "must skip inserting sorts beside sort-variable schema"
        );
    }

    #[test]
    fn rename_sorts_renames_user_sorts_in_def_and_start_skipping_hooked_and_library_sorts() {
        let source = r#"
        []
        module RENAME
          hooked-sort SortInt{} [hook{}("INT.Int")]
          sort SortKItem{} []
          sort SortHookAttr{} [hook{}("CUSTOM.Hook")]
          sort SortUserA{} []
          sort SortUserB{} []
          symbol inj{From, To}(From) : To [sortInjection{}()]
          symbol mk{}(SortUserA{}, SortInt{}) : SortUserB{} [constructor{}(), functional{}()]
          axiom{} \top{SortUserB{}}() [subsort{SortUserA{}, SortUserB{}}()]
          axiom{R} \equals{SortUserB{}, R}(mk{}(X:SortUserA{}, \dv{SortInt{}}("1")), mk{}(X:SortUserA{}, \dv{SortInt{}}("1"))) []
        endmodule []
        "#;
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");
        let start =
            parse_pattern(r"inj{SortUserA{}, SortUserB{}}(X:SortUserA{})").expect("start parses");

        let pair = apply_kore_transform_pair(&def, Some(&start), KoreTransform::RenameSorts, 5)
            .expect("rename-sorts applies");
        assert_eq!(pair.sort_renaming.len(), 2);
        assert!(pair.sort_renaming.contains_key("SortUserA"));
        assert!(pair.sort_renaming.contains_key("SortUserB"));
        assert!(!pair.sort_renaming.contains_key("SortInt"));
        assert!(!pair.sort_renaming.contains_key("SortKItem"));
        assert!(!pair.sort_renaming.contains_key("SortHookAttr"));

        let ren_a = &pair.sort_renaming["SortUserA"];
        let ren_b = &pair.sort_renaming["SortUserB"];
        assert_ne!(ren_a, ren_b);
        assert_ne!(ren_a, "SortUserA");
        assert_ne!(ren_b, "SortUserB");

        let reparsed = parse_definition(&pair.transformed_kore_text).expect("reparses");
        validate_definition(&reparsed).expect("validates");
        assert!(!pair.transformed_kore_text.contains("SortUserA"));
        assert!(!pair.transformed_kore_text.contains("SortUserB"));
        assert!(pair.transformed_kore_text.contains("SortInt"));
        assert!(pair.transformed_kore_text.contains("SortKItem"));
        assert!(pair.transformed_kore_text.contains("SortHookAttr"));
        assert!(
            pair.transformed_kore_text
                .contains(&format!("subsort{{{ren_a}{{}}, {ren_b}{{}}}}()"))
        );

        let ren_start = pair
            .transformed_start_kore
            .as_deref()
            .expect("start pattern must be renamed");
        assert!(ren_start.contains(ren_a));
        assert!(ren_start.contains(ren_b));
        assert!(!ren_start.contains("SortUserA"));
        assert!(!ren_start.contains("SortUserB"));
        let _ = parse_pattern(ren_start).expect("renamed start parses");

        // Composing two consecutive sort renamings preserves bijection from originals to finals.
        let start2 = parse_pattern(ren_start).expect("parses");
        let pair2 =
            apply_kore_transform_pair(&reparsed, Some(&start2), KoreTransform::RenameSorts, 9)
                .expect("second rename applies");
        let composed = compose_sort_renamings(&pair.sort_renaming, &pair2.sort_renaming);
        assert_eq!(composed.len(), 2);
        assert_eq!(composed["SortUserA"], pair2.sort_renaming[ren_a]);
        assert_eq!(composed["SortUserB"], pair2.sort_renaming[ren_b]);

        let lib_only = parse_definition(
            r#"[] module LIB hooked-sort SortInt{} [hook{}("INT.Int")] sort SortK{} [] endmodule []"#,
        )
        .expect("parses");
        assert!(apply_kore_transform_pair(&lib_only, None, KoreTransform::RenameSorts, 0).is_none());
    }

    #[test]
    fn rename_sorts_skips_width_marks_mint_params_string_buffer_and_shared_symbol_names() {
        // R1: width marks (Sort64 with and without nat, custom SortW with nat, custom SortW2 as
        // MINT.MInt parameter) and SortStringBuffer must never be renamed.
        let width_source = r#"
        []
        module WIDTHS
          sort SortS{} []
          sort Sort64{} []
          sort Sort8{} [nat{}("8")]
          sort SortW{} [nat{}("16")]
          sort SortWParam{} []
          sort SortStringBuffer{} []
          hooked-sort SortM{W} [hook{}("MINT.MInt")]
          symbol f{}(SortM{SortWParam{}}, SortM{Sort64{}}, SortStringBuffer{}) : SortS{} [function{}()]
        endmodule []
        "#;
        let width_def = parse_definition(width_source).expect("parses");
        validate_definition(&width_def).expect("validates");
        let pair = apply_kore_transform_pair(&width_def, None, KoreTransform::RenameSorts, 0)
            .expect("SortS remains renameable");
        assert_eq!(pair.sort_renaming.len(), 1);
        assert!(pair.sort_renaming.contains_key("SortS"));
        assert!(!pair.sort_renaming.contains_key("Sort64"));
        assert!(!pair.sort_renaming.contains_key("Sort8"));
        assert!(!pair.sort_renaming.contains_key("SortW"));
        assert!(!pair.sort_renaming.contains_key("SortWParam"));
        assert!(!pair.sort_renaming.contains_key("SortStringBuffer"));
        assert!(pair.transformed_kore_text.contains("sort Sort64{}"));
        assert!(pair.transformed_kore_text.contains("sort SortWParam{}"));
        assert!(pair.transformed_kore_text.contains("sort SortStringBuffer{}"));

        // R2: n23 shared sort/symbol name (refused by t414) must not rename SortA.
        let n23_source = r"
        []
        module N23-NAME-SHARED
          sort SortA{} []
          symbol Lbla{}() : SortA{} []
          symbol SortA{}() : SortA{} []
        endmodule []
        ";
        let n23_def = parse_definition(n23_source).expect("n23 parses");
        assert!(
            apply_kore_transform_pair(&n23_def, None, KoreTransform::RenameSorts, 0).is_none(),
            "n23 sort sharing name with symbol must not be renamed"
        );
        assert!(
            apply_kore_transform_pair(&n23_def, None, KoreTransform::RenameSorts, 1).is_none(),
            "n23 sort sharing name with symbol must not be renamed (seed 1)"
        );

        // When another non-shared user sort exists beside a shared sort/symbol name, only the
        // non-shared sort is renamed so the t414 clash stays intact.
        let mixed_source = r"
        []
        module N23-MIXED
          sort SortA{} []
          sort SortB{} []
          symbol SortA{}() : SortA{} []
          symbol Lblb{}() : SortB{} []
        endmodule []
        ";
        let mixed_def = parse_definition(mixed_source).expect("mixed parses");
        let mixed_pair = apply_kore_transform_pair(&mixed_def, None, KoreTransform::RenameSorts, 3)
            .expect("SortB renames while SortA stays fixed");
        assert_eq!(mixed_pair.sort_renaming.len(), 1);
        assert!(mixed_pair.sort_renaming.contains_key("SortB"));
        assert!(!mixed_pair.sort_renaming.contains_key("SortA"));
    }

    #[test]
    fn inert_attribute_never_perturbs_priority() {
        let source = r#"
        []
        module PRIO-ONLY
          sort SortS{} []
          symbol a{}() : SortS{} []
          symbol b{}() : SortS{} []
          symbol f{}() : SortS{} [function{}()]
          axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(f{}(), a{}())) [priority{}("40")]
          axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(f{}(), b{}())) [priority{}("50")]
        endmodule []
        "#;
        let def = parse_definition(source).expect("parses");
        validate_definition(&def).expect("validates");
        for seed in 0..16_u64 {
            assert!(
                apply_kore_transform_pair(&def, None, KoreTransform::InertAttribute, seed)
                    .is_none(),
                "inert-attribute must never perturb priority (seed {seed})"
            );
        }
    }

    #[test]
    fn duplicate_operand_and_alpha_copy_skip_erratum_sentences() {
        // t100 (4) errata (c7845 + c10512 alias erratum + t35 SET.concat idem + cell-collection
        // injection no-junk) must not be modified at all.
        let errata_source = r#"
        []
        module ERRATA
          sort SortExp{} []
          sort SortItem{} []
          sort SortCell{} []
          hooked-sort SortSet{} [hook{}("SET.Set")]
          symbol inj{From, To}(From) : To [sortInjection{}()]
          symbol e{}() : SortExp{} [functional{}()]
          symbol x{}() : SortExp{} [functional{}()]
          symbol plus{}(SortExp{}, SortExp{}) : SortExp{} [unit{}(e{}()), functional{}()]
          hooked-symbol cat{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), hook{}("SET.concat"), idem{}()]
          alias al{}(SortExp{}) : SortExp{} where al{}(Y:SortExp{}) := x{}() []
          // t100 (4)(a) direct
          axiom{} \not{SortExp{}}(\and{SortExp{}}(plus{}(X0:SortExp{}, X1:SortExp{}), e{}())) [constructor{}()]
          // t100 (4)(a) via alias (c10512)
          axiom{} \not{SortExp{}}(\and{SortExp{}}(plus{}(X0:SortExp{}, X1:SortExp{}), al{}(x{}()))) [constructor{}()]
          // t100 (4)(b)
          axiom{} \implies{SortExp{}}(\and{SortExp{}}(plus{}(X0:SortExp{}, X1:SortExp{}), plus{}(Y0:SortExp{}, Y1:SortExp{})), plus{}(\and{SortExp{}}(X0:SortExp{}, Y0:SortExp{}), \and{SortExp{}}(X1:SortExp{}, Y1:SortExp{}))) [constructor{}()]
          // t35 SET.concat idem
          axiom{R} \equals{SortSet{}, R}(cat{}(S:SortSet{}, S:SortSet{}), S:SortSet{}) []
          // cell-collection injection no-junk
          axiom{} \or{SortCell{}}(\exists{SortCell{}}(I:SortItem{}, inj{SortItem{}, SortCell{}}(I:SortItem{})), \bottom{SortCell{}}()) []
        endmodule []
        "#;
        let errata_def = parse_definition(errata_source).expect("errata parses");
        validate_definition(&errata_def).expect("errata validates");
        for seed in 0..16_u64 {
            assert!(
                apply_kore_transform(&errata_def, KoreTransform::DuplicateOperand, seed).is_none(),
                "duplicate-operand must not modify erratum sentences (seed {seed})"
            );
            assert!(
                apply_kore_transform(&errata_def, KoreTransform::AlphaEqualCopy, seed).is_none(),
                "alpha-equal-copy must not modify erratum sentences (seed {seed})"
            );
        }
    }

    #[test]
    fn duplicate_operand_and_alpha_copy_preserve_outer_equation_and_assoc_forms() {
        // t12 equation shapes (\implies(req, \and(\equals(lhs, rhs), ens)) & bare \equals) and
        // t02 rewrite shapes (\rewrites(lhs, rhs), \implies(req, \rewrites), \rewrites(\and, \and))
        // keep their outer written forms while still permitting inner operand transforms.
        let keyed_source = r#"
        []
        module KEYED
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}(), functional{}()]
          symbol b{}() : SortS{} [constructor{}(), functional{}()]
          symbol f{}(SortS{}) : SortS{} [function{}()]
          // t12 with ensures wrapper \and(\equals, ens) + priority
          axiom{R} \implies{R}(\and{R}(\equals{SortS{}, R}(X:SortS{}, a{}()), \exists{R}(Z:SortS{}, \equals{SortS{}, R}(Z:SortS{}, a{}()))), \and{R}(\equals{SortS{}, R}(f{}(X:SortS{}), b{}()), \and{R}(\top{R}(), \equals{SortS{}, R}(a{}(), a{}())))) [priority{}("40")]
          // bare \equals
          axiom{R} \equals{SortS{}, R}(a{}(), b{}()) []
          // bare \rewrites(a, b) — no inner connectives, must NOT wrap rhs in \or(b, b)
          axiom{} \rewrites{SortS{}}(a{}(), b{}()) []
          // \rewrites(\and(lhs, req), \and(rhs, ens)) with nested connective inside req
          axiom{} \rewrites{SortS{}}(\and{SortS{}}(a{}(), \and{SortS{}}(\top{SortS{}}(), \exists{SortS{}}(W:SortS{}, \equals{SortS{}, SortS{}}(W:SortS{}, a{}())))), \and{SortS{}}(b{}(), \top{SortS{}}())) []
          // \implies(req, \rewrites(lhs, rhs))
          axiom{} \implies{SortS{}}(\exists{SortS{}}(Q:SortS{}, \equals{SortS{}, SortS{}}(Q:SortS{}, a{}())), \rewrites{SortS{}}(a{}(), b{}())) []
        endmodule []
        "#;
        let keyed_def = parse_definition(keyed_source).expect("keyed parses");
        validate_definition(&keyed_def).expect("keyed validates");

        let mut saw_dup_ens = false;
        let mut saw_dup_rw_inner = false;
        for seed in 0..32_u64 {
            let dup = apply_kore_transform(&keyed_def, KoreTransform::DuplicateOperand, seed)
                .expect("duplicate-operand transforms inner operands");
            let dup_def = parse_definition(&dup.kore_text).expect("reparses");
            validate_definition(&dup_def).expect("validates");
            let sents = &dup_def.modules[0].sentences;

            // t12 with ensures preserves \implies(_, \and(\equals(f(..), _), _)) outer shape
            assert!(matches!(
                &sents[4],
                Sentence::Axiom { pattern, .. }
                    if matches!(
                        pattern.as_ref(),
                        Pattern::Implies { right, .. }
                            if matches!(
                                right.as_ref(),
                                Pattern::And { args, .. }
                                    if args.len() == 2 && matches!(&args[0], Pattern::Equals { left, .. } if matches!(left.as_ref(), Pattern::Application { symbol, .. } if symbol.as_str() == "f"))
                            )
                    )
            ));
            // bare \equals(a(), b()) stays untouched
            assert_eq!(sents[5], keyed_def.modules[0].sentences[5]);
            // bare \rewrites(a(), b()) stays untouched (never wraps rhs in \or!)
            assert_eq!(sents[6], keyed_def.modules[0].sentences[6]);
            // \rewrites(\and(lhs, req), \and(rhs, ens)) preserves outer 2-ary \and wrappers
            assert!(matches!(
                &sents[7],
                Sentence::Axiom { pattern, .. }
                    if matches!(
                        pattern.as_ref(),
                        Pattern::Rewrites { left, right, .. }
                            if matches!(left.as_ref(), Pattern::And { args, .. } if args.len() == 2)
                                && matches!(right.as_ref(), Pattern::And { args, .. } if args.len() == 2)
                    )
            ));
            // \implies(req, \rewrites(a(), b())) preserves outer \implies(_, \rewrites(a(), b()))
            assert!(matches!(
                &sents[8],
                Sentence::Axiom { pattern, .. }
                    if matches!(
                        pattern.as_ref(),
                        Pattern::Implies { right, .. } if matches!(right.as_ref(), Pattern::Rewrites { .. })
                    )
            ));
            if sents[4].to_kore_string().contains(r"\equals{SortS{}, R}(a{}(), a{}()), \equals{SortS{}, R}(a{}(), a{}())")
                || sents[4].to_kore_string().contains(r"\and{R}(\top{R}(), \top{R}())")
            {
                saw_dup_ens = true;
            }
            if sents[7] != keyed_def.modules[0].sentences[7] {
                saw_dup_rw_inner = true;
            }

            let alpha = apply_kore_transform(&keyed_def, KoreTransform::AlphaEqualCopy, seed)
                .expect("alpha-equal-copy transforms inner binders");
            let alpha_def = parse_definition(&alpha.kore_text).expect("alpha reparses");
            validate_definition(&alpha_def).expect("alpha validates");
            let asents = &alpha_def.modules[0].sentences;
            assert!(matches!(
                &asents[4],
                Sentence::Axiom { pattern, .. } if matches!(pattern.as_ref(), Pattern::Implies { .. })
            ));
            assert_eq!(asents[6], keyed_def.modules[0].sentences[6]);
            assert!(matches!(
                &asents[7],
                Sentence::Axiom { pattern, .. }
                    if matches!(
                        pattern.as_ref(),
                        Pattern::Rewrites { left, right, .. }
                            if matches!(left.as_ref(), Pattern::And { args, .. } if args.len() == 2)
                                && matches!(right.as_ref(), Pattern::And { args, .. } if args.len() == 2)
                    )
            ));
        }
        assert!(saw_dup_ens, "expected duplicate-operand to still transform inside t12 ensures");
        assert!(saw_dup_rw_inner, "expected duplicate-operand to still transform inside t02 req");
    }

    #[test]
    fn transform_outputs_satisfy_their_digest_relation() {
        let source = SAMPLE_SOURCE.replace("SortInt", "SortUser");
        for &transform in all_kore_transforms() {
            for seed in 0..8 {
                let Some(pair) =
                    apply_kore_transform_pair_text(&source, None, transform, seed)
                        .expect("sample parses")
                else {
                    continue;
                };
                check_pair_digests(&source, &pair)
                    .unwrap_or_else(|e| panic!("seed {seed}: {e}"));
            }
        }
    }

    #[test]
    fn transform_outputs_with_a_semantic_edit_violate_their_digest_relation() {
        let source = SAMPLE_SOURCE.replace("SortInt", "SortUser");
        for &transform in all_kore_transforms() {
            if transform.digest_relation() == DigestRelation::Different {
                continue;
            }
            let mut pair = apply_kore_transform_pair_text(&source, None, transform, 3)
                .expect("sample parses")
                .unwrap_or_else(|| panic!("{transform} applies to the sample"));
            pair.transformed_kore_text =
                pair.transformed_kore_text.replacen("comm{}()", "idem{}()", 1);
            assert_eq!(
                check_pair_digests(&source, &pair),
                Err(TransformViolation::Digest {
                    transform,
                    expected: transform.digest_relation(),
                })
            );
        }
    }

    #[test]
    fn unchanged_or_invalid_output_violates_the_digest_check() {
        let mut pair =
            apply_kore_transform_pair_text(SAMPLE_SOURCE, None, KoreTransform::Reassociate, 3)
                .expect("sample parses")
                .unwrap_or_else(|| {
                    apply_kore_transform_pair_text(
                        SAMPLE_SOURCE,
                        None,
                        KoreTransform::DuplicateOperand,
                        3,
                    )
                    .expect("sample parses")
                    .expect("sample has an operand")
                });
        SAMPLE_SOURCE.clone_into(&mut pair.transformed_kore_text);
        assert!(matches!(
            check_pair_digests(SAMPLE_SOURCE, &pair),
            Err(TransformViolation::Digest { .. })
        ));
        pair.transformed_kore_text = "[] module".to_owned();
        assert!(matches!(
            check_pair_digests(SAMPLE_SOURCE, &pair),
            Err(TransformViolation::Kore(_))
        ));
    }

    #[test]
    fn sentence_digest_ignores_free_and_bound_variable_names_but_not_links() {
        let digest = |s: &str| {
            digest_sentence_modulo_variable_names(&parse_sentence(s).expect("sentence"))
        };
        let base = digest(r"axiom{} f{}(B:S{}, A:S{}, \exists{S{}}(X:S{}, X:S{}), @Q:S{}) []");
        assert_eq!(
            base,
            digest(r"axiom{} f{}(A:S{}, B:S{}, \exists{S{}}(A:S{}, A:S{}), @R:S{}) []")
        );
        for different in [
            r"axiom{} f{}(A:S{}, A:S{}, \exists{S{}}(X:S{}, X:S{}), @Q:S{}) []",
            r"axiom{} f{}(B:S{}, A:S{}, \exists{S{}}(X:S{}, A:S{}), @Q:S{}) []",
            r"axiom{} f{}(B:T{}, A:S{}, \exists{S{}}(X:S{}, X:S{}), @Q:S{}) []",
            r"axiom{} f{}(B:S{}, A:S{}, \exists{S{}}(X:S{}, X:S{}), @Q:S{}) [x{}()]",
            r"claim{} f{}(B:S{}, A:S{}, \exists{S{}}(X:S{}, X:S{}), @Q:S{}) []",
        ] {
            assert_ne!(base, digest(different), "{different}");
        }
    }

    #[test]
    fn rulings_parse_and_compare_modulo_order_and_bound_names() {
        let ruling = |end| KoreRuling::from_end(end).expect("ruling");
        let left = ruling(Ok(r"finals:[a{}(),\exists{S{}}(X:S{},X:S{})]"));
        assert!(left.agrees_with(&ruling(Ok(r"finals:[\exists{S{}}(Y:S{},Y:S{}),a{}()]"))));
        assert!(!left.agrees_with(&ruling(Ok("finals:[a{}()]"))));
        assert!(!ruling(Ok("finals:[]")).agrees_with(&ruling(Ok("nomodel:[]"))));
        assert!(!ruling(Ok("code")).agrees_with(&ruling(Err("code"))));
        assert!(matches!(
            ruling(Ok("unwritable:S{}:kk:entry")),
            KoreRuling::Unwritable { entry, .. } if entry == "kk:entry"
        ));
        assert!(KoreRuling::from_end(Ok("finals:[a{}(]")).is_err());
    }

    #[test]
    fn ruling_check_inverts_sort_renaming_and_reports_changed_ends() {
        let source = "[] module M sort SortUser{} [] symbol a{}() : SortUser{} [] endmodule []";
        let start = "X:SortUser{}";
        let pair = apply_kore_transform_pair_text(
            source,
            Some(start),
            KoreTransform::RenameSorts,
            5,
        )
        .expect("parses")
        .expect("has a user sort");
        let echo = |_: &str, start: &str| KoreRuling::from_end(Ok(&format!("finals:[{start}]")));
        let ruling = check_pair_rulings(source, start, &pair, echo).expect("same ruling");
        assert_eq!(ruling, PairRuling::Same(echo("", start).expect("ruling")));

        let by_text = |definition: &str, _: &str| {
            KoreRuling::from_end(Ok(if definition == source { "open:[p]" } else { "open:[q]" }))
        };
        assert!(matches!(
            check_pair_rulings(source, start, &pair, by_text),
            Err(TransformViolation::Ruling { .. })
        ));

        let gives_up = |definition: &str, _: &str| {
            KoreRuling::from_end(Ok(if definition == source {
                "open:[p]"
            } else {
                "unsupported:budget"
            }))
        };
        assert!(matches!(
            check_pair_rulings(source, start, &pair, gives_up),
            Ok(PairRuling::Undecided { .. })
        ));
    }
}
