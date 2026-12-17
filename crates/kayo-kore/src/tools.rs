//! Generic structural KORE and KAST helper operations.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::ControlFlow;

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::ast::{
    Attributes, Definition, Identifier, KoreError, Pattern, Sentence, Sort, Variable, VariableKind,
};
use crate::kast_bridge::KastTerm;
use crate::parser::{parse_definition, parse_definition_with_attribute_spans, parse_sentence};

// =============================================================================
// 1. Structural KORE sentence equality (modulo generated vars and dropped attrs)
// =============================================================================

/// Prefix of compiler-generated KORE element variables (`Var'Unds'Gen<digits>`).
pub const GENERATED_VARIABLE_PREFIX: &str = "Var'Unds'Gen";

fn is_generated_var_name(name: &str) -> bool {
    name.strip_prefix(GENERATED_VARIABLE_PREFIX)
        .is_some_and(|suffix| !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()))
}

/// Drops every attribute whose application head symbol is listed in `keys`.
pub fn drop_sentence_attributes(sentence: &mut Sentence, keys: &[&str]) {
    if keys.is_empty() {
        return;
    }
    sentence.attributes_mut().0.retain(|attr| {
        !matches!(
            attr,
            Pattern::Application { symbol, .. } if keys.contains(&symbol.as_str())
        )
    });
}

/// Renumbers compiler-generated variables (`Var'Unds'Gen<digits>`) in `sentence` to
/// `Var'Unds'Gen0`, `Var'Unds'Gen1`, ... in pre-order of first occurrence, keyed by
/// `(VariableKind, name, sort)`.
///
/// 100% iterative and stack-safe on arbitrarily deep patterns.
pub fn renumber_generated_variables(sentence: &mut Sentence) {
    let mut kept = BTreeSet::new();
    for pattern in sentence_patterns(sentence) {
        collect_kept_var_names(pattern, &mut kept);
    }

    let mut given: BTreeMap<(VariableKind, String, Sort), String> = BTreeMap::new();
    let mut next = 0_usize;
    let mut rename = |kind: VariableKind, name: &mut Identifier, sort: &Sort| {
        if !is_generated_var_name(name.as_str()) {
            return;
        }
        let key = (kind, name.as_str().to_owned(), sort.clone());
        if let Some(mapped) = given.get(&key) {
            *name = Identifier::new(mapped.clone());
            return;
        }
        let assigned = loop {
            let candidate = format!("{GENERATED_VARIABLE_PREFIX}{next}");
            next += 1;
            if !kept.contains(&candidate) {
                break candidate;
            }
        };
        *name = Identifier::new(assigned.clone());
        given.insert(key, assigned);
    };

    for pattern in sentence_patterns_mut(sentence) {
        let mut work = vec![pattern];
        let mut children = Vec::new();
        while let Some(node) = work.pop() {
            match node {
                Pattern::ElementVariable { name, sort } => {
                    rename(VariableKind::Element, name, sort);
                }
                Pattern::SetVariable { name, sort } => {
                    rename(VariableKind::Set, name, sort);
                }
                Pattern::Exists { variable, .. }
                | Pattern::Forall { variable, .. }
                | Pattern::Mu { variable, .. }
                | Pattern::Nu { variable, .. } => {
                    rename(variable.kind, &mut variable.name, &variable.sort);
                }
                _ => {}
            }
            children.clear();
            node.direct_children_mut(&mut children);
            for child in children.drain(..).rev() {
                work.push(child);
            }
        }
    }
}

fn collect_kept_var_names(pattern: &Pattern, kept: &mut BTreeSet<String>) {
    let _ = crate::walk::visit_pattern(pattern, &mut |node| {
        let name = match node {
            Pattern::ElementVariable { name, .. } | Pattern::SetVariable { name, .. } => {
                Some(name.as_str())
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => Some(variable.name.as_str()),
            _ => None,
        };
        if let Some(name) = name
            && !is_generated_var_name(name)
        {
            kept.insert(name.to_owned());
        }
        ControlFlow::Continue(())
    });
}

fn sentence_patterns(sentence: &Sentence) -> Vec<&Pattern> {
    match sentence {
        Sentence::AliasDecl { left, right, .. } => vec![left.as_ref(), right.as_ref()],
        Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
            vec![pattern.as_ref()]
        }
        Sentence::Import { .. }
        | Sentence::SortDecl { .. }
        | Sentence::HookedSortDecl { .. }
        | Sentence::SymbolDecl { .. }
        | Sentence::HookedSymbolDecl { .. } => Vec::new(),
    }
}

fn sentence_patterns_mut(sentence: &mut Sentence) -> Vec<&mut Pattern> {
    match sentence {
        Sentence::AliasDecl { left, right, .. } => vec![left.as_mut(), right.as_mut()],
        Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
            vec![pattern.as_mut()]
        }
        Sentence::Import { .. }
        | Sentence::SortDecl { .. }
        | Sentence::HookedSortDecl { .. }
        | Sentence::SymbolDecl { .. }
        | Sentence::HookedSymbolDecl { .. } => Vec::new(),
    }
}

/// Checks whether two KORE sentences are structurally equal after renumbering compiler-generated
/// variables (`Var'Unds'Gen<n>`), matching `k-rust`'s `koreSentencesEqual(a, b)` default.
#[must_use]
pub fn kore_sentences_equal(a: &Sentence, b: &Sentence) -> bool {
    kore_sentences_equal_modulo(a, b, &[])
}

/// Checks whether two KORE sentences are structurally equal once attributes whose head symbol is
/// listed in `drop_attributes` are omitted and compiler-generated variables are renumbered
/// (`k-rust`'s `kore::canonical::equal_modulo`).
#[must_use]
pub fn kore_sentences_equal_modulo(
    a: &Sentence,
    b: &Sentence,
    drop_attributes: &[&str],
) -> bool {
    let normalize = |sentence: &Sentence| {
        let mut copy = sentence.clone();
        drop_sentence_attributes(&mut copy, drop_attributes);
        renumber_generated_variables(&mut copy);
        copy
    };
    normalize(a) == normalize(b)
}

/// Parses two KORE sentence strings and compares them with [`kore_sentences_equal`].
///
/// # Errors
/// Returns [`KoreError::Syntax`] if either string fails to parse as a KORE sentence.
pub fn kore_sentences_equal_str(a: &str, b: &str) -> Result<bool, KoreError> {
    kore_sentences_equal_str_modulo(a, b, &[])
}

/// Parses two KORE sentence strings and compares them with [`kore_sentences_equal_modulo`].
///
/// # Errors
/// Returns [`KoreError::Syntax`] if either string fails to parse as a KORE sentence.
pub fn kore_sentences_equal_str_modulo(
    a: &str,
    b: &str,
    drop_attributes: &[&str],
) -> Result<bool, KoreError> {
    let left = parse_sentence(a)?;
    let right = parse_sentence(b)?;
    Ok(kore_sentences_equal_modulo(&left, &right, drop_attributes))
}

// =============================================================================
// 2. Byte-preserving KORE attribute replacement (`replaceKoreAttributes`)
// =============================================================================

/// Sentence category for [`SentenceSelector::Named`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SentenceKind {
    /// `import M [...]`.
    Import,
    /// `sort S{...} [...]` or `hooked-sort S{...} [...]`.
    Sort,
    /// `symbol f{...}(...) : R [...]` or `hooked-symbol f{...}(...) : R [...]`.
    Symbol,
    /// `alias a{...}(...) : R where ... := ... [...]`.
    Alias,
    /// `axiom{...} ... [...]`.
    Axiom,
    /// `claim{...} ... [...]`.
    Claim,
}

impl SentenceKind {
    /// Returns the kind of a parsed [`Sentence`].
    #[must_use]
    pub const fn of(sentence: &Sentence) -> Self {
        match sentence {
            Sentence::Import { .. } => Self::Import,
            Sentence::SortDecl { .. } | Sentence::HookedSortDecl { .. } => Self::Sort,
            Sentence::SymbolDecl { .. } | Sentence::HookedSymbolDecl { .. } => Self::Symbol,
            Sentence::AliasDecl { .. } => Self::Alias,
            Sentence::Axiom { .. } => Self::Axiom,
            Sentence::Claim { .. } => Self::Claim,
        }
    }

    const fn word(self) -> &'static str {
        match self {
            Self::Import => "import",
            Self::Sort => "sort",
            Self::Symbol => "symbol",
            Self::Alias => "alias",
            Self::Axiom => "axiom",
            Self::Claim => "claim",
        }
    }
}

/// Selects a single sentence within a module for attribute replacement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SentenceSelector {
    /// Zero-based index among all sentences of the module.
    Index(usize),
    /// Unique sentence declaring `name` (optionally restricted to `kind`).
    Named {
        /// Optional sentence category filter.
        kind: Option<SentenceKind>,
        /// Declared sort, symbol, alias, or imported module name.
        name: String,
    },
}

/// Target attribute list within a KORE [`Definition`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AttributeTarget {
    /// Top-level definition attribute list preceding the first module.
    Definition,
    /// Trailing attribute list of the named module after `endmodule`.
    Module(String),
    /// Trailing attribute list of one sentence inside the named module.
    Sentence {
        /// Enclosing module name.
        module: String,
        /// Sentence selector within `module`.
        sentence: SentenceSelector,
    },
}

impl std::fmt::Display for AttributeTarget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Definition => f.write_str("definition"),
            Self::Module(module) => write!(f, "module {module:?}"),
            Self::Sentence { module, sentence } => match sentence {
                SentenceSelector::Index(index) => {
                    write!(f, "sentence {index} of module {module:?}")
                }
                SentenceSelector::Named { kind, name } => write!(
                    f,
                    "{} {name:?} of module {module:?}",
                    kind.map_or("sentence named", SentenceKind::word)
                ),
            },
        }
    }
}

/// One attribute list replacement edit.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AttributeEdit {
    /// Target attribute list to replace.
    pub target: AttributeTarget,
    /// Replacement attribute list.
    pub attributes: Attributes,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AttributePlace {
    Definition,
    Module(usize),
    Sentence(usize, usize),
}

fn declared_sentence_name(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::Import { module, .. } => Some(module.as_str()),
        Sentence::SortDecl { name, .. } | Sentence::HookedSortDecl { name, .. } => {
            Some(name.as_str())
        }
        Sentence::SymbolDecl { symbol, .. } | Sentence::HookedSymbolDecl { symbol, .. } => {
            Some(symbol.as_str())
        }
        Sentence::AliasDecl { alias, .. } => Some(alias.as_str()),
        Sentence::Axiom { .. } | Sentence::Claim { .. } => None,
    }
}

fn resolve_attribute_target(
    definition: &Definition,
    target: &AttributeTarget,
) -> Result<AttributePlace, KoreError> {
    let resolve_module = |name: &str| -> Result<usize, KoreError> {
        let mut positions = definition
            .modules
            .iter()
            .enumerate()
            .filter(|(_, m)| m.name.as_str() == name)
            .map(|(pos, _)| pos);
        let first = positions.next().ok_or_else(|| {
            KoreError::Validation(format!("no module {name:?} in the KORE definition"))
        })?;
        let others = positions.count();
        if others > 0 {
            return Err(KoreError::Validation(format!(
                "module {name:?} is declared {} times in the KORE definition",
                others + 1
            )));
        }
        Ok(first)
    };

    match target {
        AttributeTarget::Definition => Ok(AttributePlace::Definition),
        AttributeTarget::Module(name) => resolve_module(name).map(AttributePlace::Module),
        AttributeTarget::Sentence { module, sentence } => {
            let mod_idx = resolve_module(module)?;
            let sentences = &definition.modules[mod_idx].sentences;
            match sentence {
                SentenceSelector::Index(index) if *index < sentences.len() => {
                    Ok(AttributePlace::Sentence(mod_idx, *index))
                }
                SentenceSelector::Index(_) => Err(KoreError::Validation(format!(
                    "no {target} (it has {} sentences)",
                    sentences.len()
                ))),
                SentenceSelector::Named { kind, name } => {
                    let indices: Vec<usize> = sentences
                        .iter()
                        .enumerate()
                        .filter(|(_, s)| {
                            kind.is_none_or(|k| SentenceKind::of(s) == k)
                                && declared_sentence_name(s) == Some(name.as_str())
                        })
                        .map(|(idx, _)| idx)
                        .collect();
                    match indices.as_slice() {
                        [only] => Ok(AttributePlace::Sentence(mod_idx, *only)),
                        [] => Err(KoreError::Validation(format!("no {target}"))),
                        _ => Err(KoreError::Validation(format!(
                            "{target} is ambiguous: sentences {indices:?}"
                        ))),
                    }
                }
            }
        }
    }
}

/// Applies one or more attribute replacements directly to an in-memory KORE [`Definition`],
/// validating target uniqueness and existence atomically before mutating.
///
/// # Errors
/// Returns [`KoreError::Validation`] if any target is missing, duplicated, ambiguous, or edited twice.
pub fn replace_definition_attributes(
    definition: &mut Definition,
    edits: &[AttributeEdit],
) -> Result<(), KoreError> {
    let mut resolved = Vec::with_capacity(edits.len());
    let mut seen = BTreeSet::new();
    for edit in edits {
        let place = resolve_attribute_target(definition, &edit.target)?;
        if !seen.insert(place) {
            return Err(KoreError::Validation(format!(
                "the attributes of the {} are replaced twice",
                edit.target
            )));
        }
        resolved.push((place, &edit.attributes));
    }
    for (place, attributes) in resolved {
        let slot = match place {
            AttributePlace::Definition => &mut definition.attributes,
            AttributePlace::Module(m) => &mut definition.modules[m].attributes,
            AttributePlace::Sentence(m, s) => definition.modules[m].sentences[s].attributes_mut(),
        };
        slot.clone_from(attributes);
    }
    Ok(())
}

/// Replaces one or more bracketed attribute lists in KORE definition text `source`, preserving
/// every byte outside the replaced lists (comments, whitespace, line breaks) and verifying via
/// round-trip parse that the resulting definition matches the edited AST.
///
/// # Errors
/// Returns [`KoreError::Syntax`] if `source` does not parse, or [`KoreError::Validation`] if any
/// edit target is invalid, repeated, or produces an unfaithful re-parse.
pub fn replace_kore_attributes_many(
    source: &str,
    edits: &[AttributeEdit],
) -> Result<String, KoreError> {
    let (mut definition, spans) = parse_definition_with_attribute_spans(source)?;
    let mut replacements: Vec<(usize, usize, &Attributes)> = Vec::with_capacity(edits.len());
    let mut seen = BTreeSet::new();
    for edit in edits {
        let place = resolve_attribute_target(&definition, &edit.target)?;
        if !seen.insert(place) {
            return Err(KoreError::Validation(format!(
                "the attributes of the {} are replaced twice",
                edit.target
            )));
        }
        let (span, slot) = match place {
            AttributePlace::Definition => (spans.definition, &mut definition.attributes),
            AttributePlace::Module(m) => (
                spans.modules[m].module,
                &mut definition.modules[m].attributes,
            ),
            AttributePlace::Sentence(m, s) => (
                spans.modules[m].sentences[s],
                definition.modules[m].sentences[s].attributes_mut(),
            ),
        };
        slot.clone_from(&edit.attributes);
        replacements.push((span.start as usize, span.end as usize, &edit.attributes));
    }

    replacements.sort_by_key(|&(start, _, _)| start);
    let mut output = String::with_capacity(source.len());
    let mut cursor = 0_usize;
    for (start, end, attributes) in replacements {
        output.push_str(&source[cursor..start]);
        output.push_str(&attributes.to_kore_string());
        cursor = end;
    }
    output.push_str(&source[cursor..]);

    let reread = parse_definition(&output).map_err(|err| {
        KoreError::Validation(format!(
            "attribute splice produced unparseable KORE text: {err}"
        ))
    })?;
    if reread != definition {
        return Err(KoreError::Validation(
            "attribute splice read back as a different KORE definition".to_owned(),
        ));
    }
    Ok(output)
}

/// Convenience single-target wrapper over [`replace_kore_attributes_many`].
///
/// - `(None, None)` targets the definition's leading attribute list.
/// - `(Some(module), None)` targets `module`'s trailing attribute list.
/// - `(Some(module), Some(selector))` targets the selected sentence inside `module`.
///
/// # Errors
/// Returns [`KoreError::Syntax`] or [`KoreError::Validation`] on malformed input or invalid target.
pub fn replace_kore_attributes(
    source: &str,
    target_module: Option<&str>,
    selector: Option<SentenceSelector>,
    attributes: &Attributes,
) -> Result<String, KoreError> {
    let target = match (target_module, selector) {
        (None, None) => AttributeTarget::Definition,
        (Some(module), None) => AttributeTarget::Module(module.to_owned()),
        (Some(module), Some(sentence)) => AttributeTarget::Sentence {
            module: module.to_owned(),
            sentence,
        },
        (None, Some(_)) => {
            return Err(KoreError::Validation(
                "sentence selector requires a target module".to_owned(),
            ));
        }
    };
    replace_kore_attributes_many(
        source,
        &[AttributeEdit {
            target,
            attributes: attributes.clone(),
        }],
    )
}

// =============================================================================
// 3. K 7.1.337 KORE identifier & label codec (`decodeKoreLabel`)
// =============================================================================

const LABEL_PREFIX: &str = "Lbl";
const KEYWORD_CODE: &str = "Kywd";
const KORE_KEYWORDS: [&str; 11] = [
    "module",
    "endmodule",
    "import",
    "sort",
    "hooked-sort",
    "symbol",
    "hooked-symbol",
    "axiom",
    "claim",
    "alias",
    "where",
];

const LABEL_MNEMONIC_TABLE: [(u16, &str); 32] = [
    (0x20, "Spce"),
    (0x21, "Bang"),
    (0x22, "Quot"),
    (0x23, "Hash"),
    (0x24, "Dolr"),
    (0x25, "Perc"),
    (0x26, "And-"),
    (0x27, "Apos"),
    (0x28, "LPar"),
    (0x29, "RPar"),
    (0x2a, "Star"),
    (0x2b, "Plus"),
    (0x2c, "Comm"),
    (0x2e, "Stop"),
    (0x2f, "Slsh"),
    (0x3a, "Coln"),
    (0x3b, "SCln"),
    (0x3c, "-LT-"),
    (0x3d, "Eqls"),
    (0x3e, "-GT-"),
    (0x3f, "Ques"),
    (0x40, "-AT-"),
    (0x5b, "LSqB"),
    (0x5c, "Bash"),
    (0x5d, "RSqB"),
    (0x5e, "Xor-"),
    (0x5f, "Unds"),
    (0x60, "BQuo"),
    (0x7b, "LBra"),
    (0x7c, "Pipe"),
    (0x7d, "RBra"),
    (0x7e, "Tild"),
];

const MNEMONICS_BY_UNIT: [Option<&str>; 128] = {
    let mut table = [None; 128];
    let mut i = 0;
    while i < LABEL_MNEMONIC_TABLE.len() {
        table[LABEL_MNEMONIC_TABLE[i].0 as usize] = Some(LABEL_MNEMONIC_TABLE[i].1);
        i += 1;
    }
    table
};

/// Errors produced when decoding a malformed K 7.1.337 KORE-encoded identifier or label.
#[derive(Clone, Debug, PartialEq, Eq, Error, Serialize, Deserialize)]
pub enum KoreLabelDecodeError {
    /// Hex UTF-16 code units inside an apostrophe escape do not form valid UTF-16.
    #[error("invalid UTF-16 in encoded identifier {encoded:?}")]
    InvalidUtf16 {
        /// Original encoded identifier.
        encoded: String,
    },
    /// Apostrophe-delimited escape run ended before completing a 4-character code.
    #[error("truncated encoded identifier {encoded:?}")]
    Truncated {
        /// Original encoded identifier.
        encoded: String,
    },
    /// Four-character escape code is neither 4 hex digits nor a known K mnemonic.
    #[error("unknown KORE identifier code {code:?}")]
    UnknownCode {
        /// Unrecognized 4-character code.
        code: String,
    },
    /// Opening apostrophe had no matching closing apostrophe.
    #[error("unterminated encoded identifier {encoded:?}")]
    Unterminated {
        /// Original encoded identifier.
        encoded: String,
    },
}

fn is_kore_ident_unit(unit: u16) -> bool {
    u8::try_from(unit).is_ok_and(|byte| byte.is_ascii_alphanumeric() || byte == b'-')
}

fn mnemonic_for_unit(unit: u16) -> Option<&'static str> {
    MNEMONICS_BY_UNIT.get(usize::from(unit)).copied().flatten()
}

fn unit_for_mnemonic(code: &str) -> Option<u16> {
    LABEL_MNEMONIC_TABLE
        .iter()
        .find(|&&(_, m)| m == code)
        .map(|&(unit, _)| unit)
}

/// Encodes an arbitrary K name using K 7.1.337's KORE identifier escaping.
#[must_use]
pub fn encode_kore_ident(name: &str) -> String {
    if KORE_KEYWORDS.contains(&name) {
        return format!("{name}'{KEYWORD_CODE}'");
    }
    let mut encoded = String::with_capacity(name.len());
    let mut in_ident = true;
    for unit in name.encode_utf16() {
        if is_kore_ident_unit(unit) {
            if !in_ident {
                encoded.push('\'');
                in_ident = true;
            }
            if let Some(ch) = char::from_u32(u32::from(unit)) {
                encoded.push(ch);
            }
        } else {
            if in_ident {
                encoded.push('\'');
                in_ident = false;
            }
            if let Some(m) = mnemonic_for_unit(unit) {
                encoded.push_str(m);
            } else {
                let _ = write!(encoded, "{unit:04x}");
            }
        }
    }
    if !in_ident {
        encoded.push('\'');
    }
    encoded
}

/// Decodes a K 7.1.337 KORE-encoded identifier back to its K name.
///
/// # Errors
/// Returns [`KoreLabelDecodeError`] on malformed apostrophe runs, unknown codes, or invalid UTF-16.
pub fn try_decode_kore_ident(encoded: &str) -> Result<String, KoreLabelDecodeError> {
    let mut output = String::with_capacity(encoded.len());
    let mut units: Vec<u16> = Vec::new();
    let mut literal = true;
    let mut offset = 0_usize;
    while offset < encoded.len() {
        let Some(ch) = encoded[offset..].chars().next() else {
            break;
        };
        if ch == '\'' {
            if !literal {
                let decoded = String::from_utf16(&units).map_err(|_| {
                    KoreLabelDecodeError::InvalidUtf16 {
                        encoded: encoded.to_owned(),
                    }
                })?;
                output.push_str(&decoded);
                units.clear();
            }
            literal = !literal;
            offset += 1;
        } else if literal {
            output.push(ch);
            offset += ch.len_utf8();
        } else {
            let end = offset + 4;
            let code = encoded
                .get(offset..end)
                .ok_or_else(|| KoreLabelDecodeError::Truncated {
                    encoded: encoded.to_owned(),
                })?;
            if code.contains('\'') {
                return Err(KoreLabelDecodeError::Truncated {
                    encoded: encoded.to_owned(),
                });
            }
            if let Ok(unit) = u16::from_str_radix(code, 16) {
                units.push(unit);
            } else if code != KEYWORD_CODE {
                let unit =
                    unit_for_mnemonic(code).ok_or_else(|| KoreLabelDecodeError::UnknownCode {
                        code: code.to_owned(),
                    })?;
                units.push(unit);
            }
            offset = end;
        }
    }
    if literal {
        Ok(output)
    } else {
        Err(KoreLabelDecodeError::Unterminated {
            encoded: encoded.to_owned(),
        })
    }
}

/// Encodes a K label name as a KORE symbol identifier (`Lbl` + [`encode_kore_ident`]).
#[must_use]
pub fn encode_kore_label(k_label: &str) -> String {
    format!("{LABEL_PREFIX}{}", encode_kore_ident(k_label))
}

/// Strictly decodes a KORE symbol name (with optional `Lbl` prefix) to its K label name.
///
/// # Errors
/// Returns [`KoreLabelDecodeError`] if the encoded body is malformed.
pub fn try_decode_kore_label(kore_symbol: &str) -> Result<String, KoreLabelDecodeError> {
    let body = kore_symbol.strip_prefix(LABEL_PREFIX).unwrap_or(kore_symbol);
    try_decode_kore_ident(body)
}

/// Decodes a K 7.1.337 KORE symbol name (with optional `Lbl` prefix) to its K label, falling back
/// to `kore_symbol` unchanged if the identifier is not a valid KORE encoding.
#[must_use]
pub fn decode_kore_label(kore_symbol: &str) -> String {
    try_decode_kore_label(kore_symbol).unwrap_or_else(|_| kore_symbol.to_owned())
}

// =============================================================================
// 4. Free variables (`freeVariables`)
// =============================================================================

/// Free element and set variables of a KORE [`Pattern`] in deterministic sorted order.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FreeVariables {
    /// Distinct free element variables sorted by `(kind, name, sort)`.
    pub element_vars: Vec<Variable>,
    /// Distinct free set variables sorted by `(kind, name, sort)`.
    pub set_vars: Vec<Variable>,
}

impl FreeVariables {
    /// Returns `true` when the pattern has no free variables (is ground).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.element_vars.is_empty() && self.set_vars.is_empty()
    }

    /// Returns all free variables in `(kind, name, sort)` order (element variables then set variables).
    #[must_use]
    pub fn all(&self) -> Vec<Variable> {
        let mut out = Vec::with_capacity(self.element_vars.len() + self.set_vars.len());
        out.extend(self.element_vars.iter().cloned());
        out.extend(self.set_vars.iter().cloned());
        out
    }
}

/// Collects all free element and set variables of `pattern` in deterministic sorted order.
///
/// Respects nested shadowing across `\exists`, `\forall`, `\mu`, and `\nu` binders, matching
/// variables by `(kind, name, sort)`. 100% iterative and stack-safe.
#[must_use]
pub fn free_variables(pattern: &Pattern) -> FreeVariables {
    enum Step<'a> {
        Enter(&'a Pattern),
        Leave(&'a Variable),
    }

    let mut element_set = BTreeSet::new();
    let mut set_set = BTreeSet::new();
    let mut bound: BTreeMap<(VariableKind, &str, &Sort), usize> = BTreeMap::new();
    let mut work = vec![Step::Enter(pattern)];
    let mut children = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            Step::Leave(var) => {
                let key = (var.kind, var.name.as_str(), &var.sort);
                if let Some(count) = bound.get_mut(&key) {
                    *count -= 1;
                    if *count == 0 {
                        bound.remove(&key);
                    }
                }
            }
            Step::Enter(node) => {
                match node {
                    Pattern::ElementVariable { name, sort } => {
                        let key = (VariableKind::Element, name.as_str(), sort);
                        if !bound.contains_key(&key) {
                            element_set.insert(Variable::element(name.clone(), sort.clone()));
                        }
                    }
                    Pattern::SetVariable { name, sort } => {
                        let key = (VariableKind::Set, name.as_str(), sort);
                        if !bound.contains_key(&key) {
                            set_set.insert(Variable::set(name.clone(), sort.clone()));
                        }
                    }
                    Pattern::Exists { variable, .. }
                    | Pattern::Forall { variable, .. }
                    | Pattern::Mu { variable, .. }
                    | Pattern::Nu { variable, .. } => {
                        let key = (variable.kind, variable.name.as_str(), &variable.sort);
                        *bound.entry(key).or_default() += 1;
                        work.push(Step::Leave(variable));
                    }
                    _ => {}
                }
                children.clear();
                node.direct_children(&mut children);
                for &child in children.iter().rev() {
                    work.push(Step::Enter(child));
                }
            }
        }
    }

    FreeVariables {
        element_vars: element_set.into_iter().collect(),
        set_vars: set_set.into_iter().collect(),
    }
}

// =============================================================================
// 5. Structural first difference (`kastFirstDifference` + KORE `Pattern` diff)
// =============================================================================

/// First structural mismatch between two [`KastTerm`] trees in pre-order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KastDifference {
    /// Child-index path from the root to the first differing node (`[]` for root mismatch).
    pub path: Vec<usize>,
    /// Subterm from the left tree at `path`.
    pub left: KastTerm,
    /// Subterm from the right tree at `path`.
    pub right: KastTerm,
}

/// Finds the first pre-order structural mismatch between two [`KastTerm`] trees, or `None` when
/// they are structurally identical.
///
/// 100% iterative and stack-safe on arbitrarily deep trees.
#[must_use]
pub fn kast_first_difference(a: &KastTerm, b: &KastTerm) -> Option<KastDifference> {
    let mut pending = vec![(Vec::new(), a, b)];
    while let Some((path, left, right)) = pending.pop() {
        match (left, right) {
            (
                KastTerm::Token {
                    value: lv,
                    sort: ls,
                },
                KastTerm::Token {
                    value: rv,
                    sort: rs,
                },
            ) => {
                if lv != rv || ls != rs {
                    return Some(KastDifference {
                        path,
                        left: left.clone(),
                        right: right.clone(),
                    });
                }
            }
            (
                KastTerm::Apply {
                    label: ll,
                    args: la,
                },
                KastTerm::Apply {
                    label: rl,
                    args: ra,
                },
            ) => {
                if ll != rl || la.len() != ra.len() {
                    return Some(KastDifference {
                        path,
                        left: left.clone(),
                        right: right.clone(),
                    });
                }
                for (step, (lc, rc)) in la.iter().zip(ra.iter()).enumerate().rev() {
                    let mut child_path = Vec::with_capacity(path.len() + 1);
                    child_path.extend_from_slice(&path);
                    child_path.push(step);
                    pending.push((child_path, lc, rc));
                }
            }
            (KastTerm::Token { .. }, KastTerm::Apply { .. })
            | (KastTerm::Apply { .. }, KastTerm::Token { .. }) => {
                return Some(KastDifference {
                    path,
                    left: left.clone(),
                    right: right.clone(),
                });
            }
        }
    }
    None
}

/// First structural mismatch between two KORE [`Pattern`] trees in pre-order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PatternDifference {
    /// Child-index path from the root to the first differing node (`[]` for root mismatch).
    pub path: Vec<usize>,
    /// Subpattern from the left tree at `path`.
    pub left: Pattern,
    /// Subpattern from the right tree at `path`.
    pub right: Pattern,
}

/// Finds the first pre-order structural mismatch between two KORE [`Pattern`] trees, or `None`
/// when they are structurally identical.
///
/// 100% iterative and stack-safe on arbitrarily deep trees.
#[must_use]
pub fn pattern_first_difference(a: &Pattern, b: &Pattern) -> Option<PatternDifference> {
    let mut pending = vec![(Vec::new(), a, b)];
    let mut left_children = Vec::new();
    let mut right_children = Vec::new();
    while let Some((path, left, right)) = pending.pop() {
        if !left.shallow_eq(right) {
            return Some(PatternDifference {
                path,
                left: left.clone(),
                right: right.clone(),
            });
        }
        left_children.clear();
        right_children.clear();
        left.direct_children(&mut left_children);
        right.direct_children(&mut right_children);
        if left_children.len() != right_children.len() {
            return Some(PatternDifference {
                path,
                left: left.clone(),
                right: right.clone(),
            });
        }
        for (step, (&lc, &rc)) in left_children
            .iter()
            .zip(right_children.iter())
            .enumerate()
            .rev()
        {
            let mut child_path = Vec::with_capacity(path.len() + 1);
            child_path.extend_from_slice(&path);
            child_path.push(step);
            pending.push((child_path, lc, rc));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kast_bridge::ALL_KORE_SYNTAX_SYMBOLS;
    use crate::parser::{parse_definition, parse_pattern, parse_sentence};

    #[test]
    fn sentences_equal_renumbers_generated_vars_and_drops_selected_attrs() {
        let gen_a = parse_sentence(
            r#"axiom{} \equals{SortS{}, SortS{}}(Var'Unds'Gen12:SortS{}, Var'Unds'Gen4:SortS{}) [label{}("a")]"#,
        )
        .expect("a parses");
        let gen_b = parse_sentence(
            r#"axiom{} \equals{SortS{}, SortS{}}(Var'Unds'Gen0:SortS{}, Var'Unds'Gen99:SortS{}) [label{}("b")]"#,
        )
        .expect("b parses");
        let gen_same = parse_sentence(
            r#"axiom{} \equals{SortS{}, SortS{}}(Var'Unds'Gen0:SortS{}, Var'Unds'Gen0:SortS{}) [label{}("a")]"#,
        )
        .expect("c parses");
        let named_xy = parse_sentence(
            r"axiom{} \equals{SortS{}, SortS{}}(VarX:SortS{}, VarY:SortS{}) []",
        )
        .expect("d parses");
        let named_yx = parse_sentence(
            r"axiom{} \equals{SortS{}, SortS{}}(VarY:SortS{}, VarX:SortS{}) []",
        )
        .expect("e parses");

        assert!(!kore_sentences_equal(&gen_a, &gen_b));
        assert!(kore_sentences_equal_modulo(&gen_a, &gen_b, &["label"]));
        assert!(!kore_sentences_equal_modulo(&gen_a, &gen_same, &["label"]));
        assert!(!kore_sentences_equal(&named_xy, &named_yx));

        assert!(
            kore_sentences_equal_str(
                r"axiom{} \exists{SortS{}}(Var'Unds'Gen7:SortS{}, Var'Unds'Gen7:SortS{}) []",
                r"axiom{} \exists{SortS{}}(Var'Unds'Gen42:SortS{}, Var'Unds'Gen42:SortS{}) []",
            )
            .expect("str eq succeeds")
        );
        assert!(kore_sentences_equal_str("not valid kore", "axiom{} X:S []").is_err());
    }

    #[test]
    fn replace_attributes_preserves_bytes_and_validates_targets() {
        let source = concat!(
            "// leading comment\n",
            "[source{}(\"orig\")]\n",
            "module M\n",
            "  /* sort comment */\n",
            "  sort SortS{} []\n",
            "  symbol f{}(SortS{}) : SortS{} [functional{}()]\n",
            "  axiom{} f{}(X:SortS{}) [label{}(\"ax\")]\n",
            "endmodule [main{}()]\n",
        );

        let new_attrs = Attributes(vec![parse_pattern(r#"hook{}("CUSTOM")"#).expect("attr parses")]);
        let edited = replace_kore_attributes(
            source,
            Some("M"),
            Some(SentenceSelector::Named {
                kind: Some(SentenceKind::Sort),
                name: "SortS".to_owned(),
            }),
            &new_attrs,
        )
        .expect("replace succeeds");
        assert!(edited.contains("// leading comment\n"));
        assert!(edited.contains("/* sort comment */\n"));
        assert!(edited.contains(r#"sort SortS{} [hook{}("CUSTOM")]"#));
        assert!(edited.contains("symbol f{}(SortS{}) : SortS{} [functional{}()]"));

        let def_edited =
            replace_kore_attributes(source, None, None, &Attributes::new()).expect("def edit");
        assert!(def_edited.starts_with("// leading comment\n[]\nmodule M"));

        let mod_edited =
            replace_kore_attributes(source, Some("M"), None, &Attributes::new()).expect("mod edit");
        assert!(mod_edited.ends_with("endmodule []\n"));

        let multi = replace_kore_attributes_many(
            source,
            &[
                AttributeEdit {
                    target: AttributeTarget::Sentence {
                        module: "M".to_owned(),
                        sentence: SentenceSelector::Index(2),
                    },
                    attributes: Attributes::new(),
                },
                AttributeEdit {
                    target: AttributeTarget::Definition,
                    attributes: Attributes::new(),
                },
            ],
        )
        .expect("multi edit");
        assert!(multi.contains("axiom{} f{}(X:SortS{}) []"));

        // AST version matches spliced parse.
        let mut ast_def = parse_definition(source).expect("parses");
        replace_definition_attributes(
            &mut ast_def,
            &[
                AttributeEdit {
                    target: AttributeTarget::Sentence {
                        module: "M".to_owned(),
                        sentence: SentenceSelector::Index(2),
                    },
                    attributes: Attributes::new(),
                },
                AttributeEdit {
                    target: AttributeTarget::Definition,
                    attributes: Attributes::new(),
                },
            ],
        )
        .expect("ast edit");
        assert_eq!(ast_def, parse_definition(&multi).expect("reparses"));

        // Error cases: missing module, missing sentence, repeated target.
        assert!(
            replace_kore_attributes(source, Some("NOWHERE"), None, &Attributes::new()).is_err()
        );
        assert!(
            replace_kore_attributes(
                source,
                Some("M"),
                Some(SentenceSelector::Index(99)),
                &Attributes::new()
            )
            .is_err()
        );
        assert!(
            replace_kore_attributes_many(
                source,
                &[
                    AttributeEdit {
                        target: AttributeTarget::Definition,
                        attributes: Attributes::new(),
                    },
                    AttributeEdit {
                        target: AttributeTarget::Definition,
                        attributes: Attributes::new(),
                    },
                ]
            )
            .is_err()
        );
    }

    #[test]
    fn decode_and_encode_kore_label_round_trips_all_mnemonics_and_syntax_symbols() {
        for &(kast_label, kore_symbol, _) in ALL_KORE_SYNTAX_SYMBOLS {
            assert_eq!(decode_kore_label(kore_symbol), kast_label);
            assert_eq!(encode_kore_label(kast_label), kore_symbol);
        }

        for &(unit, code) in &LABEL_MNEMONIC_TABLE {
            let s = String::from_utf16(&[unit]).expect("valid ASCII");
            let encoded = encode_kore_ident(&s);
            assert_eq!(encoded, format!("'{code}'"));
            assert_eq!(try_decode_kore_ident(&encoded).as_deref(), Ok(s.as_str()));
            assert_eq!(decode_kore_label(&encode_kore_label(&s)), s);
        }

        let tricky = [
            "_+_",
            "_|->_",
            "<generatedTop>-fragment",
            "module",
            "endmodule",
            "where",
            "claim",
            "a b",
            "#!",
            "éα",
            "😀",
            "\n\t",
            r#"\"$@^`~[]{}()<>?/:;,.+-*%&|!='#"#,
        ];
        for label in tricky {
            let encoded = encode_kore_label(label);
            assert_eq!(try_decode_kore_label(&encoded).as_deref(), Ok(label));
            assert_eq!(decode_kore_label(&encoded), label);
        }
        assert_eq!(decode_kore_label("inj"), "inj");
        assert_eq!(decode_kore_label("kseq"), "kseq");
        // Malformed falls back cleanly on decode_kore_label, errors on try_decode_kore_label.
        assert!(try_decode_kore_label("Lbl'Hash").is_err());
        assert!(try_decode_kore_label("Lbl'Ha'").is_err());
        assert!(try_decode_kore_label("Lbl'Zzzz'").is_err());
        assert!(try_decode_kore_label("Lbl'd83d'").is_err());
        assert_eq!(decode_kore_label("Lbl'Zzzz'"), "Lbl'Zzzz'");
    }

    #[test]
    fn free_variables_respects_shadowing_sort_distinction_and_deep_nesting() {
        let pat = parse_pattern(
            r"\and{SortS{}}(\exists{SortS{}}(X:SortInt{}, f{}(X:SortInt{}, X:SortBool{}, Y:SortInt{})), \mu{}(@S:SortS{}, g{}(@S:SortS{}, @Free:SortS{}, X:SortInt{})))",
        )
        .expect("parses");
        let fv = free_variables(&pat);
        assert_eq!(
            fv.element_vars,
            vec![
                Variable::element("X", Sort::concrete("SortBool")),
                Variable::element("X", Sort::concrete("SortInt")),
                Variable::element("Y", Sort::concrete("SortInt")),
            ]
        );
        assert_eq!(
            fv.set_vars,
            vec![Variable::set("@Free", Sort::concrete("SortS"))]
        );
        assert!(!fv.is_empty());

        let ground = parse_pattern(r#"\exists{SortS{}}(X:SortInt{}, f{}(X:SortInt{}, \dv{SortInt{}}("1")))"#)
            .expect("parses");
        assert!(free_variables(&ground).is_empty());

        // Deep 20k-node stack-safety check.
        let sort = Sort::concrete("SortS");
        let mut deep = Pattern::ElementVariable {
            name: Identifier::new("Free"),
            sort: sort.clone(),
        };
        for _ in 0..20_000 {
            deep = Pattern::Not {
                sort: sort.clone(),
                arg: Box::new(deep),
            };
        }
        let deep_fv = free_variables(&deep);
        assert_eq!(deep_fv.element_vars.len(), 1);
        assert_eq!(deep_fv.element_vars[0].name.as_str(), "Free");
    }

    #[test]
    fn kast_and_pattern_first_difference_report_exact_preorder_path() {
        let t1 = KastTerm::apply(
            "f",
            vec![
                KastTerm::apply("g", vec![KastTerm::token("1", "Int")]),
                KastTerm::apply("h", vec![KastTerm::token("a", "Id"), KastTerm::token("b", "Id")]),
            ],
        );
        let t2 = KastTerm::apply(
            "f",
            vec![
                KastTerm::apply("g", vec![KastTerm::token("1", "Int")]),
                KastTerm::apply("h", vec![KastTerm::token("a", "Id"), KastTerm::token("c", "Id")]),
            ],
        );
        assert_eq!(kast_first_difference(&t1, &t1), None);
        let diff = kast_first_difference(&t1, &t2).expect("must differ");
        assert_eq!(diff.path, vec![1, 1]);
        assert_eq!(diff.left, KastTerm::token("b", "Id"));
        assert_eq!(diff.right, KastTerm::token("c", "Id"));

        let p1 = parse_pattern(r#"f{}(a{}(), g{}(X:SortS{}, \dv{SortInt{}}("1")))"#).expect("p1");
        let p2 = parse_pattern(r#"f{}(a{}(), g{}(X:SortS{}, \dv{SortInt{}}("2")))"#).expect("p2");
        assert_eq!(pattern_first_difference(&p1, &p1), None);
        let pdiff = pattern_first_difference(&p1, &p2).expect("patterns differ");
        assert_eq!(pdiff.path, vec![1, 1]);
        assert_eq!(
            pdiff.left,
            parse_pattern(r#"\dv{SortInt{}}("1")"#).expect("dv1")
        );
        assert_eq!(
            pdiff.right,
            parse_pattern(r#"\dv{SortInt{}}("2")"#).expect("dv2")
        );

        // Deep 20k stack-safe comparison.
        let mut d1 = KastTerm::token("x", "Id");
        let mut d2 = KastTerm::token("y", "Id");
        for _ in 0..20_000 {
            d1 = KastTerm::apply("wrap", vec![d1]);
            d2 = KastTerm::apply("wrap", vec![d2]);
        }
        let deep_diff = kast_first_difference(&d1, &d2).expect("deep diff");
        assert_eq!(deep_diff.path.len(), 20_000);
        assert!(deep_diff.path.iter().all(|&step| step == 0));
    }

}
