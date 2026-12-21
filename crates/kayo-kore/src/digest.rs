//! Streaming BLAKE3 canonical digests over KORE AST structures with zero intermediate strings.

use std::fmt;

use blake3::Hasher as Blake3Hasher;
use serde::{Deserialize, Serialize};

use crate::ast::{
    Attributes, Definition, Identifier, Module, Pattern, Sentence, Sort, Variable, VariableKind,
};

struct Hasher {
    inner: Blake3Hasher,
    buf: [u8; 4096],
    pos: usize,
}

impl Hasher {
    #[inline]
    fn new() -> Self {
        Self {
            inner: Blake3Hasher::new(),
            buf: [0u8; 4096],
            pos: 0,
        }
    }

    #[inline]
    fn update(&mut self, bytes: &[u8]) {
        let len = bytes.len();
        if self.pos + len <= self.buf.len() {
            self.buf[self.pos..self.pos + len].copy_from_slice(bytes);
            self.pos += len;
            return;
        }
        if self.pos > 0 {
            self.inner.update(&self.buf[..self.pos]);
            self.pos = 0;
        }
        if len >= self.buf.len() {
            self.inner.update(bytes);
        } else {
            self.buf[..len].copy_from_slice(bytes);
            self.pos = len;
        }
    }

    #[inline]
    fn finalize(mut self) -> blake3::Hash {
        if self.pos > 0 {
            self.inner.update(&self.buf[..self.pos]);
        }
        self.inner.finalize()
    }
}

/// Fixed-width 256-bit content digest used across bundles, caches, and oracles.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
pub struct ContentDigest([u8; 32]);

impl ContentDigest {
    /// Constructs a digest from raw bytes.
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Returns the raw 32-byte digest.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Debug for ContentDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ContentDigest({self})")
    }
}

impl fmt::Display for ContentDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// Computes the BLAKE3 [`ContentDigest`] of an arbitrary byte slice.
#[must_use]
pub fn digest_bytes(bytes: &[u8]) -> ContentDigest {
    let hash = blake3::hash(bytes);
    ContentDigest::from_bytes(*hash.as_bytes())
}

/// Version of the canonical KORE digest byte schema.
///
/// Version 2 hashes the binder [`VariableKind`] of `\exists`, `\forall`, `\mu`, and `\nu`, matches
/// alpha-invariant binder occurrences on kind, name, and sort, and composes the definition digest
/// from per-module digests. Every cache key derived from a KORE digest should include this value.
pub const KORE_DIGEST_SCHEMA: u32 = 2;

/// Domain separator of [`digest_definition`] (schema [`KORE_DIGEST_SCHEMA`]).
pub const DEFINITION_DIGEST_DOMAIN: &[u8] = b"kayo-kore:v2:definition";
/// Domain separator of [`digest_module`] (schema [`KORE_DIGEST_SCHEMA`]).
pub const MODULE_DIGEST_DOMAIN: &[u8] = b"kayo-kore:v2:module";

/// Binder kind tag for [`VariableKind::Element`] in schema v2 binder heads.
pub const BINDER_KIND_ELEMENT_TAG: u8 = 0x50;
/// Binder kind tag for [`VariableKind::Set`] in schema v2 binder heads.
pub const BINDER_KIND_SET_TAG: u8 = 0x51;

/// Returns the schema v2 binder kind tag of `kind`.
#[must_use]
pub const fn binder_kind_tag(kind: VariableKind) -> u8 {
    match kind {
        VariableKind::Element => BINDER_KIND_ELEMENT_TAG,
        VariableKind::Set => BINDER_KIND_SET_TAG,
    }
}

/// Computes the canonical [`ContentDigest`] of a [`Definition`].
///
/// The digest covers the definition attributes, the module count, and the
/// [`digest_module`] digest of every module in order.
#[must_use]
pub fn digest_definition(definition: &Definition) -> ContentDigest {
    digest_definition_from_modules(
        &definition.attributes,
        definition.modules.iter().map(digest_module),
    )
}

/// Composes a definition digest from its attributes and the ordered [`digest_module`] digests of
/// its modules.
///
/// `digest_definition_from_modules(&d.attributes, d.modules.iter().map(digest_module))` equals
/// `digest_definition(&d)`, so callers may reuse cached module digests of unchanged modules.
#[must_use]
pub fn digest_definition_from_modules<I>(attributes: &Attributes, module_digests: I) -> ContentDigest
where
    I: IntoIterator<Item = ContentDigest>,
    I::IntoIter: ExactSizeIterator,
{
    let module_digests = module_digests.into_iter();
    let mut hasher = new_domain_hasher(DEFINITION_DIGEST_DOMAIN);
    let mut pat_stack = Vec::new();
    hash_attributes(&mut hasher, attributes, &mut pat_stack);
    hash_len(&mut hasher, module_digests.len());
    for digest in module_digests {
        hasher.update(digest.as_bytes());
    }
    finalize(hasher)
}

/// Streams a single [`Module`] directly into a domain-separated BLAKE3 hasher.
#[must_use]
pub fn digest_module(module: &Module) -> ContentDigest {
    let mut hasher = new_domain_hasher(MODULE_DIGEST_DOMAIN);
    let mut pat_stack = Vec::new();
    hash_module(&mut hasher, module, &mut pat_stack);
    finalize(hasher)
}

/// Streams a single [`Sentence`] directly into a domain-separated BLAKE3 hasher.
#[must_use]
pub fn digest_sentence(sentence: &Sentence) -> ContentDigest {
    let mut hasher = new_domain_hasher(b"kayo-kore:v2:sentence");
    let mut pat_stack = Vec::new();
    hash_sentence(&mut hasher, sentence, &mut pat_stack);
    finalize(hasher)
}

/// Streams a [`Pattern`] iteratively into a domain-separated BLAKE3 hasher (exact structure and variable names).
#[must_use]
pub fn digest_pattern(pattern: &Pattern) -> ContentDigest {
    let mut hasher = new_domain_hasher(b"kayo-kore:v2:pattern");
    let mut pat_stack = Vec::new();
    hash_pattern_exact(&mut hasher, pattern, &mut pat_stack);
    finalize(hasher)
}

/// Streams a [`Pattern`] iteratively into a domain-separated BLAKE3 hasher, canonically indexing
/// bound variables by de Bruijn depth so alpha-equivalent bound patterns produce identical digests.
///
/// A variable occurrence refers to a binder only when kind, name, and sort all agree; any other
/// occurrence is hashed as a free variable by name and sort.
#[must_use]
pub fn digest_pattern_alpha_invariant(pattern: &Pattern) -> ContentDigest {
    let mut hasher = new_domain_hasher(b"kayo-kore:v2:pattern-alpha");
    hash_pattern_alpha(&mut hasher, pattern);
    finalize(hasher)
}

/// Streams a [`Sort`] iteratively into a domain-separated BLAKE3 hasher.
#[must_use]
pub fn digest_sort(sort: &Sort) -> ContentDigest {
    let mut hasher = new_domain_hasher(b"kayo-kore:v2:sort");
    hash_sort(&mut hasher, sort);
    finalize(hasher)
}

fn new_domain_hasher(domain: &[u8]) -> Hasher {
    let mut hasher = Hasher::new();
    hash_len(&mut hasher, domain.len());
    hasher.update(domain);
    hasher
}

fn finalize(hasher: Hasher) -> ContentDigest {
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

fn hash_tag(hasher: &mut Hasher, tag: u8) {
    hasher.update(&[tag]);
}

fn hash_len(hasher: &mut Hasher, len: usize) {
    let len_u64 = u64::try_from(len).unwrap_or(u64::MAX);
    hasher.update(&len_u64.to_le_bytes());
}

fn hash_str(hasher: &mut Hasher, text: &str) {
    hash_len(hasher, text.len());
    hasher.update(text.as_bytes());
}

fn hash_ident(hasher: &mut Hasher, ident: &Identifier) {
    hash_str(hasher, ident.as_str());
}

fn hash_ident_slice(hasher: &mut Hasher, idents: &[Identifier]) {
    hash_len(hasher, idents.len());
    for ident in idents {
        hash_ident(hasher, ident);
    }
}

fn hash_sort_slice(hasher: &mut Hasher, sorts: &[Sort]) {
    hash_len(hasher, sorts.len());
    for sort in sorts {
        hash_sort(hasher, sort);
    }
}

fn hash_attributes<'a>(
    hasher: &mut Hasher,
    attributes: &'a Attributes,
    pat_stack: &mut Vec<&'a Pattern>,
) {
    hash_len(hasher, attributes.0.len());
    for attr in &attributes.0 {
        hash_pattern_exact(hasher, attr, pat_stack);
    }
}

fn hash_module<'a>(
    hasher: &mut Hasher,
    module: &'a Module,
    pat_stack: &mut Vec<&'a Pattern>,
) {
    hash_ident(hasher, &module.name);
    hash_len(hasher, module.sentences.len());
    for sentence in &module.sentences {
        hash_sentence(hasher, sentence, pat_stack);
    }
    hash_attributes(hasher, &module.attributes, pat_stack);
}

fn hash_sentence<'a>(
    hasher: &mut Hasher,
    sentence: &'a Sentence,
    pat_stack: &mut Vec<&'a Pattern>,
) {
    match sentence {
        Sentence::Import { module, attributes } => {
            hash_tag(hasher, 0x10);
            hash_ident(hasher, module);
            hash_attributes(hasher, attributes, pat_stack);
        }
        Sentence::SortDecl {
            name,
            sort_vars,
            attributes,
        } => {
            hash_tag(hasher, 0x11);
            hash_ident(hasher, name);
            hash_ident_slice(hasher, sort_vars);
            hash_attributes(hasher, attributes, pat_stack);
        }
        Sentence::HookedSortDecl {
            name,
            sort_vars,
            attributes,
        } => {
            hash_tag(hasher, 0x12);
            hash_ident(hasher, name);
            hash_ident_slice(hasher, sort_vars);
            hash_attributes(hasher, attributes, pat_stack);
        }
        Sentence::SymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => {
            hash_tag(hasher, 0x13);
            hash_ident(hasher, symbol);
            hash_ident_slice(hasher, sort_vars);
            hash_sort_slice(hasher, arg_sorts);
            hash_sort(hasher, result_sort);
            hash_attributes(hasher, attributes, pat_stack);
        }
        Sentence::HookedSymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => {
            hash_tag(hasher, 0x14);
            hash_ident(hasher, symbol);
            hash_ident_slice(hasher, sort_vars);
            hash_sort_slice(hasher, arg_sorts);
            hash_sort(hasher, result_sort);
            hash_attributes(hasher, attributes, pat_stack);
        }
        Sentence::AliasDecl {
            alias,
            sort_vars,
            arg_sorts,
            result_sort,
            left,
            right,
            attributes,
        } => {
            hash_tag(hasher, 0x15);
            hash_ident(hasher, alias);
            hash_ident_slice(hasher, sort_vars);
            hash_sort_slice(hasher, arg_sorts);
            hash_sort(hasher, result_sort);
            hash_pattern_exact(hasher, left, pat_stack);
            hash_pattern_exact(hasher, right, pat_stack);
            hash_attributes(hasher, attributes, pat_stack);
        }
        Sentence::Axiom {
            sort_vars,
            pattern,
            attributes,
        } => {
            hash_tag(hasher, 0x16);
            hash_ident_slice(hasher, sort_vars);
            hash_pattern_exact(hasher, pattern, pat_stack);
            hash_attributes(hasher, attributes, pat_stack);
        }
        Sentence::Claim {
            sort_vars,
            pattern,
            attributes,
        } => {
            hash_tag(hasher, 0x17);
            hash_ident_slice(hasher, sort_vars);
            hash_pattern_exact(hasher, pattern, pat_stack);
            hash_attributes(hasher, attributes, pat_stack);
        }
    }
}

#[inline]
fn hash_sort(hasher: &mut Hasher, sort: &Sort) {
    match sort {
        Sort::Variable(name) => {
            hash_tag(hasher, 0x20);
            hash_ident(hasher, name);
            return;
        }
        Sort::Actual { name, args } if args.is_empty() => {
            hash_tag(hasher, 0x21);
            hash_ident(hasher, name);
            hash_len(hasher, 0);
            return;
        }
        Sort::Actual { .. } => {}
    }
    let mut stack = vec![sort];
    while let Some(node) = stack.pop() {
        match node {
            Sort::Variable(name) => {
                hash_tag(hasher, 0x20);
                hash_ident(hasher, name);
            }
            Sort::Actual { name, args } => {
                hash_tag(hasher, 0x21);
                hash_ident(hasher, name);
                hash_len(hasher, args.len());
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
        }
    }
}

fn hash_pattern_exact<'a>(
    hasher: &mut Hasher,
    pattern: &'a Pattern,
    stack: &mut Vec<&'a Pattern>,
) {
    stack.clear();
    stack.push(pattern);
    while let Some(node) = stack.pop() {
        hash_pattern_head_exact(hasher, node);
        match node {
            Pattern::ElementVariable { .. }
            | Pattern::SetVariable { .. }
            | Pattern::StringLiteral(_)
            | Pattern::DomainValue { .. }
            | Pattern::Top { .. }
            | Pattern::Bottom { .. } => {}
            Pattern::Application { args, .. }
            | Pattern::And { args, .. }
            | Pattern::Or { args, .. }
            | Pattern::LeftAssoc { args, .. }
            | Pattern::RightAssoc { args, .. } => {
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
            Pattern::Not { arg, .. }
            | Pattern::Ceil { arg, .. }
            | Pattern::Floor { arg, .. }
            | Pattern::Next { arg, .. } => stack.push(arg),
            Pattern::Exists { body, .. }
            | Pattern::Forall { body, .. }
            | Pattern::Mu { body, .. }
            | Pattern::Nu { body, .. } => stack.push(body),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. }
            | Pattern::Rewrites { left, right, .. } => {
                stack.push(right);
                stack.push(left);
            }
        }
    }
}

fn hash_pattern_head_exact(hasher: &mut Hasher, node: &Pattern) {
    match node {
        Pattern::ElementVariable { name, sort } => {
            hash_tag(hasher, 0x30);
            hash_ident(hasher, name);
            hash_sort(hasher, sort);
        }
        Pattern::SetVariable { name, sort } => {
            hash_tag(hasher, 0x31);
            hash_ident(hasher, name);
            hash_sort(hasher, sort);
        }
        Pattern::Exists { sort, variable, .. } => {
            hash_tag(hasher, 0x3C);
            hash_sort(hasher, sort);
            hash_binder_exact(hasher, variable);
        }
        Pattern::Forall { sort, variable, .. } => {
            hash_tag(hasher, 0x3D);
            hash_sort(hasher, sort);
            hash_binder_exact(hasher, variable);
        }
        Pattern::Mu { variable, .. } => {
            hash_tag(hasher, 0x3E);
            hash_binder_exact(hasher, variable);
        }
        Pattern::Nu { variable, .. } => {
            hash_tag(hasher, 0x3F);
            hash_binder_exact(hasher, variable);
        }
        other => hash_pattern_head_shared(hasher, other),
    }
}

fn hash_binder_exact(hasher: &mut Hasher, variable: &Variable) {
    hash_tag(hasher, binder_kind_tag(variable.kind));
    hash_ident(hasher, &variable.name);
    hash_sort(hasher, &variable.sort);
}

fn hash_binder_alpha(hasher: &mut Hasher, variable: &Variable) {
    hash_tag(hasher, binder_kind_tag(variable.kind));
    hash_sort(hasher, &variable.sort);
}

type AlphaBinder<'a> = (VariableKind, &'a str, &'a Sort);

fn hash_pattern_alpha(hasher: &mut Hasher, pattern: &Pattern) {
    enum Step<'a> {
        Enter(&'a Pattern),
        LeaveBinder,
    }

    let mut stack = vec![Step::Enter(pattern)];
    let mut binders: Vec<AlphaBinder<'_>> = Vec::new();
    let mut children = Vec::new();

    while let Some(step) = stack.pop() {
        match step {
            Step::LeaveBinder => {
                let _ = binders.pop();
            }
            Step::Enter(node) => {
                let pushed_binder = match node {
                    Pattern::ElementVariable { name, sort } => {
                        hash_tag(hasher, 0x30);
                        hash_var_occurrence(hasher, &binders, VariableKind::Element, name, sort);
                        hash_sort(hasher, sort);
                        false
                    }
                    Pattern::SetVariable { name, sort } => {
                        hash_tag(hasher, 0x31);
                        hash_var_occurrence(hasher, &binders, VariableKind::Set, name, sort);
                        hash_sort(hasher, sort);
                        false
                    }
                    Pattern::Exists { sort, variable, .. }
                    | Pattern::Forall { sort, variable, .. } => {
                        let tag = if matches!(node, Pattern::Exists { .. }) {
                            0x3C
                        } else {
                            0x3D
                        };
                        hash_tag(hasher, tag);
                        hash_sort(hasher, sort);
                        hash_binder_alpha(hasher, variable);
                        binders.push((variable.kind, variable.name.as_str(), &variable.sort));
                        true
                    }
                    Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
                        let tag = if matches!(node, Pattern::Mu { .. }) {
                            0x3E
                        } else {
                            0x3F
                        };
                        hash_tag(hasher, tag);
                        hash_binder_alpha(hasher, variable);
                        binders.push((variable.kind, variable.name.as_str(), &variable.sort));
                        true
                    }
                    other => {
                        hash_pattern_head_shared(hasher, other);
                        false
                    }
                };
                if pushed_binder {
                    stack.push(Step::LeaveBinder);
                }
                children.clear();
                node.direct_children(&mut children);
                for &child in children.iter().rev() {
                    stack.push(Step::Enter(child));
                }
            }
        }
    }
}

fn hash_var_occurrence(
    hasher: &mut Hasher,
    binders: &[AlphaBinder<'_>],
    kind: VariableKind,
    name: &Identifier,
    sort: &Sort,
) {
    if let Some(depth) = binders.iter().rev().position(|&(b_kind, b_name, b_sort)| {
        b_kind == kind && b_name == name.as_str() && b_sort == sort
    }) {
        hash_tag(hasher, 0xF0);
        hash_len(hasher, depth);
    } else {
        hash_tag(hasher, 0xF1);
        hash_ident(hasher, name);
    }
}

fn hash_pattern_head_shared(hasher: &mut Hasher, node: &Pattern) {
    match node {
        Pattern::StringLiteral(value) => {
            hash_tag(hasher, 0x32);
            hash_str(hasher, value);
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => {
            hash_tag(hasher, 0x33);
            hash_ident(hasher, symbol);
            hash_sort_slice(hasher, sort_args);
            hash_len(hasher, args.len());
        }
        Pattern::DomainValue { sort, value } => {
            hash_tag(hasher, 0x34);
            hash_sort(hasher, sort);
            hash_str(hasher, value);
        }
        Pattern::Top { sort } => {
            hash_tag(hasher, 0x35);
            hash_sort(hasher, sort);
        }
        Pattern::Bottom { sort } => {
            hash_tag(hasher, 0x36);
            hash_sort(hasher, sort);
        }
        Pattern::Not { sort, .. } => {
            hash_tag(hasher, 0x37);
            hash_sort(hasher, sort);
        }
        Pattern::And { sort, args } => {
            hash_tag(hasher, 0x38);
            hash_sort(hasher, sort);
            hash_len(hasher, args.len());
        }
        Pattern::Or { sort, args } => {
            hash_tag(hasher, 0x39);
            hash_sort(hasher, sort);
            hash_len(hasher, args.len());
        }
        Pattern::Implies { sort, .. } => {
            hash_tag(hasher, 0x3A);
            hash_sort(hasher, sort);
        }
        Pattern::Iff { sort, .. } => {
            hash_tag(hasher, 0x3B);
            hash_sort(hasher, sort);
        }
        other => hash_pattern_head_predicate_or_assoc(hasher, other),
    }
}

fn hash_pattern_head_predicate_or_assoc(hasher: &mut Hasher, node: &Pattern) {
    match node {
        Pattern::Ceil {
            operand_sort,
            result_sort,
            ..
        } => {
            hash_tag(hasher, 0x40);
            hash_sort(hasher, operand_sort);
            hash_sort(hasher, result_sort);
        }
        Pattern::Floor {
            operand_sort,
            result_sort,
            ..
        } => {
            hash_tag(hasher, 0x41);
            hash_sort(hasher, operand_sort);
            hash_sort(hasher, result_sort);
        }
        Pattern::Equals {
            operand_sort,
            result_sort,
            ..
        } => {
            hash_tag(hasher, 0x42);
            hash_sort(hasher, operand_sort);
            hash_sort(hasher, result_sort);
        }
        Pattern::In {
            operand_sort,
            result_sort,
            ..
        } => {
            hash_tag(hasher, 0x43);
            hash_sort(hasher, operand_sort);
            hash_sort(hasher, result_sort);
        }
        Pattern::Next { sort, .. } => {
            hash_tag(hasher, 0x44);
            hash_sort(hasher, sort);
        }
        Pattern::Rewrites { sort, .. } => {
            hash_tag(hasher, 0x45);
            hash_sort(hasher, sort);
        }
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        } => {
            hash_tag(hasher, 0x46);
            hash_ident(hasher, symbol);
            hash_sort_slice(hasher, sort_args);
            hash_len(hasher, args.len());
        }
        Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => {
            hash_tag(hasher, 0x47);
            hash_ident(hasher, symbol);
            hash_sort_slice(hasher, sort_args);
            hash_len(hasher, args.len());
        }
        _ => {}
    }
}

#[cfg(test)]
mod v2_tests {
    use super::{
        DEFINITION_DIGEST_DOMAIN, KORE_DIGEST_SCHEMA, MODULE_DIGEST_DOMAIN, digest_definition,
        digest_definition_from_modules, digest_module, digest_pattern,
        digest_pattern_alpha_invariant,
    };
    use crate::ast::{Pattern, Sort, Variable, VariableKind};
    use crate::parser::{parse_definition, parse_pattern};

    #[expect(clippy::unnecessary_box_returns, reason = "helper constructs boxed AST field directly for test patterns")]
    fn top(sort: &Sort) -> Box<Pattern> {
        Box::new(Pattern::Top { sort: sort.clone() })
    }

    #[expect(clippy::unnecessary_box_returns, reason = "helper constructs boxed AST field directly for test patterns")]
    fn with_kind(kind: VariableKind, name: &str, sort: &Sort) -> Box<Variable> {
        Box::new(Variable {
            kind,
            name: name.into(),
            sort: sort.clone(),
        })
    }

    fn binder_pair(make: impl Fn(Box<Variable>) -> Pattern) -> (Pattern, Pattern) {
        let s = Sort::concrete("S");
        (
            make(with_kind(VariableKind::Element, "X", &s)),
            make(with_kind(VariableKind::Set, "X", &s)),
        )
    }

    #[test]
    fn schema_version_and_domains_are_v2() {
        assert_eq!(KORE_DIGEST_SCHEMA, 2);
        assert!(DEFINITION_DIGEST_DOMAIN.starts_with(b"kayo-kore:v2:"));
        assert!(MODULE_DIGEST_DOMAIN.starts_with(b"kayo-kore:v2:"));
    }

    #[test]
    fn binder_variable_kind_is_hashed_for_every_binder() {
        let s = Sort::concrete("S");
        let cases = [
            binder_pair(|variable| Pattern::Exists {
                sort: s.clone(),
                variable,
                body: top(&s),
            }),
            binder_pair(|variable| Pattern::Forall {
                sort: s.clone(),
                variable,
                body: top(&s),
            }),
            binder_pair(|variable| Pattern::Mu {
                variable,
                body: top(&s),
            }),
            binder_pair(|variable| Pattern::Nu {
                variable,
                body: top(&s),
            }),
        ];
        for (element, set) in &cases {
            assert_ne!(element, set);
            assert_ne!(digest_pattern(element), digest_pattern(set), "{element:?}");
            assert_ne!(
                digest_pattern_alpha_invariant(element),
                digest_pattern_alpha_invariant(set),
                "{element:?}"
            );
        }
    }

    #[test]
    fn alpha_invariant_binders_match_on_sort() {
        let bound_same_sort_x =
            parse_pattern(r"\exists{S{}}(X:A{}, f{}(X:A{}))").expect("pattern parses");
        let bound_same_sort_y =
            parse_pattern(r"\exists{S{}}(Y:A{}, f{}(Y:A{}))").expect("pattern parses");
        assert_eq!(
            digest_pattern_alpha_invariant(&bound_same_sort_x),
            digest_pattern_alpha_invariant(&bound_same_sort_y)
        );

        let free_other_sort_x =
            parse_pattern(r"\exists{S{}}(X:A{}, f{}(X:B{}))").expect("pattern parses");
        let free_other_sort_y =
            parse_pattern(r"\exists{S{}}(Y:A{}, f{}(Y:B{}))").expect("pattern parses");
        assert_ne!(
            digest_pattern_alpha_invariant(&free_other_sort_x),
            digest_pattern_alpha_invariant(&free_other_sort_y),
            "occurrences at a different sort are free variables and must keep their names"
        );
        assert_ne!(
            digest_pattern_alpha_invariant(&bound_same_sort_x),
            digest_pattern_alpha_invariant(&free_other_sort_x)
        );

        let shadow_inner =
            parse_pattern(r"\exists{S{}}(X:A{}, \exists{S{}}(X:B{}, f{}(X:A{})))")
                .expect("pattern parses");
        let shadow_renamed =
            parse_pattern(r"\exists{S{}}(Y:A{}, \exists{S{}}(Z:B{}, f{}(Y:A{})))")
                .expect("pattern parses");
        assert_eq!(
            digest_pattern_alpha_invariant(&shadow_inner),
            digest_pattern_alpha_invariant(&shadow_renamed),
            "an inner binder at another sort must not capture an outer-sorted occurrence"
        );
    }

    #[test]
    fn definition_digest_composes_module_digests_in_order() {
        let def = parse_definition(
            r"[a{}()]
            module A sort S{} [] endmodule []
            module B import A [] axiom{} \mu{}(@X:S{}, @X:S{}) [] endmodule []
            module C import B [] endmodule [main{}()]",
        )
        .expect("definition parses");
        let composed =
            digest_definition_from_modules(&def.attributes, def.modules.iter().map(digest_module));
        assert_eq!(digest_definition(&def), composed);

        let mut swapped = def.clone();
        swapped.modules.swap(1, 2);
        assert_ne!(digest_definition(&def), digest_definition(&swapped));

        let mut no_attrs = def.clone();
        no_attrs.attributes.0.clear();
        assert_ne!(digest_definition(&def), digest_definition(&no_attrs));
    }
}
