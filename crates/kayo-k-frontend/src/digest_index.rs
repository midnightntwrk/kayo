//! Checkpointed streaming BLAKE3 index for exact incremental `kayo_kore::digest_definition`.
//!
//! The index mirrors KORE digest schema v2 (`kayo_kore::KORE_DIGEST_SCHEMA`): the definition
//! digest hashes the definition attributes, the module count, and the `digest_module` digest of
//! every module, so only the main module is streamed with sentence checkpoints while the other
//! modules contribute their precomputed module digests.

use blake3::Hasher;
use kayo_kore::digest::{
    DEFINITION_DIGEST_DOMAIN, KORE_DIGEST_SCHEMA, MODULE_DIGEST_DOMAIN, binder_kind_tag,
};
use kayo_kore::{
    Attributes, ContentDigest, Definition, Identifier, Pattern, Sentence, Sort, Variable,
    digest_module,
};
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;

#[cfg(not(target_arch = "wasm32"))]
use crate::lower::frontend_thread_pool;

const INDEXED_DIGEST_SCHEMA: u32 = 2;
const _: () = assert!(INDEXED_DIGEST_SCHEMA == KORE_DIGEST_SCHEMA);
const CHECKPOINT_STRIDE: usize = 128;
#[cfg(not(target_arch = "wasm32"))]
const PARALLEL_ENCODE_CHUNK: usize = 256;

#[derive(Debug)]
pub(crate) struct DefinitionDigestIndex {
    baseline_digest: ContentDigest,
    base_sentence_index: usize,
    tail_count: usize,
    definition_prefix: Hasher,
    checkpoints: Vec<Hasher>,
    flat_bytes: Vec<u8>,
    sent_offsets: Vec<usize>,
    module_suffix_bytes: Vec<u8>,
    definition_suffix_bytes: Vec<u8>,
}

impl DefinitionDigestIndex {
    #[expect(clippy::large_stack_frames, reason = "incremental BLAKE3 hasher state is stack-allocated once per build")]
    pub(crate) fn build(
        definition: &Definition,
        main_module_index: usize,
        base_sentence_index: usize,
        expected_baseline_digest: ContentDigest,
    ) -> Option<Self> {
        let main_mod = definition.modules.get(main_module_index)?;
        let base_idx = base_sentence_index.min(main_mod.sentences.len());
        let tail_sentences = &main_mod.sentences[base_idx..];
        let tail_count = tail_sentences.len();
        let mut pat_stack = Vec::with_capacity(64);

        let mut definition_buf = Vec::with_capacity(1024);
        encode_bytes(&mut definition_buf, DEFINITION_DIGEST_DOMAIN);
        encode_attributes(&mut definition_buf, &definition.attributes, &mut pat_stack);
        encode_len(&mut definition_buf, definition.modules.len());
        for module in &definition.modules[..main_module_index] {
            definition_buf.extend_from_slice(digest_module(module).as_bytes());
        }
        let mut definition_prefix = Hasher::new();
        definition_prefix.update(&definition_buf);

        let mut definition_suffix_bytes = Vec::with_capacity(32 * 4);
        for module in &definition.modules[main_module_index + 1..] {
            definition_suffix_bytes.extend_from_slice(digest_module(module).as_bytes());
        }

        let mut module_prefix_buf = Vec::with_capacity(64 * 1024);
        encode_bytes(&mut module_prefix_buf, MODULE_DIGEST_DOMAIN);
        encode_ident(&mut module_prefix_buf, &main_mod.name);
        encode_len(&mut module_prefix_buf, main_mod.sentences.len());
        for sentence in &main_mod.sentences[..base_idx] {
            encode_sentence(&mut module_prefix_buf, sentence, &mut pat_stack);
        }

        let mut module_suffix_bytes = Vec::with_capacity(128);
        encode_attributes(&mut module_suffix_bytes, &main_mod.attributes, &mut pat_stack);

        let (flat_bytes, sent_offsets) = encode_tail_sentences(tail_sentences);

        let mut hasher = Hasher::new();
        hasher.update(&module_prefix_buf);

        let checkpoint_count = tail_count.div_ceil(CHECKPOINT_STRIDE).max(1);
        let mut checkpoints = Vec::with_capacity(checkpoint_count);
        for block in 0..checkpoint_count {
            let start = block * CHECKPOINT_STRIDE;
            let end = ((block + 1) * CHECKPOINT_STRIDE).min(tail_count);
            checkpoints.push(hasher.clone());
            if start < end {
                hasher.update(&flat_bytes[sent_offsets[start]..sent_offsets[end]]);
            }
        }

        let index = Self {
            baseline_digest: expected_baseline_digest,
            base_sentence_index: base_idx,
            tail_count,
            definition_prefix,
            checkpoints,
            flat_bytes,
            sent_offsets,
            module_suffix_bytes,
            definition_suffix_bytes,
        };
        let computed = index.finish(hasher);
        if computed != expected_baseline_digest {
            return None;
        }
        Some(index)
    }

    fn finish(&self, mut module_hasher: Hasher) -> ContentDigest {
        module_hasher.update(&self.module_suffix_bytes);
        let main_module_digest = module_hasher.finalize();
        let mut definition_hasher = self.definition_prefix.clone();
        definition_hasher.update(main_module_digest.as_bytes());
        definition_hasher.update(&self.definition_suffix_bytes);
        ContentDigest::from_bytes(*definition_hasher.finalize().as_bytes())
    }

    pub(crate) fn digest_with_overrides(&self, sorted_overrides: &[(usize, &Sentence)]) -> Option<ContentDigest> {
        if sorted_overrides.is_empty() {
            return Some(self.baseline_digest);
        }
        let first_pos = sorted_overrides[0].0;
        if first_pos < self.base_sentence_index {
            return None;
        }
        let first_rel = first_pos - self.base_sentence_index;
        if first_rel >= self.tail_count {
            return None;
        }

        let block = first_rel / CHECKPOINT_STRIDE;
        let mut hasher = self.checkpoints[block].clone();
        let mut cursor = block * CHECKPOINT_STRIDE;
        let mut scratch = Vec::with_capacity(4096);
        let mut pat_stack = Vec::with_capacity(64);

        for &(sent_pos, sentence) in sorted_overrides {
            if sent_pos < self.base_sentence_index {
                return None;
            }
            let rel = sent_pos - self.base_sentence_index;
            if rel < cursor || rel >= self.tail_count {
                return None;
            }
            if rel > cursor {
                hasher.update(&self.flat_bytes[self.sent_offsets[cursor]..self.sent_offsets[rel]]);
            }
            scratch.clear();
            encode_sentence(&mut scratch, sentence, &mut pat_stack);
            hasher.update(&scratch);
            cursor = rel + 1;
        }

        if cursor < self.tail_count {
            hasher.update(
                &self.flat_bytes[self.sent_offsets[cursor]..self.sent_offsets[self.tail_count]],
            );
        }

        Some(self.finish(hasher))
    }
}

#[cfg(target_arch = "wasm32")]
fn encode_tail_sentences(sentences: &[Sentence]) -> (Vec<u8>, Vec<usize>) {
    encode_sentence_slice(sentences)
}

#[cfg(not(target_arch = "wasm32"))]
fn encode_tail_sentences(sentences: &[Sentence]) -> (Vec<u8>, Vec<usize>) {
    if sentences.len() < PARALLEL_ENCODE_CHUNK * 2 {
        return encode_sentence_slice(sentences);
    }

    let chunks: Vec<(Vec<u8>, Vec<usize>)> = if let Ok(pool) = frontend_thread_pool() {
        pool.install(|| {
            sentences
                .par_chunks(PARALLEL_ENCODE_CHUNK)
                .map(encode_sentence_slice)
                .collect()
        })
    } else {
        sentences
            .chunks(PARALLEL_ENCODE_CHUNK)
            .map(encode_sentence_slice)
            .collect()
    };

    let total_bytes: usize = chunks.iter().map(|(buf, _)| buf.len()).sum();
    let mut flat_bytes = Vec::with_capacity(total_bytes);
    let mut sent_offsets = Vec::with_capacity(sentences.len() + 1);
    sent_offsets.push(0);

    for (buf, rel_offsets) in chunks {
        let base_off = flat_bytes.len();
        flat_bytes.extend_from_slice(&buf);
        for &off in &rel_offsets[1..] {
            sent_offsets.push(base_off + off);
        }
    }

    (flat_bytes, sent_offsets)
}

fn encode_sentence_slice(sentences: &[Sentence]) -> (Vec<u8>, Vec<usize>) {
    let mut buf = Vec::with_capacity(sentences.len() * 512);
    let mut offsets = Vec::with_capacity(sentences.len() + 1);
    let mut pat_stack = Vec::with_capacity(64);
    offsets.push(0);
    for sentence in sentences {
        encode_sentence(&mut buf, sentence, &mut pat_stack);
        offsets.push(buf.len());
    }
    (buf, offsets)
}

#[inline]
fn encode_tag(buf: &mut Vec<u8>, tag: u8) {
    buf.push(tag);
}

#[inline]
fn encode_len(buf: &mut Vec<u8>, len: usize) {
    let len_u64 = u64::try_from(len).unwrap_or(u64::MAX);
    buf.extend_from_slice(&len_u64.to_le_bytes());
}

#[inline]
fn encode_bytes(buf: &mut Vec<u8>, bytes: &[u8]) {
    encode_len(buf, bytes.len());
    buf.extend_from_slice(bytes);
}

#[inline]
fn encode_str(buf: &mut Vec<u8>, text: &str) {
    encode_bytes(buf, text.as_bytes());
}

#[inline]
fn encode_ident(buf: &mut Vec<u8>, ident: &Identifier) {
    encode_str(buf, ident.as_str());
}

fn encode_ident_slice(buf: &mut Vec<u8>, idents: &[Identifier]) {
    encode_len(buf, idents.len());
    for ident in idents {
        encode_ident(buf, ident);
    }
}

fn encode_sort_slice(buf: &mut Vec<u8>, sorts: &[Sort]) {
    encode_len(buf, sorts.len());
    for sort in sorts {
        encode_sort(buf, sort);
    }
}

fn encode_attributes<'a>(
    buf: &mut Vec<u8>,
    attributes: &'a Attributes,
    pat_stack: &mut Vec<&'a Pattern>,
) {
    encode_len(buf, attributes.0.len());
    for attr in &attributes.0 {
        encode_pattern_exact(buf, attr, pat_stack);
    }
}

fn encode_sentence<'a>(
    buf: &mut Vec<u8>,
    sentence: &'a Sentence,
    pat_stack: &mut Vec<&'a Pattern>,
) {
    match sentence {
        Sentence::Import { module, attributes } => {
            encode_tag(buf, 0x10);
            encode_ident(buf, module);
            encode_attributes(buf, attributes, pat_stack);
        }
        Sentence::SortDecl {
            name,
            sort_vars,
            attributes,
        } => {
            encode_tag(buf, 0x11);
            encode_ident(buf, name);
            encode_ident_slice(buf, sort_vars);
            encode_attributes(buf, attributes, pat_stack);
        }
        Sentence::HookedSortDecl {
            name,
            sort_vars,
            attributes,
        } => {
            encode_tag(buf, 0x12);
            encode_ident(buf, name);
            encode_ident_slice(buf, sort_vars);
            encode_attributes(buf, attributes, pat_stack);
        }
        Sentence::SymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => {
            encode_tag(buf, 0x13);
            encode_ident(buf, symbol);
            encode_ident_slice(buf, sort_vars);
            encode_sort_slice(buf, arg_sorts);
            encode_sort(buf, result_sort);
            encode_attributes(buf, attributes, pat_stack);
        }
        Sentence::HookedSymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => {
            encode_tag(buf, 0x14);
            encode_ident(buf, symbol);
            encode_ident_slice(buf, sort_vars);
            encode_sort_slice(buf, arg_sorts);
            encode_sort(buf, result_sort);
            encode_attributes(buf, attributes, pat_stack);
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
            encode_tag(buf, 0x15);
            encode_ident(buf, alias);
            encode_ident_slice(buf, sort_vars);
            encode_sort_slice(buf, arg_sorts);
            encode_sort(buf, result_sort);
            encode_pattern_exact(buf, left, pat_stack);
            encode_pattern_exact(buf, right, pat_stack);
            encode_attributes(buf, attributes, pat_stack);
        }
        Sentence::Axiom {
            sort_vars,
            pattern,
            attributes,
        } => {
            encode_tag(buf, 0x16);
            encode_ident_slice(buf, sort_vars);
            encode_pattern_exact(buf, pattern, pat_stack);
            encode_attributes(buf, attributes, pat_stack);
        }
        Sentence::Claim {
            sort_vars,
            pattern,
            attributes,
        } => {
            encode_tag(buf, 0x17);
            encode_ident_slice(buf, sort_vars);
            encode_pattern_exact(buf, pattern, pat_stack);
            encode_attributes(buf, attributes, pat_stack);
        }
    }
}

#[inline]
fn encode_sort(buf: &mut Vec<u8>, sort: &Sort) {
    match sort {
        Sort::Variable(name) => {
            encode_tag(buf, 0x20);
            encode_ident(buf, name);
            return;
        }
        Sort::Actual { name, args } if args.is_empty() => {
            encode_tag(buf, 0x21);
            encode_ident(buf, name);
            encode_len(buf, 0);
            return;
        }
        Sort::Actual { .. } => {}
    }
    let mut stack = vec![sort];
    while let Some(node) = stack.pop() {
        match node {
            Sort::Variable(name) => {
                encode_tag(buf, 0x20);
                encode_ident(buf, name);
            }
            Sort::Actual { name, args } => {
                encode_tag(buf, 0x21);
                encode_ident(buf, name);
                encode_len(buf, args.len());
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
        }
    }
}

fn encode_pattern_exact<'a>(
    buf: &mut Vec<u8>,
    pattern: &'a Pattern,
    stack: &mut Vec<&'a Pattern>,
) {
    stack.clear();
    stack.push(pattern);
    while let Some(node) = stack.pop() {
        encode_pattern_head_exact(buf, node);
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

fn encode_pattern_head_exact(buf: &mut Vec<u8>, node: &Pattern) {
    match node {
        Pattern::ElementVariable { name, sort } => {
            encode_tag(buf, 0x30);
            encode_ident(buf, name);
            encode_sort(buf, sort);
        }
        Pattern::SetVariable { name, sort } => {
            encode_tag(buf, 0x31);
            encode_ident(buf, name);
            encode_sort(buf, sort);
        }
        Pattern::Exists { sort, variable, .. } => {
            encode_tag(buf, 0x3C);
            encode_sort(buf, sort);
            encode_binder(buf, variable);
        }
        Pattern::Forall { sort, variable, .. } => {
            encode_tag(buf, 0x3D);
            encode_sort(buf, sort);
            encode_binder(buf, variable);
        }
        Pattern::Mu { variable, .. } => {
            encode_tag(buf, 0x3E);
            encode_binder(buf, variable);
        }
        Pattern::Nu { variable, .. } => {
            encode_tag(buf, 0x3F);
            encode_binder(buf, variable);
        }
        other => encode_pattern_head_shared(buf, other),
    }
}

fn encode_binder(buf: &mut Vec<u8>, variable: &Variable) {
    encode_tag(buf, binder_kind_tag(variable.kind));
    encode_ident(buf, &variable.name);
    encode_sort(buf, &variable.sort);
}

fn encode_pattern_head_shared(buf: &mut Vec<u8>, node: &Pattern) {
    match node {
        Pattern::StringLiteral(value) => {
            encode_tag(buf, 0x32);
            encode_str(buf, value);
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => {
            encode_tag(buf, 0x33);
            encode_ident(buf, symbol);
            encode_sort_slice(buf, sort_args);
            encode_len(buf, args.len());
        }
        Pattern::DomainValue { sort, value } => {
            encode_tag(buf, 0x34);
            encode_sort(buf, sort);
            encode_str(buf, value);
        }
        Pattern::Top { sort } => {
            encode_tag(buf, 0x35);
            encode_sort(buf, sort);
        }
        Pattern::Bottom { sort } => {
            encode_tag(buf, 0x36);
            encode_sort(buf, sort);
        }
        Pattern::Not { sort, .. } => {
            encode_tag(buf, 0x37);
            encode_sort(buf, sort);
        }
        Pattern::And { sort, args } => {
            encode_tag(buf, 0x38);
            encode_sort(buf, sort);
            encode_len(buf, args.len());
        }
        Pattern::Or { sort, args } => {
            encode_tag(buf, 0x39);
            encode_sort(buf, sort);
            encode_len(buf, args.len());
        }
        Pattern::Implies { sort, .. } => {
            encode_tag(buf, 0x3A);
            encode_sort(buf, sort);
        }
        Pattern::Iff { sort, .. } => {
            encode_tag(buf, 0x3B);
            encode_sort(buf, sort);
        }
        other => encode_pattern_head_predicate_or_assoc(buf, other),
    }
}

fn encode_pattern_head_predicate_or_assoc(buf: &mut Vec<u8>, node: &Pattern) {
    match node {
        Pattern::Ceil {
            operand_sort,
            result_sort,
            ..
        } => {
            encode_tag(buf, 0x40);
            encode_sort(buf, operand_sort);
            encode_sort(buf, result_sort);
        }
        Pattern::Floor {
            operand_sort,
            result_sort,
            ..
        } => {
            encode_tag(buf, 0x41);
            encode_sort(buf, operand_sort);
            encode_sort(buf, result_sort);
        }
        Pattern::Equals {
            operand_sort,
            result_sort,
            ..
        } => {
            encode_tag(buf, 0x42);
            encode_sort(buf, operand_sort);
            encode_sort(buf, result_sort);
        }
        Pattern::In {
            operand_sort,
            result_sort,
            ..
        } => {
            encode_tag(buf, 0x43);
            encode_sort(buf, operand_sort);
            encode_sort(buf, result_sort);
        }
        Pattern::Next { sort, .. } => {
            encode_tag(buf, 0x44);
            encode_sort(buf, sort);
        }
        Pattern::Rewrites { sort, .. } => {
            encode_tag(buf, 0x45);
            encode_sort(buf, sort);
        }
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        } => {
            encode_tag(buf, 0x46);
            encode_ident(buf, symbol);
            encode_sort_slice(buf, sort_args);
            encode_len(buf, args.len());
        }
        Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => {
            encode_tag(buf, 0x47);
            encode_ident(buf, symbol);
            encode_sort_slice(buf, sort_args);
            encode_len(buf, args.len());
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;

    use super::DefinitionDigestIndex;
    use kayo_kore::{
        Definition, Pattern, Sentence, VariableKind, digest_definition, parse_definition,
        parse_sentence,
    };

    fn sample_definition() -> Definition {
        let mut src = String::from(
            r"[source{}()]
            module PRE
              sort S{} []
              symbol f{}(S{}) : S{} []
              axiom{} \mu{}(@X:S{}, @X:S{}) []
            endmodule []
            module MAIN
              import PRE []
              symbol g{}(S{}) : S{} []
",
        );
        for i in 0..300 {
            let _ = writeln!(
                src,
                "  axiom{{}} \\exists{{S{{}}}}(X:S{{}}, \\equals{{S{{}}, S{{}}}}(g{{}}(X:S{{}}), f{{}}(X:S{{}}))) [label{{}}(\"r{i}\")]"
            );
        }
        src.push_str(
            r"endmodule [main{}()]
            module POST
              import MAIN []
              axiom{} \nu{}(@Y:S{}, @Y:S{}) []
            endmodule []
",
        );
        parse_definition(&src).expect("sample definition parses")
    }

    #[test]
    fn index_reproduces_schema_v2_definition_digest() {
        let def = sample_definition();
        let expected = digest_definition(&def);
        let index = DefinitionDigestIndex::build(&def, 1, 2, expected)
            .expect("index must reproduce digest_definition byte stream");
        assert_eq!(index.digest_with_overrides(&[]), Some(expected));
    }

    #[test]
    fn index_overrides_match_full_redigest() {
        let def = sample_definition();
        let index = DefinitionDigestIndex::build(&def, 1, 2, digest_definition(&def))
            .expect("index builds");

        let replacement = parse_sentence(
            r#"axiom{} \forall{S{}}(Z:S{}, \equals{S{}, S{}}(g{}(Z:S{}), Z:S{})) [label{}("patched")]"#,
        )
        .expect("replacement parses");
        let late = parse_sentence(r#"axiom{} \top{S{}}() [label{}("late")]"#).expect("late parses");
        let overrides: Vec<(usize, &Sentence)> = vec![(5, &replacement), (250, &late)];

        let mut patched = def.clone();
        patched.modules[1].sentences[5] = replacement.clone();
        patched.modules[1].sentences[250] = late.clone();
        assert_eq!(
            index.digest_with_overrides(&overrides),
            Some(digest_definition(&patched))
        );
    }

    #[test]
    fn index_tracks_binder_kind_in_overrides() {
        let def = sample_definition();
        let index = DefinitionDigestIndex::build(&def, 1, 2, digest_definition(&def))
            .expect("index builds");
        let mut retyped = def.modules[1].sentences[10].clone();
        let Sentence::Axiom { pattern, .. } = &mut retyped else {
            panic!("expected axiom sentence");
        };
        let Pattern::Exists { variable, .. } = pattern.as_mut() else {
            panic!("expected existential axiom");
        };
        variable.kind = VariableKind::Set;
        assert_ne!(retyped, def.modules[1].sentences[10]);
        let mut patched = def.clone();
        patched.modules[1].sentences[10] = retyped.clone();
        let incremental = index
            .digest_with_overrides(&[(10, &retyped)])
            .expect("override in tail");
        assert_eq!(incremental, digest_definition(&patched));
        assert_ne!(incremental, digest_definition(&def));
    }

    #[test]
    fn stale_baseline_is_refused() {
        let def = sample_definition();
        let mut other = def.clone();
        other.modules[2].sentences.pop();
        assert!(DefinitionDigestIndex::build(&def, 1, 2, digest_definition(&other)).is_none());
    }
}
