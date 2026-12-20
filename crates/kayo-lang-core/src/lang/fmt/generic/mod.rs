#![forbid(unsafe_code)]
//! Topiary-inspired generic self-checking CST formatter for any user-defined [`CoreGrammar`].
//!
//! Organized into four cohesive submodules (`FMT-26`):
//! - `policy`: precompiled integer-indexed formatting policy (`CompiledFormatPolicy`, `ProdFormatInfo`).
//! - `coverage`: 2D formatter coverage accounting, `LR(1)` spacing boundaries, and mutant catalog.
//! - `engine`: flat-arena single-pass formatting engine (`GenericCstFormatter`).
//! - `pipeline`: self-checking, resilient, range, and cleanup entry points.

pub(crate) mod coverage;
pub(crate) mod engine;
pub(crate) mod pipeline;
pub(crate) mod policy;

pub use coverage::{
    DirectiveMask, FmtDirectiveKind, FmtTriviaShape, GenericFmtCoverage, GenericFmtMutantKind,
    SpacingTokenRole, applicable_directive_trivia_pairs, child_binding_directive,
    grammar_applicable_fmt_mutants, grammar_applicable_trivia_shapes,
    grammar_directive_trivia_pairs, grammar_formable_merge_hazards, grammar_format_directive_keys,
    grammar_lr_conflict_skeletons, grammar_lr_spacing_boundaries,
    grammar_observed_spacing_boundaries, grammar_observed_terminal_pairs,
    grammar_positive_resolved_conflicts, grammar_production_labels, reachable_terminal_pairs,
    scoped_node_directives, token_trivia_shapes,
};
pub(crate) use coverage::{observed_spacing_boundaries, reachable_lr_spacing_boundaries};
pub(crate) use engine::{
    format_grammar_cst_once, lint_arena_smashed_lines, verify_grammar_cst_idempotent,
};
pub use pipeline::{
    GenericFormatDetailed, expand_grammar_smashed_lines, format_grammar_range,
    format_grammar_resilient, format_grammar_source, format_grammar_source_detailed,
    format_grammar_source_detailed_with_lr_hits, format_grammar_source_with_lints,
    format_grammar_source_with_mutant, lint_grammar_smashed_lines,
    try_format_grammar_source_detailed_with_lr_hits,
};
pub(crate) use pipeline::{
    format_parsed_with_runtime, format_range_from_parsed, format_resilient_from_parsed,
};
pub use policy::{
    CompiledFormatPolicy, PF_BLOCK, PF_CHAIN, PF_EBNF_SEP, PF_INLINE, PF_LINE_NT, PF_SOFT_LINE,
    PF_STEERABLE, PF_TIGHT, ProdFormatInfo, cached_format_policy_for,
};
