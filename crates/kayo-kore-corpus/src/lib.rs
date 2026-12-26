#![forbid(unsafe_code)]
//! KORE-in-K corpus tooling crate.
//!
//! Houses KORE-in-K corpus boundary classification, ruling catalogue validation, expected-end
//! coherence checking, `kore-k*.toml` control generation, KORE equivalence transforms, structural
//! census, and `end.toml` case derivation outside `kayo`'s core engine crates.

pub mod census;
pub mod commands;
pub mod control_gen;
pub mod end_coherence;
pub mod ruling_index;

pub use kayo_kore_transforms as transforms;
pub use kayo_verify_kore::{boundary, boundary_index, end_shape, flow_derivation};

pub use boundary::{
    BoundaryClause, BoundaryConventions, BoundaryFact, BoundaryReason as CoreBoundaryReason,
    BoundaryRepair, BoundaryVerdict as CoreBoundaryVerdict, CongruenceApartCounts, Erratum,
    HeldOpen, KompileBoundaryReport, RepairKind, Silence, StatedFact, StatedFactAxiom,
    kompile_boundary, stated_fact_axioms,
};
pub use boundary_index::{
    BoundaryDiff, BoundaryDiffEntry, BoundaryEntry, BoundaryIndexOptions, BoundaryReason,
    BoundarySnapshot, BoundaryVerdict, RuledEntry, RuledReason, compute_boundary_snapshot,
    diff_boundary_snapshots, evaluate_boundary,
};
pub use census::{
    DirectoryCensusEntry, DirectoryKoreCensus, KoreCensus, extract_kore_census,
    extract_kore_census_str,
};
pub use commands::{
    BoundaryCommandOptions, CoherenceCommandOptions, CorpusCommandError, ExpectCommandOptions,
    RulingsCommandOptions, group_coherence_violations, run_boundary, run_coherence, run_expect,
    run_kore_census, run_kore_transform, run_rulings,
};
pub use control_gen::{
    BoundaryExpectDisagreement, ControlExpectGenerator, ControlGenChange, ControlGenOptions,
    ControlGenReport, regenerate_control_expect_files,
    regenerate_control_expect_files_with_options,
};
pub use end_coherence::{
    CoherencePolicy, CoherenceReport, CoherenceRule, CoherenceViolation,
    CorpusCoherenceDocumentFailure, CorpusCoherenceKind, CorpusCoherenceReport, EndSpec,
    HypothesisRow, OpennessKind, OpennessVerdict, ReadingsTable, check_control_end,
    check_control_end_source, check_control_openness, check_corpus_coherence,
    check_finals_coherence, check_malformed_end, check_malformed_end_source,
    evaluate_control_openness, infer_pattern_sort, is_entry_id, is_entry_or_part_id, is_point_id,
    is_reading_id, is_ticket_name, validate_end_table,
};
pub use end_shape::{
    EndShapeViolation, EndShapeViolationKind, end_shape_violation, end_shape_violation_finals,
    end_shape_violation_kore,
};
pub use flow_derivation::{
    DerivedEndRuling, EndTomlDerivationContext, KoreFlowDerivationProvider,
    build_ruling_from_end_toml, derive_cases_from_end_toml, load_kore_flow,
    load_kore_flow_with_cache, load_kore_flow_with_cas,
};
pub use ruling_index::{
    CatalogueEntry, CatalogueFault, CatalogueFaultCause, CatalogueValidationReport, ChangedRuling,
    CitationCheckInputs, CitationCheckReport, CitationCheckStats, CitationIndex, CitationSite,
    CitationSiteKind, CitationViolation, CitationViolationKind, DependentRuling, EntryKind,
    ResolvedCitation,
    ResolvedCitationKind, RulingCatalogue, RulingChangeKind, RulingDigest, RulingDigestSnapshot,
    RulingIndexError, RulingIndexOptions, RulingSnapshotEntry, RulingStatus, SpecCompileTarget,
    StaleEvidenceReport, StaleStamp, StampVerificationReport, blake3_hex, canonical_json_from_toml,
    check_citations, collect_definition_labels, compute_ruling_digest,
    compute_ruling_digest_from_file, compute_ruling_digest_from_toml_str, detect_stale_evidence,
    load_and_validate_catalogue, sha256_hex, verify_stamps_against_catalogue,
};
pub use transforms::{
    DEFAULT_UNUSED_DECL_COUNT, KoreTransform, KoreTransformConfig, TransformedDefinition,
    TransformedPair, all_kore_transforms, apply_kore_transform, apply_kore_transform_pair,
    apply_kore_transform_pair_text, apply_kore_transform_pair_text_with_config,
    apply_kore_transform_pair_with_config, apply_kore_transform_text,
    apply_kore_transform_with_config, compose_sort_renamings, rename_sorts_in_pattern,
};
