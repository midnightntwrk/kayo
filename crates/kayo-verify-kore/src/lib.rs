#![forbid(unsafe_code)]
//! KORE verification adapter crate.
//!
//! Houses the lean KORE verification path needed by `kayo check` and `kayo kore`:
//! kompile boundary classification, corpus boundary indexing, `<answer>` end-shape validation,
//! and `end.toml` / `FLOW.toml` case derivation.

pub mod boundary;
pub mod boundary_index;
pub mod end_shape;
pub mod flow_derivation;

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
pub use end_shape::{
    EndShapeViolation, EndShapeViolationKind, KORE_ANSWER_SHAPE, end_shape_violation,
    end_shape_violation_finals, end_shape_violation_kore, kore_answer_shape_violation,
};
pub use flow_derivation::{
    DerivedEndRuling, EndTomlDerivationContext, KoreFlowDerivationProvider,
    build_ruling_from_end_toml, derive_cases_from_end_toml, load_kore_flow,
    load_kore_flow_with_cache, load_kore_flow_with_cas,
};
