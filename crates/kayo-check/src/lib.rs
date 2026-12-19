#![forbid(unsafe_code)]
//! Obligation, mutation, comparison, coverage, and property-checking engine.

pub mod cas;
pub mod corpus;
pub mod coverage;
pub mod flow_gate;
pub mod lockfile;
pub mod model;
pub mod mutation;

pub use cas::{
    ActiveKeySource, ArtifactKind, CAS_BLOB_SCHEMA_VERSION, CAS_REF_SCHEMA_VERSION, CasLease,
    CasStore, GC_REPORT_SCHEMA, GC_REPORT_SCHEMA_VERSION, GcOptions, GcReport, StoredBlob,
    atomic_write, compute_blob_digest, compute_blob_digest_with_refs, current_exe_digest,
    parse_digest_hex,
};
pub use corpus::{
    CitationConfig, CorpusManifest, CorpusSection, DEFAULT_DEFINITION_FILE,
    DEFAULT_EXPECTATION_FILES, DEFAULT_PROGRAM_FILES, DiscoveredCase, DiscoveryRule,
    KastLoadOutcome, ManifestCheck, ManifestJudgeMode, ManifestJudgePolicy, ManifestProjection,
    ManifestProjectionKind, ManifestProperty, SpecSection, discover_corpus_cases,
    parse_definition_fast, parse_evaluator_id, parse_program_pattern_fast,
};
pub use coverage::{
    AssumptionViolationKind, COVERAGE_SUMMARY_SCHEMA, COVERAGE_SUMMARY_SCHEMA_VERSION,
    CoverageModel, CoveragePolicyViolation, CoverageReport, CoverageSnapshot, DelegationPolicy,
    PackageCoverageSummary, RuleCoverageEntry, RuleKind, RuleMetadata, RuleStatus,
};
pub use flow_gate::{
    AnswerKind, AnswerTerm, BoundaryStatus, CaseGateOutcome, CaseInput, CompiledFlowSpec,
    DEFAULT_PER_WORKER_MIB, DEFAULT_RESERVE_RAM_GIB, DEFAULT_WORK_FACTOR, DeclaredEnd,
    DerivedBoundaryLedger, DerivedEndMeta, Determination, EndSourceDeriver, FlowBoundaryRequest,
    FlowBudgetConfig, FlowCase, FlowConfig, FlowDerivationProvider, FlowGateOptions,
    FlowGateReport, FlowProjection, FlowRunConfig, FlowSpecConfig, InconclusiveBaselineSummary,
    KAYO_WORKERS_ENV, KillClass, MutantGateOutcome, MutantKillContext, MutantKillWitness,
    MutationGateOptions, MutationGateReport, MutationResolutionReport, Obligation, Relation,
    ResolvedMutationEntry, RuledWhy, Ruling, RulingEnd, RulingJudgment, RulingPattern,
    RulingPredicate, SameTheoryFinding, SameTheoryPair, SortHookMap, StructuralDiff, Subject,
    Waiver, WaiverKind, answer_matches_ruling, answer_matches_ruling_with_hooks,
    answer_term_from_native, available_worker_count, classify_mutant_kill,
    classify_mutant_kill_with_context, compare_answer_terms, compare_answer_terms_with_hooks,
    compute_worker_count, digest_flow_gate_report, flow_run_cache_key, is_conditioned_answer,
    is_residual_answer, judge_answer_against_ruling, judge_answer_against_ruling_with_hooks,
    normalize_answer_term, parse_ground_answer, parse_kore_via_earley_to_kast,
    parse_kore_with_syntax_fallback,
    parse_proc_meminfo_available_mib, parse_ruling_pattern, parse_ruling_predicate,
    read_linux_mem_available_mib, resolve_flow_mutations, resolve_profile_case,
    resolve_worker_count, resolve_worker_count_from_inputs, run_flow_gate, run_flow_mutations,
    same_theory_answers_agree, same_theory_answers_agree_with_hooks,
    same_theory_answers_agree_with_mode, same_theory_answers_agree_with_options,
    verify_mutation_patch_parity,
};
pub use lockfile::{
    CaseHint, HINTS_SCHEMA_VERSION, HintsFile, LOCKFILE_SCHEMA_VERSION, LockDiff, LockSectionDiff,
    LockVerdictEntry, Lockfile, ReachableAssumptions,
};
pub use model::{
    ArtifactStore, CHECK_SUMMARY_SCHEMA, CHECK_SUMMARY_SCHEMA_VERSION, CHECK_WORKER_STACK_BYTES,
    CaseId, CheckDefinition, CheckError, CheckEvidence, CheckSummary, EvaluatorId,
    EvaluatorMismatch, JudgeMode, JudgePolicy, MetamorphicRelation, MutantOutcome, ProjectedValue,
    Projection, ProjectionKind, PropertyCheck, PropertyEvidence, PropertyViolation, RunArtifact,
    SpecId, Verdict, VerdictKind, check_thread_pool, evaluate_check, evaluate_property,
    gate_passed,
};
pub use mutation::{
    DEFAULT_MUTATION_FILE, MutationCatalog, MutationCatalogStats, MutationEdit,
    MutationExpectation, MutationInsert, MutationKind, MutationParseFailure, MutationParseReport,
    MutationSpec, parse_check_flow_mutations, parse_check_mutations_with_workspace,
};
