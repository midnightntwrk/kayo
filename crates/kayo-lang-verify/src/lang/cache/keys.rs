//! Canonical CAS inputs. Every field is required, including explicit absences.

#![deny(unused_variables)]

use super::{CacheKey, ToolchainId, update_len_prefixed};
use crate::lang::compare::CompareLeg;
use crate::lang::core_eval::NormativeLimits;
use kayo_kore::ContentDigest;
use std::borrow::Cow;
use std::collections::BTreeMap;

/// Presence-tagged optional part: `[0]` when absent, `[1] ‖ bytes` when present.
fn tagged(value: Option<&[u8]>) -> Vec<u8> {
    value.map_or_else(
        || vec![0],
        |bytes| {
            let mut out = Vec::with_capacity(bytes.len() + 1);
            out.push(1);
            out.extend_from_slice(bytes);
            out
        },
    )
}

/// External tools whose identity can change a cached outcome.
///
/// A key hashes only the [`ToolchainId`] tool fields it names,
/// so upgrading Lean leaves `CoreEval` and native outcomes warm.
/// The executable digest and Kayo version fields are always hashed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ToolDeps(u8);

impl ToolDeps {
    /// In-process evaluation only.
    pub const NONE: Self = Self(0);
    /// `rustc -vV` identity.
    pub const RUSTC: Self = Self(1);
    /// Z3 solver version.
    pub const Z3: Self = Self(1 << 1);
    /// Lean 4 toolchain version.
    pub const LEAN: Self = Self(1 << 2);
    /// `kore-lean` checker digest.
    pub const KORE_LEAN: Self = Self(1 << 3);
    /// Every external tool, for outcomes of unknown provenance.
    pub const ALL: Self = Self(Self::RUSTC.0 | Self::Z3.0 | Self::LEAN.0 | Self::KORE_LEAN.0);

    /// Tools needed by either set.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Whether every tool in `other` is in `self`.
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    /// Tools a backend leg runs.
    #[must_use]
    pub const fn for_leg(leg: CompareLeg) -> Self {
        match leg {
            CompareLeg::CoreEval | CompareLeg::Tooling => Self::NONE,
            CompareLeg::Symbolic => Self::Z3,
            CompareLeg::Native => Self::RUSTC,
            CompareLeg::Lean => Self::LEAN,
            CompareLeg::KoreLean => Self::KORE_LEAN,
        }
    }

    /// Union over comma-separated leg names; an unknown name depends on every tool.
    fn for_leg_names(names: &str) -> Self {
        names.split(',').fold(Self::NONE, |deps, name| {
            deps.union(CompareLeg::parse_name(name).map_or(Self::ALL, Self::for_leg))
        })
    }

    /// Erase the identities of tools outside this set.
    #[must_use]
    pub fn project(self, mut toolchain: ToolchainId) -> ToolchainId {
        for (tool, identity) in [
            (Self::RUSTC, &mut toolchain.rustc_version),
            (Self::Z3, &mut toolchain.z3_version),
            (Self::LEAN, &mut toolchain.lean_version),
            (Self::KORE_LEAN, &mut toolchain.kore_lean_digest),
        ] {
            if !self.contains(tool) {
                *identity = None;
            }
        }
        toolchain
    }
}

/// A typed key that names the external tools its outcome depends on.
pub trait ToolDependent {
    /// Tools whose identities the key hashes.
    #[must_use]
    fn tool_deps(&self) -> ToolDeps;
}

macro_rules! tool_deps {
    ($($ty:ty => |$key:pat_param| $deps:expr;)+) => {$(
        impl ToolDependent for $ty {
            fn tool_deps(&self) -> ToolDeps {
                let $key = self;
                $deps
            }
        }
    )+};
}

tool_deps! {
    SpecOutcomeKey<'_> => |k| ToolDeps::for_leg(k.leg);
    SpecCaseOutcomeKey<'_> => |k| ToolDeps::for_leg(k.leg);
    ObjectOutcomeKey<'_> => |k| ToolDeps::for_leg(k.leg);
    SelfTestOutcomeKey<'_> => |k| ToolDeps::for_leg(k.leg);
    LeanLiveProbeKey<'_> => |_| ToolDeps::LEAN;
    FuzzSummaryKey<'_> => |k| {
        ToolDeps::RUSTC.union(if k.lean_leg { ToolDeps::LEAN } else { ToolDeps::NONE })
    };
    OutcomeVectorSharedKey<'_> => |k| ToolDeps::for_leg(k.leg());
    FuzzRustChunkKey<'_> => |k| ToolDeps::for_leg(k.leg.leg());
    FuzzBatchKey<'_> => |k| ToolDeps::for_leg(k.leg);
    TransformProbeKey => |_| ToolDeps::NONE;
    GrammarGenBatchKey<'_> => |k| ToolDeps::for_leg(k.leg);
    GrammarGenSummaryKey<'_> => |k| ToolDeps::for_leg_names(k.legs_tag);
    LeanPackageAuditKey<'_> => |_| ToolDeps::LEAN;
    LeanReplayKey<'_> => |_| ToolDeps::LEAN;
    LeanObligationsKey<'_> => |_| ToolDeps::LEAN.union(ToolDeps::KORE_LEAN);
    MutantKillWitnessKey<'_> => |k| ToolDeps::for_leg_names(k.leg);
    MutantKillIndexKey<'_> => |k| ToolDeps::for_leg_names(k.leg);
    MutantCaseKillKey<'_> => |k| k.mutant.tool_deps();
    CuratedMutantCacheKey<'_> => |k| ToolDeps::for_leg_names(k.leg);
    AutoNonKillKey<'_> => |k| ToolDeps::for_leg_names(k.leg);
    SchemataHuntReceiptKey => |_| ToolDeps::RUSTC;
    CaseOutcomeWitnessKey<'_> => |_| ToolDeps::NONE;
    CaseRichCoverageKey<'_> => |_| ToolDeps::NONE;
    Fmt2dCoverageKey<'_> => |_| ToolDeps::NONE;
    Z3QueryOutcomeKey<'_> => |_| ToolDeps::Z3;
    Z3LawVerdictKey<'_> => |_| ToolDeps::Z3;
    Z3RuleWindowKey<'_> => |_| ToolDeps::Z3;
    LeanRefineVerdictKey<'_> => |_| ToolDeps::LEAN;
    CampaignReceiptKey<'_> => |_| ToolDeps::NONE;
    CampaignLatestKey<'_> => |_| ToolDeps::NONE;
}

impl ToolDependent for OutcomeBatchKey<'_> {
    fn tool_deps(&self) -> ToolDeps {
        match self {
            Self::Spec(k) => k.tool_deps(),
            Self::Object(k) => k.tool_deps(),
            Self::SelfTests(k) => k.tool_deps(),
            Self::LeanLive(k) => k.tool_deps(),
            Self::FuzzRust(k) => k.tool_deps(),
            Self::FuzzBatch(k) => k.tool_deps(),
            Self::GrammarGen(k) => k.tool_deps(),
            Self::Transform(k) => k.tool_deps(),
        }
    }
}

/// A typed key that encodes itself as one [`CacheKey`].
pub trait TypedCacheKey: ToolDependent {
    /// Encode every field under the tools the key depends on.
    #[must_use]
    fn cache_key(&self, toolchain: ToolchainId) -> CacheKey;
}

macro_rules! typed_cache_keys {
    ($($ty:ty),+ $(,)?) => {$(
        impl TypedCacheKey for $ty {
            fn cache_key(&self, toolchain: ToolchainId) -> CacheKey {
                self.to_cache_key(toolchain)
            }
        }
    )+};
}

typed_cache_keys! {
    SpecOutcomeKey<'_>,
    SpecCaseOutcomeKey<'_>,
    ObjectOutcomeKey<'_>,
    SelfTestOutcomeKey<'_>,
    LeanLiveProbeKey<'_>,
    FuzzSummaryKey<'_>,
    FuzzRustChunkKey<'_>,
    FuzzBatchKey<'_>,
    TransformProbeKey,
    GrammarGenBatchKey<'_>,
    GrammarGenSummaryKey<'_>,
    LeanPackageAuditKey<'_>,
    LeanReplayKey<'_>,
    LeanObligationsKey<'_>,
    MutantKillWitnessKey<'_>,
    MutantKillIndexKey<'_>,
    MutantCaseKillKey<'_>,
    CuratedMutantCacheKey<'_>,
    AutoNonKillKey<'_>,
    SchemataHuntReceiptKey,
    CaseOutcomeWitnessKey<'_>,
    CaseRichCoverageKey<'_>,
    Fmt2dCoverageKey<'_>,
    Z3QueryOutcomeKey<'_>,
    Z3LawVerdictKey<'_>,
    Z3RuleWindowKey<'_>,
    LeanRefineVerdictKey<'_>,
    CampaignReceiptKey<'_>,
    CampaignLatestKey<'_>,
    OutcomeBatchKey<'_>,
}

macro_rules! namespace {
    ($domain:literal, $schema:literal) => {
        /// CAS reference namespace.
        pub const DOMAIN: &'static str = $domain;
        /// Version of the input contract and stored envelope.
        pub const SCHEMA: u16 = $schema;
    };
}

/// A vector batch projected onto one backend.
#[derive(Clone, Copy)]
pub struct SpecOutcomeKey<'a> {
    /// Selected backend.
    pub leg: CompareLeg,
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Ordered tests and reachable queries.
    pub resolved_digest: blake3::Hash,
    /// Manifest vector driver.
    pub driver: &'a str,
    /// Hook providers and limits.
    pub hooks_digest: &'a str,
    /// Legacy oracle configuration tag (zero when absent).
    pub oracle_timeout_secs: u64,
    /// Effective vector timeout after environment overrides.
    pub timeout_secs: u64,
    /// KORE evaluation budget.
    pub budget: u64,
    /// Normative limits of each selected vector in execution order.
    pub limits: &'a [NormativeLimits],
    /// Selected vector sources in execution order.
    pub sources: &'a [&'a str],
}

impl SpecOutcomeKey<'_> {
    namespace!("hillclimb-spec", 4);

    /// Encode the batch, keeping each source a separate part.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            leg,
            base_digest,
            resolved_digest,
            driver,
            hooks_digest,
            oracle_timeout_secs,
            timeout_secs,
            budget,
            limits,
            sources,
        } = *self;
        let oracle = oracle_timeout_secs.to_le_bytes();
        let timeout = timeout_secs.to_le_bytes();
        let budget = budget.to_le_bytes();
        let limits: Vec<u8> = limits
            .iter()
            .flat_map(NormativeLimits::canonical_bytes)
            .collect();
        let mut parts: Vec<&[u8]> = vec![
            leg.as_str().as_bytes(),
            base_digest.as_bytes(),
            resolved_digest.as_bytes(),
            driver.as_bytes(),
            hooks_digest.as_bytes(),
            &oracle,
            &timeout,
            &budget,
            &limits,
        ];
        parts.extend(sources.iter().map(|s| s.as_bytes()));
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &parts,
        )
    }
}

impl<'a> SpecOutcomeKey<'a> {
    /// Keys of the individual vectors of this batch, in execution order.
    ///
    /// `case_digests` replaces `resolved_digest`: each entry covers one test and every query.
    /// Returns `None` unless `case_digests`, `limits` and `sources` have the same length.
    #[must_use]
    pub fn cases(&self, case_digests: &[blake3::Hash]) -> Option<Vec<SpecCaseOutcomeKey<'a>>> {
        let SpecOutcomeKey {
            leg,
            base_digest,
            resolved_digest: _,
            driver,
            hooks_digest,
            oracle_timeout_secs,
            timeout_secs,
            budget,
            limits,
            sources,
        } = *self;
        if case_digests.len() != limits.len() || limits.len() != sources.len() {
            return None;
        }
        let rows = case_digests.iter().zip(limits).zip(sources);
        Some(
            rows.map(|((&case_digest, &limits), &source)| SpecCaseOutcomeKey {
                leg,
                base_digest,
                case_digest,
                driver,
                hooks_digest,
                oracle_timeout_secs,
                timeout_secs,
                budget,
                limits,
                source,
            })
            .collect(),
        )
    }
}

/// One vector projected onto one backend, independent of the vectors that share its batch.
#[derive(Clone, Copy)]
pub struct SpecCaseOutcomeKey<'a> {
    /// Selected backend.
    pub leg: CompareLeg,
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Resolved test and every query of the specification.
    pub case_digest: blake3::Hash,
    /// Manifest vector driver.
    pub driver: &'a str,
    /// Hook providers and limits.
    pub hooks_digest: &'a str,
    /// Legacy oracle configuration tag (zero when absent).
    pub oracle_timeout_secs: u64,
    /// Effective vector timeout after environment overrides.
    pub timeout_secs: u64,
    /// KORE evaluation budget.
    pub budget: u64,
    /// Normative limits of the vector.
    pub limits: NormativeLimits,
    /// Vector source.
    pub source: &'a str,
}

impl SpecCaseOutcomeKey<'_> {
    namespace!("hillclimb-spec-case", 1);

    /// Encode every validity input of one vector.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            leg,
            base_digest,
            case_digest,
            driver,
            hooks_digest,
            oracle_timeout_secs,
            timeout_secs,
            budget,
            limits,
            source,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                leg.as_str().as_bytes(),
                base_digest.as_bytes(),
                case_digest.as_bytes(),
                driver.as_bytes(),
                hooks_digest.as_bytes(),
                &oracle_timeout_secs.to_le_bytes(),
                &timeout_secs.to_le_bytes(),
                &budget.to_le_bytes(),
                &limits.canonical_bytes(),
                source.as_bytes(),
            ],
        )
    }
}

/// One independently elaborated object.
#[derive(Clone, Copy)]
pub struct ObjectOutcomeKey<'a> {
    /// Selected backend.
    pub leg: CompareLeg,
    /// Exact source before elaboration.
    pub source: &'a str,
    /// An explicit timeout selects the direct KORE runner.
    pub oracle_timeout_secs: Option<u64>,
    /// Effective timeout after environment overrides.
    pub timeout_secs: u64,
    /// KORE evaluation budget.
    pub budget: u64,
}

impl ObjectOutcomeKey<'_> {
    namespace!("hillclimb-object", 3);

    /// Distinguish the default path from an explicit zero timeout.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            leg,
            source,
            oracle_timeout_secs,
            timeout_secs,
            budget,
        } = *self;
        let oracle = oracle_timeout_secs.map(u64::to_le_bytes);
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                leg.as_str().as_bytes(),
                source.as_bytes(),
                oracle.as_slice().as_flattened(),
                &timeout_secs.to_le_bytes(),
                &budget.to_le_bytes(),
            ],
        )
    }
}

/// All specification self-tests on one backend.
#[derive(Clone, Copy)]
pub struct SelfTestOutcomeKey<'a> {
    /// Selected backend.
    pub leg: CompareLeg,
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Ordered tests and reachable queries.
    pub resolved_digest: blake3::Hash,
    /// Hook providers and limits.
    pub hooks_digest: &'a str,
    /// Effective timeout after environment overrides.
    pub timeout_secs: u64,
    /// KORE evaluation budget.
    pub budget: u64,
}

impl SelfTestOutcomeKey<'_> {
    namespace!("hillclimb-self-tests", 2);

    /// Encode the resolved self-test batch.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            leg,
            base_digest,
            resolved_digest,
            hooks_digest,
            timeout_secs,
            budget,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                leg.as_str().as_bytes(),
                base_digest.as_bytes(),
                resolved_digest.as_bytes(),
                hooks_digest.as_bytes(),
                &timeout_secs.to_le_bytes(),
                &budget.to_le_bytes(),
            ],
        )
    }
}

/// Live Lean probe for the first test or the empty batch.
#[derive(Clone, Copy)]
pub struct LeanLiveProbeKey<'a> {
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Probe and reachable queries.
    pub resolved_digest: blake3::Hash,
    /// Hook providers and limits.
    pub hooks_digest: &'a str,
}

impl LeanLiveProbeKey<'_> {
    namespace!("hillclimb-spec-lean-live", 2);

    /// Encode the Lean probe.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            base_digest,
            resolved_digest,
            hooks_digest,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                CompareLeg::Lean.as_str().as_bytes(),
                base_digest.as_bytes(),
                resolved_digest.as_bytes(),
                hooks_digest.as_bytes(),
            ],
        )
    }
}

/// Differential fuzz summary over every input that determines it.
#[derive(Clone, Copy)]
pub struct FuzzSummaryKey<'a> {
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Specification evaluator.
    pub eval_fn: &'a str,
    /// Active generator seed.
    pub seed: u64,
    /// Kayo language tables used by formatter checks.
    pub tables_digest: [u8; 32],
    /// Whether the Lean leg participates (requested by the plan and available).
    pub lean_leg: bool,
    /// Hook providers and limits, including the empty set.
    pub hooks_digest: &'a str,
}

impl FuzzSummaryKey<'_> {
    namespace!("hillclimb-fuzz-summary", 4);

    /// Encode the full fuzz campaign identity, naming the effective legs.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            base_digest,
            eval_fn,
            seed,
            tables_digest,
            lean_leg,
            hooks_digest,
        } = *self;
        let legs: &[u8] = if lean_leg {
            b"native,lean"
        } else {
            b"native"
        };
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v1:fuzz-summary-key\0",
                base_digest.as_bytes(),
                eval_fn.as_bytes(),
                &seed.to_le_bytes(),
                &tables_digest,
                legs,
                hooks_digest.as_bytes(),
            ],
        )
    }
}

/// Inputs shared by every generated vector evaluated natively against the specification.
///
/// Each vector is keyed separately, so neither the seed nor the batch size is part of the
/// identity: a vector's outcome must not depend on which other vectors share its batch.
#[derive(Clone, Copy)]
pub struct FuzzSpecVectorSharedKey<'a> {
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Specification evaluator.
    pub eval_fn: &'a str,
    /// Hook providers and limits, including the empty set.
    pub hooks_digest: &'a str,
}

impl FuzzSpecVectorSharedKey<'_> {
    namespace!("hillclimb-fuzz-spec", 4);

    fn shared_digest(&self) -> blake3::Hash {
        let Self {
            base_digest,
            eval_fn,
            hooks_digest,
        } = *self;
        let mut hasher = blake3::Hasher::new();
        for part in [
            CompareLeg::Native.as_str().as_bytes(),
            base_digest.as_bytes(),
            eval_fn.as_bytes(),
            hooks_digest.as_bytes(),
        ] {
            update_len_prefixed(&mut hasher, part);
        }
        hasher.finalize()
    }
}

/// Only these domains store one persistable backend outcome per vector.
#[derive(Clone, Copy)]
pub enum OutcomeVectorSharedKey<'a> {
    /// Generated specification inputs.
    FuzzSpec(FuzzSpecVectorSharedKey<'a>),
}

impl OutcomeVectorSharedKey<'_> {
    /// CAS reference namespace of every vector key.
    #[must_use]
    pub const fn domain(&self) -> &'static str {
        match self {
            Self::FuzzSpec(_) => FuzzSpecVectorSharedKey::DOMAIN,
        }
    }

    /// Version of the input contract and stored envelope.
    #[must_use]
    pub const fn schema(&self) -> u16 {
        match self {
            Self::FuzzSpec(_) => FuzzSpecVectorSharedKey::SCHEMA,
        }
    }

    /// Backend that produces the outcomes.
    #[must_use]
    pub const fn leg(&self) -> CompareLeg {
        match self {
            Self::FuzzSpec(_) => CompareLeg::Native,
        }
    }

    /// One key per vector: the shared-input digest followed by the exact vector bytes.
    #[must_use]
    pub fn vector_keys(&self, toolchain: &ToolchainId, vectors: &[&[u8]]) -> Vec<CacheKey> {
        let shared = match self {
            Self::FuzzSpec(k) => k.shared_digest(),
        };
        let toolchain = self.tool_deps().project(toolchain.clone());
        vectors
            .iter()
            .map(|&vector| {
                CacheKey::from_parts(
                    self.domain(),
                    self.schema(),
                    toolchain.clone(),
                    &[shared.as_bytes(), vector],
                )
            })
            .collect()
    }
}

/// Backends with a bundled Rust differential fuzz cache.
#[derive(Clone, Copy)]
pub enum FuzzRustLeg {
    /// Native compilation.
    Native,
    /// Lean compilation.
    Lean,
}

impl FuzzRustLeg {
    /// Backend to execute for this namespace.
    #[must_use]
    pub const fn leg(self) -> CompareLeg {
        match self {
            Self::Native => CompareLeg::Native,
            Self::Lean => CompareLeg::Lean,
        }
    }
}

/// A bundle of generated Rust-side tests.
#[derive(Clone, Copy)]
pub struct FuzzRustChunkKey<'a> {
    /// Determines both namespace and payload leg.
    pub leg: FuzzRustLeg,
    /// Elaborated bundle digest.
    pub bundle_digest: &'a str,
    /// Active generator seed.
    pub seed: u64,
    /// Zero-based bundle index.
    pub chunk_index: u64,
}

impl FuzzRustChunkKey<'_> {
    /// Native reference namespace.
    pub const NATIVE_DOMAIN: &'static str = "hillclimb-fuzz-rust-native";
    /// Lean reference namespace.
    pub const LEAN_DOMAIN: &'static str = "hillclimb-fuzz-rust-lean";
    /// Both backends use the same input layout.
    pub const SCHEMA: u16 = 2;

    /// Encode the bundle for the selected backend.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            leg,
            bundle_digest,
            seed,
            chunk_index,
        } = *self;
        let domain = match leg {
            FuzzRustLeg::Native => Self::NATIVE_DOMAIN,
            FuzzRustLeg::Lean => Self::LEAN_DOMAIN,
        };
        CacheKey::from_parts(
            domain,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                leg.leg().as_str().as_bytes(),
                bundle_digest.as_bytes(),
                &seed.to_le_bytes(),
                &chunk_index.to_le_bytes(),
            ],
        )
    }
}

/// Generated fuzz probes evaluated on one backend, identified by probe content instead of seed.
#[derive(Clone, Copy)]
pub struct FuzzBatchKey<'a> {
    /// Selected backend.
    pub leg: CompareLeg,
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Specification evaluator.
    pub eval_fn: &'a str,
    /// Hook providers and limits, including the empty set.
    pub hooks_digest: &'a str,
    /// Digest of the exact probes in execution order.
    pub probes_digest: ContentDigest,
    /// Generator identity, or `None` when the outcome depends on the probes alone.
    pub generator_digest: Option<ContentDigest>,
}

impl FuzzBatchKey<'_> {
    namespace!("hillclimb-fuzz-batch", 1);

    /// Encode the backend, specification, probes and optional generator.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            leg,
            base_digest,
            eval_fn,
            hooks_digest,
            probes_digest,
            generator_digest,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                leg.as_str().as_bytes(),
                base_digest.as_bytes(),
                eval_fn.as_bytes(),
                hooks_digest.as_bytes(),
                probes_digest.as_bytes(),
                &tagged(generator_digest.as_ref().map(|d| d.as_bytes().as_slice())),
            ],
        )
    }
}

/// In-memory `CoreEval` cold/warm invariant probe.
#[derive(Clone, Copy)]
pub struct TransformProbeKey;

impl TransformProbeKey {
    namespace!("transform-probe", 2);

    /// Encode the fixed metamorphic probe.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {} = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[CompareLeg::CoreEval.as_str().as_bytes(), b"k"],
        )
    }
}

/// Only these domains store batches of persistable backend outcomes.
#[derive(Clone, Copy)]
pub enum OutcomeBatchKey<'a> {
    /// Selected vectors.
    Spec(SpecOutcomeKey<'a>),
    /// Single object.
    Object(ObjectOutcomeKey<'a>),
    /// Specification self-tests.
    SelfTests(SelfTestOutcomeKey<'a>),
    /// Live Lean probe.
    LeanLive(LeanLiveProbeKey<'a>),
    /// Bundled differential checks.
    FuzzRust(FuzzRustChunkKey<'a>),
    /// Generated probes identified by content.
    FuzzBatch(FuzzBatchKey<'a>),
    /// Grammar-driven cross-leg parity batch (Tier-1 intrinsic & Tier-2 `driver = "source"`).
    GrammarGen(GrammarGenBatchKey<'a>),
    /// Cold/warm probe.
    Transform(TransformProbeKey),
}

impl OutcomeBatchKey<'_> {
    /// Bind the batch to the invocation's external tools.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        match self {
            Self::Spec(k) => k.to_cache_key(toolchain),
            Self::Object(k) => k.to_cache_key(toolchain),
            Self::SelfTests(k) => k.to_cache_key(toolchain),
            Self::LeanLive(k) => k.to_cache_key(toolchain),
            Self::FuzzRust(k) => k.to_cache_key(toolchain),
            Self::FuzzBatch(k) => k.to_cache_key(toolchain),
            Self::GrammarGen(k) => k.to_cache_key(toolchain),
            Self::Transform(k) => k.to_cache_key(toolchain),
        }
    }
}

/// Batched evaluation of grammar-synthesized positive & negative probes on one backend (`GGEN-3`).
#[derive(Clone, Copy)]
pub struct GrammarGenBatchKey<'a> {
    /// Selected backend leg.
    pub leg: CompareLeg,
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Target grammar name.
    pub grammar_name: &'a str,
    /// Canonical World-1 grammar digest.
    pub grammar_digest: ContentDigest,
    /// Verification tier (`"tier1-intrinsic"` or `"tier2-source-eval"`).
    pub tier: &'a str,
    /// Spec evaluator name (empty for Tier-1 intrinsic batch).
    pub eval_fn: &'a str,
    /// Exact number of probes in the batch.
    pub probe_count: u64,
    /// BLAKE3 digest over the exact synthesized probe strings in order.
    pub probes_digest: ContentDigest,
    /// Hook providers and limits, including the empty set.
    pub hooks_digest: &'a str,
}

impl GrammarGenBatchKey<'_> {
    namespace!("hillclimb-grammar-gen-batch", 2);

    /// Encode the grammar-gen cross-leg batch identity.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            leg,
            base_digest,
            grammar_name,
            grammar_digest,
            tier,
            eval_fn,
            probe_count,
            probes_digest,
            hooks_digest,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v2:grammar-gen-batch\0",
                leg.as_str().as_bytes(),
                base_digest.as_bytes(),
                grammar_name.as_bytes(),
                grammar_digest.as_bytes(),
                tier.as_bytes(),
                eval_fn.as_bytes(),
                &probe_count.to_le_bytes(),
                probes_digest.as_bytes(),
                hooks_digest.as_bytes(),
            ],
        )
    }
}

/// Cached summary for grammar-driven codec & cross-leg parity verification (`GGEN-3`).
#[derive(Clone, Copy)]
pub struct GrammarGenSummaryKey<'a> {
    /// World-1 semantic digest (empty for Tier-1-only runs to enable grammar-only early cutoff).
    pub base_digest: &'a str,
    /// Target grammar name.
    pub grammar_name: &'a str,
    /// Canonical World-1 grammar digest.
    pub grammar_digest: ContentDigest,
    /// Spec evaluator name (empty when Tier-1 only).
    pub eval_fn: &'a str,
    /// Active comparison legs (e.g. `"core-eval,native"`).
    pub legs_tag: &'a str,
    /// Hook providers and limits.
    pub hooks_digest: &'a str,
    /// Configured $k=2$ cap.
    pub max_k2: u64,
    /// Configured negative probe cap.
    pub max_negatives: u64,
}

impl GrammarGenSummaryKey<'_> {
    namespace!("hillclimb-grammar-gen-summary", 2);

    /// Encode the full grammar-gen summary identity.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            base_digest,
            grammar_name,
            grammar_digest,
            eval_fn,
            legs_tag,
            hooks_digest,
            max_k2,
            max_negatives,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v2:grammar-gen-summary\0",
                base_digest.as_bytes(),
                grammar_name.as_bytes(),
                grammar_digest.as_bytes(),
                eval_fn.as_bytes(),
                legs_tag.as_bytes(),
                hooks_digest.as_bytes(),
                &max_k2.to_le_bytes(),
                &max_negatives.to_le_bytes(),
            ],
        )
    }
}

/// Recursive Lean package audit and statement verification.
#[derive(Clone, Copy)]
pub struct LeanPackageAuditKey<'a> {
    /// Package and local dependencies.
    pub package_digest: ContentDigest,
    /// Whether sandbox evidence is required.
    pub sandboxed: bool,
    /// Whether every external kernel checker must have replayed the package (`--paranoid`).
    pub paranoid: bool,
    /// Module roots that the audit permitted to import `KoreLean`.
    pub kore_lean_roots: &'a [String],
    /// Law IDs and exact statements in sorted order.
    pub statements: &'a BTreeMap<String, String>,
}

impl LeanPackageAuditKey<'_> {
    namespace!("hillclimb-lean-package-audit", 8);

    /// Key under this process's trust base for the evidence policy
    /// ([`crate::lang::backend::lean::audit::trust_base_digest`]); an unresolvable trust base keys
    /// a distinct, never-matching-a-resolved-one slot.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let trust_base =
            crate::lang::backend::lean::audit::trust_base_digest(self.sandboxed, self.paranoid)
                .ok();
        self.to_cache_key_with_trust_base(toolchain, trust_base)
    }

    /// Encode the evidence policy, the trust base, the counted module roots, and each statement
    /// under its law ID.
    #[must_use]
    pub fn to_cache_key_with_trust_base(
        &self,
        toolchain: ToolchainId,
        trust_base: Option<ContentDigest>,
    ) -> CacheKey {
        let Self {
            package_digest,
            sandboxed,
            paranoid,
            kore_lean_roots,
            statements,
        } = *self;
        let policy = [u8::from(sandboxed), u8::from(paranoid)];
        let trust = tagged(trust_base.as_ref().map(|d| &d.as_bytes()[..]));
        let root_count = (kore_lean_roots.len() as u64).to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![package_digest.as_bytes(), &policy, &trust, &root_count];
        parts.extend(kore_lean_roots.iter().map(String::as_bytes));
        for (id, statement) in statements {
            parts.extend([id.as_bytes(), statement.as_bytes()]);
        }
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &parts,
        )
    }
}

/// Kernel replay of one immutable `leanexport` file.
#[derive(Clone, Copy)]
pub struct LeanReplayKey<'a> {
    /// Digest of the exact export bytes handed to every checker.
    pub export_digest: ContentDigest,
    /// Executable digest of every tool that produces replay evidence, by name.
    pub checkers: &'a BTreeMap<String, String>,
    /// Whether sandbox evidence is required.
    pub sandboxed: bool,
    /// Whether every external kernel checker must have replayed the export (`--paranoid`).
    pub paranoid: bool,
    /// Axioms the replayed declarations may rest on.
    pub permitted_axioms: &'a [&'a str],
    /// Package declarations the export must discharge, in sorted order.
    pub obligations: &'a [String],
}

impl LeanReplayKey<'_> {
    namespace!("lean-kernel-replay", 1);

    /// Encode each list under its own count so no entry can move between lists.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            export_digest,
            checkers,
            sandboxed,
            paranoid,
            permitted_axioms,
            obligations,
        } = *self;
        let policy = [u8::from(sandboxed), u8::from(paranoid)];
        let checker_count = (checkers.len() as u64).to_le_bytes();
        let axiom_count = (permitted_axioms.len() as u64).to_le_bytes();
        let obligation_count = (obligations.len() as u64).to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![export_digest.as_bytes(), &policy, &checker_count];
        for (name, digest) in checkers {
            parts.extend([name.as_bytes(), digest.as_bytes()]);
        }
        parts.push(&axiom_count);
        parts.extend(permitted_axioms.iter().map(|axiom| axiom.as_bytes()));
        parts.push(&obligation_count);
        parts.extend(obligations.iter().map(String::as_bytes));
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &parts,
        )
    }
}

/// Cached checks of the generated Lean obligations executable.
#[derive(Clone, Copy)]
pub struct LeanObligationsKey<'a> {
    /// Hex identity of the executable, its inputs and both library closures.
    pub executable_key: &'a str,
}

impl LeanObligationsKey<'_> {
    namespace!("hillclimb-lean-obligations", 2);

    /// Keep the hex encoding used by the executable cache.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            executable_key,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[executable_key.as_bytes()],
        )
    }
}

/// Killer hint and verified kill-matrix witness keyed per baseline, mutant (World-1 + World-2),
/// leg, and corpus.
#[derive(Clone, Copy)]
pub struct MutantKillWitnessKey<'a> {
    /// Original World-1 digest.
    pub baseline_world1: ContentDigest,
    /// Mutated World-1 digest.
    pub mutant_world1: ContentDigest,
    /// Mutated World-2 (`query`/`test`) digest (distinguishes curated World-2 mutations).
    pub mutant_world2: ContentDigest,
    /// Witness leg identifier.
    pub leg: &'a str,
    /// Content digest of the `Holds` baseline corpus, including the normative limits of each vector
    /// (isolates corpus edits/reverts in CAS).
    pub corpus_digest: ContentDigest,
}

impl MutantKillWitnessKey<'_> {
    namespace!("mutant-kill-witness", 5);

    /// Encode the ordered baseline, mutant (World-1 + World-2), leg, and corpus digest.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            baseline_world1,
            mutant_world1,
            mutant_world2,
            leg,
            corpus_digest,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v3:mutant-kill-key\0",
                baseline_world1.as_bytes(),
                mutant_world1.as_bytes(),
                mutant_world2.as_bytes(),
                leg.as_bytes(),
                corpus_digest.as_bytes(),
            ],
        )
    }
}

/// Cases known to kill one mutant, independent of the rest of the corpus.
#[derive(Clone, Copy)]
pub struct MutantKillIndexKey<'a> {
    /// Original World-1 digest.
    pub baseline_world1: ContentDigest,
    /// Mutated World-1 digest.
    pub mutant_world1: ContentDigest,
    /// Digest of the World-2 declarations that the mutant changes, adds or removes.
    ///
    /// The full World-2 digest covers every named test, so it would move with each corpus edit.
    pub world2_delta: ContentDigest,
    /// Grading leg identifier.
    pub leg: &'a str,
}

impl MutantKillIndexKey<'_> {
    namespace!("mutant-kill-index", 1);

    /// Encode the ordered baseline, mutant and leg.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            baseline_world1,
            mutant_world1,
            world2_delta,
            leg,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v1:mutant-kill-index\0",
                baseline_world1.as_bytes(),
                mutant_world1.as_bytes(),
                world2_delta.as_bytes(),
                leg.as_bytes(),
            ],
        )
    }
}

/// Kill of one mutant by one corpus case.
#[derive(Clone, Copy)]
pub struct MutantCaseKillKey<'a> {
    /// Killed mutant.
    pub mutant: MutantKillIndexKey<'a>,
    /// Digest of the killing case and its baseline outcome.
    pub case_digest: ContentDigest,
}

impl MutantCaseKillKey<'_> {
    namespace!("mutant-case-kill", 1);

    /// Encode the ordered mutant and killing case.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            mutant,
            case_digest,
        } = *self;
        let MutantKillIndexKey {
            baseline_world1,
            mutant_world1,
            world2_delta,
            leg,
        } = mutant;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v1:mutant-case-kill\0",
                baseline_world1.as_bytes(),
                mutant_world1.as_bytes(),
                world2_delta.as_bytes(),
                leg.as_bytes(),
                case_digest.as_bytes(),
            ],
        )
    }
}

/// Graded curated mutant located by its source text, before any parsing or elaboration.
#[derive(Clone, Copy)]
pub struct CuratedMutantCacheKey<'a> {
    /// Digest of every resolved module source with the mutant's overrides applied.
    pub sources_digest: ContentDigest,
    /// Original World-1 digest.
    pub baseline_world1: ContentDigest,
    /// Content digest of the `Holds` baseline corpus.
    pub corpus_digest: ContentDigest,
    /// Grading leg identifier.
    pub leg: &'a str,
}

impl CuratedMutantCacheKey<'_> {
    namespace!("curated-mutant-entry", 1);

    /// Encode the ordered sources, baseline, corpus, and leg.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            sources_digest,
            baseline_world1,
            corpus_digest,
            leg,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v1:curated-mutant-entry\0",
                sources_digest.as_bytes(),
                baseline_world1.as_bytes(),
                corpus_digest.as_bytes(),
                leg.as_bytes(),
            ],
        )
    }
}

/// Automatic mutant that no replayed corpus case killed.
#[derive(Clone, Copy)]
pub struct AutoNonKillKey<'a> {
    /// Original World-1 digest.
    pub baseline_world1: ContentDigest,
    /// Mutated World-1 digest.
    pub mutant_world1: ContentDigest,
    /// Mutated World-2 (`query`/`test`) digest.
    pub mutant_world2: ContentDigest,
    /// Grading leg identifier.
    pub leg: &'a str,
    /// Content digest of the `Holds` baseline corpus.
    pub corpus_digest: ContentDigest,
    /// Digest of the ordered IDs of the cases replayed on the mutant.
    pub replayed_digest: ContentDigest,
}

impl AutoNonKillKey<'_> {
    namespace!("auto-mutant-non-kill", 1);

    /// Encode the ordered baseline, mutant (World-1 + World-2), leg, corpus and replayed cases.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            baseline_world1,
            mutant_world1,
            mutant_world2,
            leg,
            corpus_digest,
            replayed_digest,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v1:auto-mutant-non-kill\0",
                baseline_world1.as_bytes(),
                mutant_world1.as_bytes(),
                mutant_world2.as_bytes(),
                leg.as_bytes(),
                corpus_digest.as_bytes(),
                replayed_digest.as_bytes(),
            ],
        )
    }
}

/// Receipt recording that native `MutantSchemata` hunting already ran for this
/// `(baseline_world1, corpus_digest, campaign_digest, budget)` tuple, avoiding repeated warm-cache
/// re-hunts when budget-capped, surviving, or non-native-cone mutants cannot reach `complete = true`.
#[derive(Clone, Copy)]
pub struct SchemataHuntReceiptKey {
    /// Original World-1 digest.
    pub baseline_world1: ContentDigest,
    /// Content digest of the `Holds` baseline corpus, including the normative limits of each vector.
    pub corpus_digest: ContentDigest,
    /// Ordered content digest of the campaign's mutant World-1 and World-2 digests.
    pub campaign_digest: ContentDigest,
    /// Secondary kill-matrix budget used during the hunt.
    pub matrix_budget: u64,
}

impl SchemataHuntReceiptKey {
    namespace!("schemata-hunt-receipt", 2);

    /// Encode the hunt receipt identity.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            baseline_world1,
            corpus_digest,
            campaign_digest,
            matrix_budget,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v1:schemata-hunt-receipt\0",
                baseline_world1.as_bytes(),
                corpus_digest.as_bytes(),
                campaign_digest.as_bytes(),
                &matrix_budget.to_le_bytes(),
            ],
        )
    }
}

const DOMAIN_CASE_ID: &[u8] = b"kayo-dsl:v1:case-id\0";

/// Case outcome lookup subject to dependency validation.
#[derive(Clone, Copy)]
pub struct CaseOutcomeWitnessKey<'a> {
    /// Stable corpus case ID.
    pub case_id: &'a str,
    /// Normative limits the case ran under.
    pub limits: NormativeLimits,
}

impl CaseOutcomeWitnessKey<'_> {
    namespace!("case-outcome-witness", 3);

    /// Locate the outcome and its dependency set.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            case_id,
            limits,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                DOMAIN_CASE_ID,
                case_id.as_bytes(),
                &limits.canonical_bytes(),
            ],
        )
    }
}

/// Rich coverage lookup subject to dependency validation.
#[derive(Clone, Copy)]
pub struct CaseRichCoverageKey<'a> {
    /// Stable corpus case ID.
    pub case_id: &'a str,
    /// Dense counter layout digest of the program's coverage schema; the postcard payload is
    /// positional over this layout.
    pub schema_dense_digest: [u8; 32],
    /// Normative limits the case ran under.
    pub limits: NormativeLimits,
}

impl CaseRichCoverageKey<'_> {
    namespace!("case-rich-coverage", 9);

    /// Locate the coverage and its dependency set under one dense counter layout.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            case_id,
            schema_dense_digest,
            limits,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                DOMAIN_CASE_ID,
                case_id.as_bytes(),
                &schema_dense_digest,
                &limits.canonical_bytes(),
            ],
        )
    }
}

/// Formatter coverage independent of the World-1 digest.
#[derive(Clone, Copy)]
pub struct Fmt2dCoverageKey<'a> {
    /// Backend-qualified case ID.
    pub case_id: &'a str,
    /// Source hash as hex.
    pub source_blake3: &'a str,
    /// Combined grammar or tables digest and formatter policy.
    pub fingerprint: &'a str,
}

impl Fmt2dCoverageKey<'_> {
    namespace!("fmt-2d-coverage", 3);

    /// Encode source and policy separately.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            case_id,
            source_blake3,
            fingerprint,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v1:fmt-2d-key\0",
                case_id.as_bytes(),
                source_blake3.as_bytes(),
                fingerprint.as_bytes(),
            ],
        )
    }
}

/// Solver obligation classes sharing the decided-outcome namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Z3ObligationClass {
    /// Rule guard overlap.
    Overlap,
    /// Checked-arithmetic or divisor bound.
    Bound,
}

impl Z3ObligationClass {
    /// Wire tag folded into the key.
    #[must_use]
    pub const fn tag(self) -> &'static [u8] {
        match self {
            Self::Overlap => b"overlap",
            Self::Bound => b"bound",
        }
    }
}

/// Decided Z3 outcome of one overlap or bounds goal checked under a solver context.
///
/// The submitted script is `prefix ‖ goal`,
/// so `(prefix_digest, goal_digest)` determines it exactly.
/// `framing_tag` names how the pair reached the solver
/// (a fresh `(reset)` frame or an incremental `push`/`pop` scope),
/// so a verdict never crosses framings.
#[derive(Clone, Copy)]
pub struct Z3QueryOutcomeKey<'a> {
    /// Obligation class.
    pub class: Z3ObligationClass,
    /// SMT encoding version.
    pub encoding_version: u32,
    /// Solver resource limit.
    pub resource_limit: u64,
    /// Length-prefixed resolved solver path and version.
    pub z3_identity: &'a [u8],
    /// Digest of the solver context shared by sibling goals.
    pub prefix_digest: ContentDigest,
    /// Digest of the goal command checked after the prefix.
    pub goal_digest: ContentDigest,
    /// Submission framing of prefix and goal.
    pub framing_tag: &'a [u8],
}

impl Z3QueryOutcomeKey<'_> {
    namespace!("z3-query-outcome", 2);

    /// Encode the class, solver identity, framing, prefix and goal.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            class,
            encoding_version,
            resource_limit,
            z3_identity,
            prefix_digest,
            goal_digest,
            framing_tag,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v2:z3-query-key\0",
                class.tag(),
                &encoding_version.to_le_bytes(),
                &resource_limit.to_le_bytes(),
                z3_identity,
                framing_tag,
                prefix_digest.as_bytes(),
                goal_digest.as_bytes(),
            ],
        )
    }
}

/// Deterministic scripts submitted for one law case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Z3LawCaseScripts {
    /// Case name.
    pub name: String,
    /// Intermediate-safety check issued before the main script.
    pub intermediate_safety: Option<String>,
    /// Main refutation script.
    pub script: String,
    /// Premises-only vacuity check issued after an `unsat` main script.
    pub premises_only: Option<String>,
}

/// Z3 verdict for the exact scripts submitted for one law.
#[derive(Clone, Copy)]
pub struct Z3LawVerdictKey<'a> {
    /// SMT encoding version.
    pub encoding_version: u32,
    /// Solver resource limit.
    pub resource_limit: u64,
    /// Length-prefixed resolved solver path and version.
    pub z3_identity: &'a [u8],
    /// Law identifier.
    pub law: &'a str,
    /// Transitive digest when the law has a digest table entry.
    pub law_digest: Option<ContentDigest>,
    /// Ordered cases with every script the discharge may submit.
    pub cases: &'a [Z3LawCaseScripts],
}

impl Z3LawVerdictKey<'_> {
    namespace!("z3-law-verdict", 2);

    /// Encode optional parts with a presence tag so absence never shifts later parts.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            encoding_version,
            resource_limit,
            z3_identity,
            law,
            law_digest,
            cases,
        } = *self;
        let encoding = encoding_version.to_le_bytes();
        let limit = resource_limit.to_le_bytes();
        let digest = tagged(law_digest.as_ref().map(|d| d.as_bytes().as_slice()));
        let count = (cases.len() as u64).to_le_bytes();
        let scripts: Vec<[Cow<'_, [u8]>; 4]> = cases
            .iter()
            .map(|case| {
                let Z3LawCaseScripts {
                    name,
                    intermediate_safety,
                    script,
                    premises_only,
                } = case;
                [
                    name.as_bytes().into(),
                    tagged(intermediate_safety.as_deref().map(str::as_bytes)).into(),
                    script.as_bytes().into(),
                    tagged(premises_only.as_deref().map(str::as_bytes)).into(),
                ]
            })
            .collect();
        let mut parts: Vec<&[u8]> = vec![
            b"kayo-dsl:v2:z3-law-key\0",
            &encoding,
            &limit,
            z3_identity,
            law.as_bytes(),
            digest.as_slice(),
            &count,
        ];
        parts.extend(scripts.iter().flatten().map(Cow::as_ref));
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &parts,
        )
    }
}

/// Ordered rule-window reachability query.
#[derive(Clone, Copy)]
pub struct Z3RuleWindowKey<'a> {
    /// Machine transitive digest or World-1 fallback.
    pub machine_digest: ContentDigest,
    /// Machine identifier.
    pub machine: &'a str,
    /// First rule.
    pub rule_a: &'a str,
    /// Second rule.
    pub rule_b: &'a str,
    /// Length-prefixed resolved solver path and version, or `z3:none`.
    pub z3_identity: &'a [u8],
    /// SMT encoding version.
    pub encoding_version: u32,
    /// Solver resource limit.
    pub resource_limit: u64,
}

impl Z3RuleWindowKey<'_> {
    namespace!("z3-rule-window", 3);

    /// Preserve the direction of the requested transition.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            machine_digest,
            machine,
            rule_a,
            rule_b,
            z3_identity,
            encoding_version,
            resource_limit,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                b"kayo-dsl:v3:z3-rule-window-key\0",
                machine_digest.as_bytes(),
                machine.as_bytes(),
                rule_a.as_bytes(),
                rule_b.as_bytes(),
                z3_identity,
                &encoding_version.to_le_bytes(),
                &resource_limit.to_le_bytes(),
            ],
        )
    }
}

/// Frozen 6-tuple of a refinement or law verdict:
/// `(stmt_digest, subject_bound(Impl), subject_bound(Spec), ToolchainId, comparator_cfg,
/// dep_manifest)`.
///
/// A proof-only submission is accepted only when the trusted harness recomputes an identical
/// tuple. [`FrozenSixTuple::judge_key`] omits `dep_manifest_digest`, so a `kayo.lock` or Lake
/// manifest change that leaves every pin unchanged reuses the verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct FrozenSixTuple {
    /// Statement digest of the frozen challenge cone.
    pub stmt_digest: ContentDigest,
    /// Subject-bound digest of the implementation side.
    pub subject_bound_impl: ContentDigest,
    /// Subject-bound digest of the specification side.
    pub subject_bound_spec: ContentDigest,
    /// Toolchain identity digest.
    pub toolchain_id: ContentDigest,
    /// Comparator configuration digest.
    pub comparator_cfg_digest: ContentDigest,
    /// Dependency manifest digest.
    pub dep_manifest_digest: ContentDigest,
    /// Package-root-normalized claim digest of the statement and both Subject-bound digests
    /// ([`crate::lang::backend::lean::claim_digest`]). It is carried into
    /// [`crate::lang::v2_store::EdgeCert::claim_digest`] and is not one of the six tuple fields.
    pub claim_digest: ContentDigest,
}

const SIX_TUPLE_CONTEXT: &str = "kayo/v2/FrozenSixTuple/2";
const TOOLCHAIN_ID_CONTEXT: &str = "kayo/v2/LeanToolchainId/1";
const COMPARATOR_CFG_CONTEXT: &str = "kayo/v2/ComparatorCfg/1";
const DEP_MANIFEST_CONTEXT: &str = "kayo/v2/DepManifest/1";

fn derive(context: &str, parts: &[&[u8]]) -> ContentDigest {
    let mut hasher = blake3::Hasher::new_derive_key(context);
    hasher.update(&(parts.len() as u64).to_le_bytes());
    for part in parts {
        update_len_prefixed(&mut hasher, part);
    }
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

impl FrozenSixTuple {
    /// Field names in tuple order.
    pub const FIELDS: [&'static str; 6] = [
        "stmt_digest",
        "subject_bound_impl",
        "subject_bound_spec",
        "toolchain_id",
        "comparator_cfg_digest",
        "dep_manifest_digest",
    ];

    /// Digests in tuple order.
    #[must_use]
    pub const fn digests(&self) -> [ContentDigest; 6] {
        [
            self.stmt_digest,
            self.subject_bound_impl,
            self.subject_bound_spec,
            self.toolchain_id,
            self.comparator_cfg_digest,
            self.dep_manifest_digest,
        ]
    }

    /// Names of the fields that differ from `other`, in tuple order.
    #[must_use]
    pub fn drift(&self, other: &Self) -> Vec<&'static str> {
        Self::FIELDS
            .iter()
            .zip(self.digests().iter().zip(other.digests()))
            .filter(|(_, (a, b))| *a != b)
            .map(|(name, _)| *name)
            .collect()
    }

    /// Digest of the whole tuple and its claim digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let Self {
            stmt_digest,
            subject_bound_impl,
            subject_bound_spec,
            toolchain_id,
            comparator_cfg_digest,
            dep_manifest_digest,
            claim_digest,
        } = *self;
        derive(
            SIX_TUPLE_CONTEXT,
            &[
                stmt_digest.as_bytes(),
                subject_bound_impl.as_bytes(),
                subject_bound_spec.as_bytes(),
                toolchain_id.as_bytes(),
                comparator_cfg_digest.as_bytes(),
                dep_manifest_digest.as_bytes(),
                claim_digest.as_bytes(),
            ],
        )
    }

    /// Toolchain identity: the `lean-toolchain` pin and every replaying tool digest, by name.
    #[must_use]
    pub fn toolchain_digest(
        lean_toolchain: &str,
        tools: &BTreeMap<String, String>,
    ) -> ContentDigest {
        let mut parts: Vec<&[u8]> = vec![lean_toolchain.trim().as_bytes()];
        for (name, digest) in tools {
            parts.extend([name.as_bytes(), digest.as_bytes()]);
        }
        derive(TOOLCHAIN_ID_CONTEXT, &parts)
    }

    /// Comparator configuration identity: challenge and solution modules, sorted theorem names,
    /// sorted permitted axioms and the `--paranoid` and sandbox policy.
    #[must_use]
    pub fn comparator_digest(
        challenge_module: &str,
        solution_module: &str,
        theorem_names: &[String],
        permitted_axioms: &[&str],
        paranoid: bool,
        sandboxed: bool,
    ) -> ContentDigest {
        let mut theorems: Vec<&str> = theorem_names.iter().map(String::as_str).collect();
        theorems.sort_unstable();
        theorems.dedup();
        let mut axioms = permitted_axioms.to_vec();
        axioms.sort_unstable();
        axioms.dedup();
        let policy = [u8::from(paranoid), u8::from(sandboxed)];
        let theorem_count = (theorems.len() as u64).to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![
            challenge_module.as_bytes(),
            solution_module.as_bytes(),
            &policy,
            &theorem_count,
        ];
        parts.extend(theorems.iter().map(|t| t.as_bytes()));
        parts.extend(axioms.iter().map(|a| a.as_bytes()));
        derive(COMPARATOR_CFG_CONTEXT, &parts)
    }

    /// Dependency manifest identity (for example the bytes of `lake-manifest.json` or
    /// `kayo.lock`).
    #[must_use]
    pub fn dep_manifest_digest(manifest: &[u8]) -> ContentDigest {
        derive(DEP_MANIFEST_CONTEXT, &[manifest])
    }

    /// Certificate recording this tuple.
    #[must_use]
    pub fn to_edge_cert(
        &self,
        obligation: crate::lang::v2_store::ObligationKey,
        import_pins: Vec<crate::lang::v2_store::ImportPin>,
        kernels_passed: Vec<String>,
        premises: Vec<String>,
    ) -> crate::lang::v2_store::EdgeCert {
        crate::lang::v2_store::EdgeCert {
            stmt_digest: self.stmt_digest,
            subject_bound_impl: self.subject_bound_impl,
            subject_bound_spec: self.subject_bound_spec,
            claim_digest: self.claim_digest,
            toolchain_id: self.toolchain(),
            comparator_cfg_digest: self.comparator_cfg_digest,
            dep_manifest_digest: self.dep_manifest_digest,
            obligation,
            import_pins,
            kernels_passed,
            premises,
        }
        .canonicalized()
    }

    /// Tuple recorded by `cert`.
    #[must_use]
    pub const fn from_edge_cert(cert: &crate::lang::v2_store::EdgeCert) -> Self {
        Self {
            stmt_digest: cert.stmt_digest,
            subject_bound_impl: cert.subject_bound_impl,
            subject_bound_spec: cert.subject_bound_spec,
            toolchain_id: cert.toolchain_id.content_digest(),
            comparator_cfg_digest: cert.comparator_cfg_digest,
            dep_manifest_digest: cert.dep_manifest_digest,
            claim_digest: cert.claim_digest,
        }
    }

    /// Typed toolchain identity of the tuple.
    #[must_use]
    pub const fn toolchain(&self) -> crate::lang::v2_store::ToolchainDigest {
        crate::lang::v2_store::ToolchainDigest::from_lean_toolchain(self.toolchain_id)
    }

    /// Judge memoization key. It never includes `dep_manifest_digest`.
    #[must_use]
    pub fn judge_key(
        &self,
        obligation: crate::lang::v2_store::ObligationKey,
        import_pins: Vec<crate::lang::v2_store::ImportPin>,
    ) -> crate::lang::v2_store::JudgeKey {
        self.to_edge_cert(obligation, import_pins, Vec::new(), Vec::new())
            .judge_key()
    }
}

/// Cached `lake comparator` verdict of a refinement challenge, keyed by its
/// [`crate::lang::v2_store::JudgeKey`] (statement, both Subject-bound digests, obligation, pins,
/// toolchain and comparator configuration) and the discharged sidecar premises.
#[derive(Clone, Copy)]
pub struct LeanRefineVerdictKey<'a> {
    /// Judge key of the verdict.
    pub judge_key: &'a crate::lang::v2_store::JudgeKey,
    /// Discharged sidecar premises, sorted.
    pub discharged: &'a [String],
}

impl LeanRefineVerdictKey<'_> {
    namespace!("lean-refine-verdict", 2);

    /// Encode the judge key digest, the comparator configuration (which the judge key digest
    /// leaves to the certificate) and the discharged premises.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            judge_key,
            discharged,
        } = *self;
        let judge = judge_key.digest();
        let count = (discharged.len() as u64).to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![
            judge.as_bytes(),
            judge_key.subject_bound_impl.as_bytes(),
            judge_key.subject_bound_spec.as_bytes(),
            judge_key.toolchain_id.as_bytes(),
            judge_key.comparator_cfg_digest.as_bytes(),
            &count,
        ];
        parts.extend(discharged.iter().map(String::as_bytes));
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &parts,
        )
    }
}

/// CAS key for one exploratory campaign receipt pinned to a World-1 specification digest and the
/// active Kayo toolchain identity.
///
/// A command adapter is identified by its text and its project, not by the program that it runs.
/// Rebuilding that program keeps the receipt fresh, and one relative command that runs from two
/// working directories in one project shares a receipt.
#[derive(Clone, Copy)]
pub struct CampaignReceiptKey<'a> {
    /// Campaign kind (`"fuzz"`, `"cliffs"`, `"crash-dst"`, `"refine"`).
    pub kind: &'a str,
    /// Canonical World-1 semantic digest of the specification.
    pub spec_world1_digest: &'a str,
    /// Canonical label of the compared adapter, for `"fuzz"`.
    pub adapter: Option<&'a str>,
    /// Project that resolves `adapter`; absent when `adapter` is a [`CompareLeg`] or absent.
    pub project_scope: Option<&'a str>,
}

impl CampaignReceiptKey<'_> {
    namespace!("campaign-receipt", 2);

    /// Encode every field under the current Kayo executable toolchain.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let Self {
            kind,
            spec_world1_digest,
            adapter,
            project_scope,
        } = *self;
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            self.tool_deps().project(toolchain),
            &[
                kind.as_bytes(),
                spec_world1_digest.as_bytes(),
                &tagged(adapter.map(str::as_bytes)),
                &tagged(project_scope.map(str::as_bytes)),
            ],
        )
    }
}

/// CAS pointer to the most recently recorded campaign receipt for one project/manifest path and
/// adapter, independent of toolchain or specification digest so `hillclimb` can distinguish
/// `stale` from `never run`.
#[derive(Clone, Copy)]
pub struct CampaignLatestKey<'a> {
    /// Campaign kind (`"fuzz"`, `"cliffs"`, `"crash-dst"`, `"refine"`).
    pub kind: &'a str,
    /// Stable canonical identifier of the project manifest or entry file.
    pub project_id: &'a str,
    /// Canonical label of the compared adapter, for `"fuzz"`.
    pub adapter: Option<&'a str>,
}

impl CampaignLatestKey<'_> {
    namespace!("campaign-latest", 3);

    /// Encode every field with a fixed persistable sentinel toolchain so receipts persist on disk
    /// and remain readable as stale evidence after specification edits or `kayo` binary updates.
    #[must_use]
    pub fn to_cache_key(&self, _toolchain: ToolchainId) -> CacheKey {
        let Self {
            kind,
            project_id,
            adapter,
        } = *self;
        let sentinel = ToolchainId {
            exe_digest: blake3::hash(b"kayo.campaign.latest.toolchain.v1")
                .to_hex()
                .to_string(),
            ..ToolchainId::ephemeral()
        };
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            sentinel,
            &[
                kind.as_bytes(),
                project_id.as_bytes(),
                &tagged(adapter.map(str::as_bytes)),
            ],
        )
    }
}

#[cfg(test)]
fn legacy(domain: &'static str, schema: u16, parts: &[&[u8]]) -> CacheKey {
    CacheKey::from_parts(domain, schema, ToolchainId::ephemeral(), parts)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod per_case_tests {
    use super::*;

    const RAISED: NormativeLimits = NormativeLimits {
        call_fuel: 500_000,
        ..NormativeLimits::DEFAULT
    };

    fn moved<K: TypedCacheKey>(base: &K, variants: &[K]) {
        let tc = ToolchainId::ephemeral;
        for (i, variant) in variants.iter().enumerate() {
            assert_ne!(base.cache_key(tc()), variant.cache_key(tc()), "variant {i}");
        }
    }

    #[test]
    fn spec_case_key_binds_every_input_but_not_its_neighbours() {
        let batch = SpecOutcomeKey {
            leg: CompareLeg::Native,
            base_digest: "base",
            resolved_digest: blake3::hash(b"batch"),
            driver: "source",
            hooks_digest: "hooks",
            oracle_timeout_secs: 1,
            timeout_secs: 2,
            budget: 3,
            limits: &[NormativeLimits::DEFAULT, RAISED],
            sources: &["a", "b"],
        };
        let digests = [blake3::hash(b"a"), blake3::hash(b"b")];
        let cases = batch.cases(&digests).expect("aligned");
        let shrunk = SpecOutcomeKey {
            resolved_digest: blake3::hash(b"other batch"),
            limits: &[RAISED],
            sources: &["b"],
            ..batch
        };
        let tc = ToolchainId::ephemeral;
        assert_eq!(
            cases[1].to_cache_key(tc()),
            shrunk.cases(&digests[1..]).expect("aligned")[0].to_cache_key(tc())
        );
        assert!(batch.cases(&digests[1..]).is_none());
        let base = cases[0];
        moved(
            &base,
            &[
                SpecCaseOutcomeKey { leg: CompareLeg::Lean, ..base },
                SpecCaseOutcomeKey { base_digest: "x", ..base },
                SpecCaseOutcomeKey { case_digest: digests[1], ..base },
                SpecCaseOutcomeKey { driver: "x", ..base },
                SpecCaseOutcomeKey { hooks_digest: "x", ..base },
                SpecCaseOutcomeKey { oracle_timeout_secs: 9, ..base },
                SpecCaseOutcomeKey { timeout_secs: 9, ..base },
                SpecCaseOutcomeKey { budget: 9, ..base },
                SpecCaseOutcomeKey { limits: RAISED, ..base },
                SpecCaseOutcomeKey { source: "x", ..base },
            ],
        );
        assert_ne!(
            base.to_cache_key(tc()),
            base.to_cache_key(tc().with_rustc_version("other"))
        );
        assert_eq!(
            base.to_cache_key(tc()),
            base.to_cache_key(tc().with_lean_version("other"))
        );
    }

    #[test]
    fn kill_index_and_case_kill_keys_bind_every_input() {
        let digest = |byte| ContentDigest::from_bytes([byte; 32]);
        let mutant = MutantKillIndexKey {
            baseline_world1: digest(1),
            mutant_world1: digest(2),
            world2_delta: digest(3),
            leg: "core-eval",
        };
        let variants = [
            MutantKillIndexKey { baseline_world1: digest(9), ..mutant },
            MutantKillIndexKey { mutant_world1: digest(9), ..mutant },
            MutantKillIndexKey { world2_delta: digest(9), ..mutant },
            MutantKillIndexKey { leg: "native", ..mutant },
        ];
        moved(&mutant, &variants);
        let case_digest = digest(4);
        let kill = MutantCaseKillKey { mutant, case_digest };
        moved(
            &kill,
            &variants.map(|mutant| MutantCaseKillKey { mutant, case_digest }),
        );
        moved(&kill, &[MutantCaseKillKey { mutant, case_digest: digest(9) }]);
    }

    #[test]
    fn campaign_keys_bind_adapter_and_project_scope() {
        assert_eq!(CampaignReceiptKey::SCHEMA, 2);
        assert_eq!(CampaignLatestKey::SCHEMA, 3);
        let tc = ToolchainId::ephemeral;
        let receipt = CampaignReceiptKey {
            kind: "fuzz",
            spec_world1_digest: "digest",
            adapter: Some("a"),
            project_scope: Some("b"),
        };
        moved(
            &receipt,
            &[
                CampaignReceiptKey { kind: "x", ..receipt },
                CampaignReceiptKey { spec_world1_digest: "x", ..receipt },
                CampaignReceiptKey { adapter: Some("x"), ..receipt },
                CampaignReceiptKey { project_scope: Some("x"), ..receipt },
                CampaignReceiptKey { project_scope: None, ..receipt },
                CampaignReceiptKey { adapter: Some("b"), project_scope: Some("a"), ..receipt },
            ],
        );
        let latest = CampaignLatestKey {
            kind: "fuzz",
            project_id: "project",
            adapter: Some("a"),
        };
        moved(
            &latest,
            &[
                CampaignLatestKey { kind: "x", ..latest },
                CampaignLatestKey { project_id: "x", ..latest },
                CampaignLatestKey { adapter: Some("x"), ..latest },
            ],
        );
        for (a, b) in [
            (None, Some("")),
            (None, Some("native")),
            (Some(""), Some("native")),
        ] {
            assert_ne!(
                CampaignReceiptKey { adapter: a, ..receipt }.to_cache_key(tc()),
                CampaignReceiptKey { adapter: b, ..receipt }.to_cache_key(tc())
            );
            assert_ne!(
                CampaignLatestKey { adapter: a, ..latest }.to_cache_key(tc()),
                CampaignLatestKey { adapter: b, ..latest }.to_cache_key(tc())
            );
        }
    }
}
