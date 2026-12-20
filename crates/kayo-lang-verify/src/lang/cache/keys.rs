//! Canonical CAS inputs. Every field is required, including explicit absences.

use super::{CacheKey, ToolchainId};
use crate::lang::compare::CompareLeg;
use kayo_kore::ContentDigest;
use std::collections::BTreeMap;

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
    /// Selected vector sources in execution order.
    pub sources: &'a [&'a str],
}

impl SpecOutcomeKey<'_> {
    namespace!("hillclimb-spec", 3);

    /// Encode the batch, keeping each source a separate part.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let oracle = self.oracle_timeout_secs.to_le_bytes();
        let timeout = self.timeout_secs.to_le_bytes();
        let budget = self.budget.to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![
            self.leg.as_str().as_bytes(),
            self.base_digest.as_bytes(),
            self.resolved_digest.as_bytes(),
            self.driver.as_bytes(),
            self.hooks_digest.as_bytes(),
            &oracle,
            &timeout,
            &budget,
        ];
        parts.extend(self.sources.iter().map(|s| s.as_bytes()));
        CacheKey::from_parts(Self::DOMAIN, Self::SCHEMA, toolchain, &parts)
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
        let oracle = self.oracle_timeout_secs.map(u64::to_le_bytes);
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                self.leg.as_str().as_bytes(),
                self.source.as_bytes(),
                oracle.as_slice().as_flattened(),
                &self.timeout_secs.to_le_bytes(),
                &self.budget.to_le_bytes(),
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
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                self.leg.as_str().as_bytes(),
                self.base_digest.as_bytes(),
                self.resolved_digest.as_bytes(),
                self.hooks_digest.as_bytes(),
                &self.timeout_secs.to_le_bytes(),
                &self.budget.to_le_bytes(),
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
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                CompareLeg::Lean.as_str().as_bytes(),
                self.base_digest.as_bytes(),
                self.resolved_digest.as_bytes(),
                self.hooks_digest.as_bytes(),
            ],
        )
    }
}

/// Differential fuzz summary, eligible only without hooks.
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
    /// Whether the Lean leg participates.
    pub lean_available: bool,
}

impl FuzzSummaryKey<'_> {
    namespace!("hillclimb-fuzz-summary", 2);

    /// Encode the full fuzz campaign identity.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                b"kayo-dsl:v1:fuzz-summary-key\0",
                self.base_digest.as_bytes(),
                self.eval_fn.as_bytes(),
                &self.seed.to_le_bytes(),
                &self.tables_digest,
                &[u8::from(self.lean_available)],
            ],
        )
    }
}

/// Native evaluation of generated programs against the specification.
#[derive(Clone, Copy)]
pub struct FuzzSpecBatchKey<'a> {
    /// World-1 semantic digest.
    pub base_digest: &'a str,
    /// Specification evaluator.
    pub eval_fn: &'a str,
    /// Active generator seed.
    pub seed: u64,
    /// Number of generated programs.
    pub count: u64,
    /// Hook providers and limits, including the empty set.
    pub hooks_digest: &'a str,
}

impl FuzzSpecBatchKey<'_> {
    namespace!("hillclimb-fuzz-spec", 3);

    /// Encode the generated Native batch.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                CompareLeg::Native.as_str().as_bytes(),
                self.base_digest.as_bytes(),
                self.eval_fn.as_bytes(),
                &self.seed.to_le_bytes(),
                &self.count.to_le_bytes(),
                self.hooks_digest.as_bytes(),
            ],
        )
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
        let domain = match self.leg {
            FuzzRustLeg::Native => Self::NATIVE_DOMAIN,
            FuzzRustLeg::Lean => Self::LEAN_DOMAIN,
        };
        CacheKey::from_parts(
            domain,
            Self::SCHEMA,
            toolchain,
            &[
                self.leg.leg().as_str().as_bytes(),
                self.bundle_digest.as_bytes(),
                &self.seed.to_le_bytes(),
                &self.chunk_index.to_le_bytes(),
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
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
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
    /// Generated specification inputs.
    FuzzSpec(FuzzSpecBatchKey<'a>),
    /// Bundled differential checks.
    FuzzRust(FuzzRustChunkKey<'a>),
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
            Self::FuzzSpec(k) => k.to_cache_key(toolchain),
            Self::FuzzRust(k) => k.to_cache_key(toolchain),
            Self::Transform(k) => k.to_cache_key(toolchain),
        }
    }
}

/// Recursive Lean package audit and statement verification.
#[derive(Clone, Copy)]
pub struct LeanPackageAuditKey<'a> {
    /// Package and local dependencies.
    pub package_digest: ContentDigest,
    /// Whether sandbox evidence is required.
    pub sandboxed: bool,
    /// Law IDs and exact statements in sorted order.
    pub statements: &'a BTreeMap<String, String>,
}

impl LeanPackageAuditKey<'_> {
    namespace!("hillclimb-lean-package-audit", 3);

    /// Encode each statement under its law ID.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let policy = [u8::from(self.sandboxed)];
        let mut parts: Vec<&[u8]> = vec![self.package_digest.as_bytes(), &policy];
        for (id, statement) in self.statements {
            parts.extend([id.as_bytes(), statement.as_bytes()]);
        }
        CacheKey::from_parts(Self::DOMAIN, Self::SCHEMA, toolchain, &parts)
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
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[self.executable_key.as_bytes()],
        )
    }
}

/// Killer hint for replay under the current eligibility checks.
#[derive(Clone, Copy)]
pub struct MutantKillWitnessKey<'a> {
    /// Original World-1 digest.
    pub baseline_world1: ContentDigest,
    /// Mutated World-1 digest.
    pub mutant_world1: ContentDigest,
    /// Witness leg identifier.
    pub leg: &'a str,
}

impl MutantKillWitnessKey<'_> {
    namespace!("mutant-kill-witness", 1);

    /// Encode the ordered baseline and mutant pair.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                b"kayo-dsl:v1:mutant-kill-key\0",
                self.baseline_world1.as_bytes(),
                self.mutant_world1.as_bytes(),
                self.leg.as_bytes(),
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
}

impl CaseOutcomeWitnessKey<'_> {
    namespace!("case-outcome-witness", 2);

    /// Locate the outcome and its dependency set.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[DOMAIN_CASE_ID, self.case_id.as_bytes()],
        )
    }
}

/// Rich coverage lookup subject to dependency validation.
#[derive(Clone, Copy)]
pub struct CaseRichCoverageKey<'a> {
    /// Stable corpus case ID.
    pub case_id: &'a str,
}

impl CaseRichCoverageKey<'_> {
    namespace!("case-rich-coverage", 3);

    /// Locate the coverage and its dependency set.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[DOMAIN_CASE_ID, self.case_id.as_bytes()],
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
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                b"kayo-dsl:v1:fmt-2d-key\0",
                self.case_id.as_bytes(),
                self.source_blake3.as_bytes(),
                self.fingerprint.as_bytes(),
            ],
        )
    }
}

/// Z3 verdict for the exact scripts submitted for one law.
#[derive(Clone, Copy)]
pub struct Z3LawVerdictKey<'a> {
    /// SMT encoding version.
    pub encoding_version: u32,
    /// Solver resource limit.
    pub resource_limit: u64,
    /// Law identifier.
    pub law: &'a str,
    /// Transitive digest when the law has a digest table entry.
    pub law_digest: Option<ContentDigest>,
    /// Ordered case names and scripts.
    pub cases: &'a [(String, String)],
}

impl Z3LawVerdictKey<'_> {
    namespace!("z3-law-verdict", 1);

    /// Encode absent digests by omitting the corresponding part.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        let encoding = self.encoding_version.to_le_bytes();
        let limit = self.resource_limit.to_le_bytes();
        let count = (self.cases.len() as u64).to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![
            b"kayo-dsl:v1:z3-law-key\0",
            &encoding,
            &limit,
            self.law.as_bytes(),
        ];
        if let Some(digest) = &self.law_digest {
            parts.push(digest.as_bytes());
        }
        parts.push(&count);
        for (name, script) in self.cases {
            parts.extend([name.as_bytes(), script.as_bytes()]);
        }
        CacheKey::from_parts(Self::DOMAIN, Self::SCHEMA, toolchain, &parts)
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
    /// Live Z3 version or "none".
    pub z3_version: &'a str,
    /// SMT encoding version.
    pub encoding_version: u32,
    /// Solver resource limit.
    pub resource_limit: u64,
}

impl Z3RuleWindowKey<'_> {
    namespace!("z3-rule-window", 2);

    /// Preserve the direction of the requested transition.
    #[must_use]
    pub fn to_cache_key(&self, toolchain: ToolchainId) -> CacheKey {
        CacheKey::from_parts(
            Self::DOMAIN,
            Self::SCHEMA,
            toolchain,
            &[
                b"kayo-dsl:v2:z3-rule-window-key\0",
                self.machine_digest.as_bytes(),
                self.machine.as_bytes(),
                self.rule_a.as_bytes(),
                self.rule_b.as_bytes(),
                self.z3_version.as_bytes(),
                &self.encoding_version.to_le_bytes(),
                &self.resource_limit.to_le_bytes(),
            ],
        )
    }
}

#[cfg(test)]
fn legacy(domain: &'static str, schema: u16, parts: &[&[u8]]) -> CacheKey {
    CacheKey::from_parts(domain, schema, ToolchainId::dev(), parts)
}

#[cfg(test)]
mod tests;
