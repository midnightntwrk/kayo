use super::*;
use std::{fs, path::Path};

const RAISED: NormativeLimits = NormativeLimits {
    call_fuel: 500_000,
    ..NormativeLimits::DEFAULT
};

// Struct literals make a newly required field demand a sensitivity check.
macro_rules! sensitive {
    ($ty:ident { $($field:ident: $value:expr => $changed:expr),+ $(,)? }) => {{
        let base = $ty { $($field: $value),+ };
        let key = base.to_cache_key(ToolchainId::ephemeral());
        $(
            let mut variant = base;
            variant.$field = $changed;
            assert_ne!(key.digest(), variant.to_cache_key(ToolchainId::ephemeral()).digest(),
                "{}.{}", stringify!($ty), stringify!($field));
        )+
        let deps = base.tool_deps();
        for (tool, toolchain) in tool_bumps(ToolchainId::ephemeral()) {
            assert_eq!(key.digest() != base.to_cache_key(toolchain).digest(), deps.contains(tool),
                "{} hashes {tool:?} exactly when it depends on it", stringify!($ty));
        }
        assert_ne!(key.digest(), base.to_cache_key(rebuilt(ToolchainId::ephemeral())).digest());
        base
    }};
}

fn tool_bumps(toolchain: ToolchainId) -> [(ToolDeps, ToolchainId); 4] {
    [
        (ToolDeps::RUSTC, toolchain.clone().with_rustc_version("other")),
        (ToolDeps::Z3, toolchain.clone().with_z3_version("other")),
        (ToolDeps::LEAN, toolchain.clone().with_lean_version("other")),
        (ToolDeps::KORE_LEAN, toolchain.with_kore_lean_digest("other")),
    ]
}

fn rebuilt(toolchain: ToolchainId) -> ToolchainId {
    ToolchainId {
        exe_digest: "rebuilt".to_owned(),
        ..toolchain
    }
}

fn installed_tools() -> ToolchainId {
    ToolchainId::ephemeral()
        .with_rustc_version("rustc 1.90.0")
        .with_z3_version("4.13.0")
        .with_lean_version("leanprover/lean4:v4.20.0")
        .with_kore_lean_digest("kore-lean")
}

fn survives_lean_bump(key: &dyn Fn(ToolchainId) -> CacheKey) -> bool {
    let toolchain = installed_tools();
    key(toolchain.clone()) == key(toolchain.with_lean_version("leanprover/lean4:v4.21.0"))
}

fn upgraded(key: &CacheKey, old: &CacheKey) {
    assert_eq!(key.domain, old.domain);
    assert!(key.schema_version > old.schema_version);
    assert_ne!(key.payload_digest, old.payload_digest);
    assert_ne!(key.digest(), old.digest());
    let mut old_schema = key.clone();
    old_schema.schema_version = old.schema_version;
    assert_ne!(key.digest(), old_schema.digest());
}

#[test]
fn spec_binds_vector_order_budget_and_effective_timeout() {
    let input = sensitive!(SpecOutcomeKey {
        leg: CompareLeg::KoreLean => CompareLeg::Native,
        base_digest: "base" => "changed",
        resolved_digest: blake3::hash(b"tests") => blake3::hash(b"other"),
        driver: "source" => "command",
        hooks_digest: "hooks" => "other",
        oracle_timeout_secs: 30 => 31,
        timeout_secs: 180 => 181,
        budget: 100_000 => 100_001,
        limits: &[NormativeLimits::DEFAULT, RAISED] => &[RAISED, NormativeLimits::DEFAULT],
        sources: &["a", "bc"] => &["bc", "a"],
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    let old = legacy(
        "hillclimb-spec",
        2,
        &[
            b"kore-lean",
            b"base",
            blake3::hash(b"tests").as_bytes(),
            b"source",
            b"hooks",
            &30u64.to_le_bytes(),
            b"a",
            b"bc",
        ],
    );
    upgraded(&key, &old);
    let split = SpecOutcomeKey {
        sources: &["ab", "c"],
        ..input
    };
    assert_ne!(
        key.digest(),
        split.to_cache_key(ToolchainId::ephemeral()).digest()
    );
}

#[test]
fn object_binds_timeout_and_distinguishes_explicit_zero() {
    let input = sensitive!(ObjectOutcomeKey {
        leg: CompareLeg::KoreLean => CompareLeg::Native,
        source: "src" => "src ",
        oracle_timeout_secs: None => Some(0),
        timeout_secs: 180 => 179,
        budget: 100_000 => 1,
    });
    upgraded(
        &input.to_cache_key(ToolchainId::ephemeral()),
        &legacy(
            "hillclimb-object",
            2,
            &[b"kore-lean", b"src", &0u64.to_le_bytes()],
        ),
    );
}

#[test]
fn self_tests_keep_wave_2a_wire() {
    let input = sensitive!(SelfTestOutcomeKey {
        leg: CompareLeg::Symbolic => CompareLeg::Lean,
        base_digest: "base" => "other",
        resolved_digest: blake3::hash(b"tests") => blake3::hash(b"other"),
        hooks_digest: "hooks" => "other",
        timeout_secs: 30 => 31,
        budget: 100_000 => 1,
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "hillclimb-self-tests",
            2,
            &[
                b"symbolic",
                b"base",
                blake3::hash(b"tests").as_bytes(),
                b"hooks",
                &30u64.to_le_bytes(),
                &100_000u64.to_le_bytes()
            ]
        )
    );
}

#[test]
fn lean_live_uses_first_test_and_fixed_leg() {
    let input = sensitive!(LeanLiveProbeKey {
        base_digest: "base" => "other",
        resolved_digest: blake3::hash(b"first") => blake3::hash(b"other"),
        hooks_digest: "hooks" => "other",
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "hillclimb-spec-lean-live",
            2,
            &[
                b"lean",
                b"base",
                blake3::hash(b"first").as_bytes(),
                b"hooks"
            ]
        )
    );
}

#[test]
fn fuzz_summary_binds_tables_effective_legs_and_hooks() {
    let input = sensitive!(FuzzSummaryKey {
        base_digest: "base" => "other",
        eval_fn: "eval" => "other",
        seed: 42 => 43,
        tables_digest: [7; 32] => [8; 32],
        lean_leg: true => false,
        hooks_digest: "hooks" => "other",
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(
        key,
        legacy(
            "hillclimb-fuzz-summary",
            4,
            &[
                b"kayo-dsl:v1:fuzz-summary-key\0",
                b"base",
                b"eval",
                &42u64.to_le_bytes(),
                &[7; 32],
                b"native,lean",
                b"hooks"
            ]
        )
    );
    let native_only = FuzzSummaryKey {
        lean_leg: false,
        ..input
    };
    assert_eq!(
        native_only.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "hillclimb-fuzz-summary",
            4,
            &[
                b"kayo-dsl:v1:fuzz-summary-key\0",
                b"base",
                b"eval",
                &42u64.to_le_bytes(),
                &[7; 32],
                b"native",
                b"hooks"
            ]
        )
    );
    upgraded(
        &key,
        &legacy(
            "hillclimb-fuzz-summary",
            2,
            &[
                b"kayo-dsl:v1:fuzz-summary-key\0",
                b"base",
                b"eval",
                &42u64.to_le_bytes(),
                &[7; 32],
                &[1],
            ],
        ),
    );
}

#[test]
fn fuzz_spec_vectors_bind_shared_inputs_and_each_vector() {
    let base = FuzzSpecVectorSharedKey {
        base_digest: "base",
        eval_fn: "eval",
        hooks_digest: "hooks",
    };
    let shared = OutcomeVectorSharedKey::FuzzSpec(base);
    assert_eq!(
        (shared.domain(), shared.schema()),
        ("hillclimb-fuzz-spec", 4)
    );
    assert!(matches!(shared.leg(), CompareLeg::Native));
    let tc = ToolchainId::ephemeral();
    let vectors: [&[u8]; 3] = [b"a", b"bc", b"a"];
    let keys = shared.vector_keys(&tc, &vectors);
    assert_eq!(keys.len(), vectors.len());
    assert_eq!(keys[0], keys[2], "a vector key is independent of its batch position");
    assert_ne!(keys[0].digest(), keys[1].digest());

    let mut hasher = blake3::Hasher::new();
    let shared_parts: [&[u8]; 4] = [b"native", b"base", b"eval", b"hooks"];
    for part in shared_parts {
        update_len_prefixed(&mut hasher, part);
    }
    assert_eq!(
        keys[1],
        legacy(
            "hillclimb-fuzz-spec",
            4,
            &[hasher.finalize().as_bytes(), b"bc"]
        )
    );

    let first = |key: FuzzSpecVectorSharedKey<'_>, tc: &ToolchainId| {
        OutcomeVectorSharedKey::FuzzSpec(key).vector_keys(tc, &vectors[..1])[0].digest()
    };
    for (field, variant) in [
        (
            "base_digest",
            FuzzSpecVectorSharedKey {
                base_digest: "other",
                ..base
            },
        ),
        (
            "eval_fn",
            FuzzSpecVectorSharedKey {
                eval_fn: "other",
                ..base
            },
        ),
        (
            "hooks_digest",
            FuzzSpecVectorSharedKey {
                hooks_digest: "other",
                ..base
            },
        ),
    ] {
        assert_ne!(keys[0].digest(), first(variant, &tc), "{field}");
    }
    assert_ne!(
        keys[0].digest(),
        first(base, &tc.clone().with_rustc_version("other"))
    );
    let ambiguous = FuzzSpecVectorSharedKey {
        base_digest: "bas",
        eval_fn: "eeval",
        ..base
    };
    assert_ne!(keys[0].digest(), first(ambiguous, &tc), "shared parts are framed");
    assert!(shared.vector_keys(&tc, &[]).is_empty());
}

#[test]
fn fuzz_rust_keeps_both_leg_namespaces() {
    let input = sensitive!(FuzzRustChunkKey {
        leg: FuzzRustLeg::Native => FuzzRustLeg::Lean,
        bundle_digest: "bundle" => "other",
        seed: 42 => 43,
        chunk_index: 3 => 4,
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "hillclimb-fuzz-rust-native",
            2,
            &[
                b"native",
                b"bundle",
                &42u64.to_le_bytes(),
                &3u64.to_le_bytes()
            ]
        )
    );
    let lean = FuzzRustChunkKey {
        leg: FuzzRustLeg::Lean,
        ..input
    };
    assert_eq!(
        lean.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "hillclimb-fuzz-rust-lean",
            2,
            &[
                b"lean",
                b"bundle",
                &42u64.to_le_bytes(),
                &3u64.to_le_bytes()
            ]
        )
    );
}

fn fuzz_batch_on(leg: CompareLeg) -> FuzzBatchKey<'static> {
    FuzzBatchKey {
        leg,
        base_digest: "base",
        eval_fn: "eval",
        hooks_digest: "hooks",
        probes_digest: digest(1),
        generator_digest: None,
    }
}

#[test]
fn fuzz_batch_binds_probes_and_optional_generator() {
    let input = sensitive!(FuzzBatchKey {
        leg: CompareLeg::Native => CompareLeg::Lean,
        base_digest: "base" => "other",
        eval_fn: "eval" => "other",
        hooks_digest: "hooks" => "other",
        probes_digest: digest(1) => digest(2),
        generator_digest: None => Some(digest(3)),
    });
    let encode = |key: FuzzBatchKey<'_>| key.to_cache_key(ToolchainId::ephemeral());
    let generated = |byte| FuzzBatchKey {
        generator_digest: Some(digest(byte)),
        ..input
    };
    assert_ne!(encode(generated(3)), encode(generated(4)));
    assert_eq!(encode(input), encode(fuzz_batch_on(CompareLeg::Native)));
    assert_eq!(
        OutcomeBatchKey::FuzzBatch(input).to_cache_key(ToolchainId::ephemeral()),
        encode(input)
    );
}

#[test]
fn cached_outcome_record_computes_once_per_key() {
    use crate::lang::cache::{MemoryCache, cached_outcome_record};
    use std::sync::atomic::{AtomicUsize, Ordering};

    static RUNS: AtomicUsize = AtomicUsize::new(0);
    fn compute(key: &FuzzBatchKey<'_>) -> String {
        RUNS.fetch_add(1, Ordering::Relaxed);
        key.probes_digest.to_string()
    }

    let cache = MemoryCache::new();
    let run = |key: &FuzzBatchKey<'_>| {
        cached_outcome_record(&cache, ToolchainId::ephemeral(), key, compute)
    };
    let base = fuzz_batch_on(CompareLeg::Native);
    assert_eq!(run(&base), digest(1).to_string());
    assert_eq!(run(&base), digest(1).to_string());
    assert_eq!(RUNS.load(Ordering::Relaxed), 1);

    let probes = FuzzBatchKey {
        probes_digest: digest(2),
        ..base
    };
    assert_eq!(run(&probes), digest(2).to_string());
    let generator = FuzzBatchKey {
        generator_digest: Some(digest(3)),
        ..base
    };
    assert_eq!(run(&generator), digest(1).to_string());
    assert_eq!(RUNS.load(Ordering::Relaxed), 3);
}

#[test]
fn every_key_struct_is_destructured_without_ignored_fields() {
    let source = include_str!("../keys.rs");
    let structs = source
        .lines()
        .filter_map(|line| line.strip_prefix("pub struct "))
        .map(|rest| rest.split(|c: char| !c.is_alphanumeric()).next().expect("name"))
        .filter(|name| name.ends_with("Key") || *name == "FrozenSixTuple")
        .count();
    let patterns: Vec<&str> = source
        .split("let Self {")
        .skip(1)
        .map(|rest| rest.split_once("} = *self;").expect("destructure of self").0)
        .collect();
    assert_eq!(patterns.len(), structs);
    for pattern in patterns {
        assert!(!pattern.contains(".."), "{pattern}");
        for field in pattern.split(',').map(str::trim) {
            assert!(!field.starts_with('_') && !field.contains(':'), "{field}");
        }
    }
}

#[test]
fn transform_probe_is_fixed_except_for_toolchain() {
    let key = TransformProbeKey.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(key, legacy("transform-probe", 2, &[b"core-eval", b"k"]));
    for (_, toolchain) in tool_bumps(ToolchainId::ephemeral()) {
        assert_eq!(key, TransformProbeKey.to_cache_key(toolchain));
    }
    assert_ne!(
        key.digest(),
        TransformProbeKey
            .to_cache_key(rebuilt(ToolchainId::ephemeral()))
            .digest()
    );
}

#[test]
fn legs_depend_on_exactly_the_tools_they_run() {
    let expected = [
        (CompareLeg::CoreEval, ToolDeps::NONE),
        (CompareLeg::Tooling, ToolDeps::NONE),
        (CompareLeg::Native, ToolDeps::RUSTC),
        (CompareLeg::Symbolic, ToolDeps::Z3),
        (CompareLeg::Lean, ToolDeps::LEAN),
        (CompareLeg::KoreLean, ToolDeps::KORE_LEAN),
    ];
    for (leg, deps) in expected {
        let name = leg.as_str();
        assert_eq!(ToolDeps::for_leg(leg), deps, "{name}");
        assert_eq!(ToolDeps::for_leg_names(name), deps, "{name}");
        let projected = deps.project(installed_tools());
        assert_eq!(projected.exe_digest, installed_tools().exe_digest, "{name}");
        for (tool, bumped) in tool_bumps(installed_tools()) {
            assert_eq!(
                deps.project(bumped) != projected,
                deps.contains(tool),
                "{name} {tool:?}"
            );
        }
    }
    assert_eq!(
        ToolDeps::for_leg_names("core-eval,native,lean"),
        ToolDeps::RUSTC.union(ToolDeps::LEAN)
    );
    assert_eq!(ToolDeps::for_leg_names("core-eval,mystery"), ToolDeps::ALL);
    assert_eq!(ToolDeps::ALL.project(installed_tools()), installed_tools());
}

type KeyFor<'a> = &'a dyn Fn(ToolchainId) -> CacheKey;

fn spec_on(leg: CompareLeg) -> SpecOutcomeKey<'static> {
    SpecOutcomeKey {
        leg,
        base_digest: "base",
        resolved_digest: blake3::hash(b"tests"),
        driver: "source",
        hooks_digest: "hooks",
        oracle_timeout_secs: 0,
        timeout_secs: 180,
        budget: 100_000,
        limits: &[NormativeLimits::DEFAULT],
        sources: &["a"],
    }
}

const fn object_on(leg: CompareLeg) -> ObjectOutcomeKey<'static> {
    ObjectOutcomeKey {
        leg,
        source: "src",
        oracle_timeout_secs: None,
        timeout_secs: 180,
        budget: 100_000,
    }
}

fn self_tests_on(leg: CompareLeg) -> SelfTestOutcomeKey<'static> {
    SelfTestOutcomeKey {
        leg,
        base_digest: "base",
        resolved_digest: blake3::hash(b"tests"),
        hooks_digest: "hooks",
        timeout_secs: 180,
        budget: 100_000,
    }
}

fn grammar_on(leg: CompareLeg) -> GrammarGenBatchKey<'static> {
    GrammarGenBatchKey {
        leg,
        base_digest: "base",
        grammar_name: "KayoLang",
        grammar_digest: digest(1),
        tier: "tier2-source-eval",
        eval_fn: "eval_src",
        probe_count: 64,
        probes_digest: digest(2),
        hooks_digest: "hooks",
    }
}

fn grammar_summary_over(legs_tag: &'static str) -> GrammarGenSummaryKey<'static> {
    GrammarGenSummaryKey {
        base_digest: "base",
        grammar_name: "KayoLang",
        grammar_digest: digest(1),
        eval_fn: "eval_src",
        legs_tag,
        hooks_digest: "hooks",
        max_k2: 96,
        max_negatives: 48,
    }
}

fn killer_on(leg: &'static str) -> MutantKillWitnessKey<'static> {
    MutantKillWitnessKey {
        baseline_world1: digest(1),
        mutant_world1: digest(2),
        mutant_world2: digest(6),
        leg,
        corpus_digest: digest(4),
    }
}

const fn fuzz_rust_on(leg: FuzzRustLeg) -> FuzzRustChunkKey<'static> {
    FuzzRustChunkKey {
        leg,
        bundle_digest: "bundle",
        seed: 42,
        chunk_index: 0,
    }
}

const fn fuzz_summary_with(lean_leg: bool) -> FuzzSummaryKey<'static> {
    FuzzSummaryKey {
        base_digest: "base",
        eval_fn: "eval",
        seed: 42,
        tables_digest: [7; 32],
        lean_leg,
        hooks_digest: "hooks",
    }
}

#[test]
fn lean_bump_keeps_core_eval_and_native_keys() {
    for leg in [CompareLeg::CoreEval, CompareLeg::Native] {
        let name = leg.as_str();
        let keys: [(&str, KeyFor<'_>); 6] = [
            ("spec", &|tc| spec_on(leg).to_cache_key(tc)),
            ("object", &|tc| object_on(leg).to_cache_key(tc)),
            ("self-tests", &|tc| self_tests_on(leg).to_cache_key(tc)),
            ("grammar", &|tc| grammar_on(leg).to_cache_key(tc)),
            ("batch", &|tc| OutcomeBatchKey::Spec(spec_on(leg)).to_cache_key(tc)),
            ("killer", &|tc| killer_on(name).to_cache_key(tc)),
        ];
        for (kind, key) in keys {
            assert!(survives_lean_bump(key), "{kind} on {name}");
        }
    }
    let vectors = OutcomeVectorSharedKey::FuzzSpec(FuzzSpecVectorSharedKey {
        base_digest: "base",
        eval_fn: "eval",
        hooks_digest: "hooks",
    });
    let vector: &[u8] = b"v";
    let keys: [(&str, KeyFor<'_>); 8] = [
        ("transform probe", &|tc| TransformProbeKey.to_cache_key(tc)),
        ("case outcome", &|tc| {
            let key = CaseOutcomeWitnessKey {
                case_id: "a",
                limits: NormativeLimits::DEFAULT,
            };
            key.to_cache_key(tc)
        }),
        ("case coverage", &|tc| {
            let key = CaseRichCoverageKey {
                case_id: "a",
                schema_dense_digest: [9; 32],
                limits: NormativeLimits::DEFAULT,
            };
            key.to_cache_key(tc)
        }),
        ("formatter", &|tc| {
            let key = Fmt2dCoverageKey {
                case_id: "a",
                source_blake3: "ab",
                fingerprint: "g",
            };
            key.to_cache_key(tc)
        }),
        ("native fuzz chunk", &|tc| {
            fuzz_rust_on(FuzzRustLeg::Native).to_cache_key(tc)
        }),
        ("native fuzz summary", &|tc| fuzz_summary_with(false).to_cache_key(tc)),
        ("native fuzz vector", &|tc| vectors.vector_keys(&tc, &[vector]).remove(0)),
        ("grammar summary", &|tc| {
            grammar_summary_over("core-eval,native").to_cache_key(tc)
        }),
    ];
    for (kind, key) in keys {
        assert!(survives_lean_bump(key), "{kind}");
    }
}

#[test]
fn lean_bump_invalidates_lean_keys() {
    let statements = BTreeMap::from([("law".to_owned(), "statement".to_owned())]);
    let live = LeanLiveProbeKey {
        base_digest: "base",
        resolved_digest: blake3::hash(b"first"),
        hooks_digest: "hooks",
    };
    let audit = LeanPackageAuditKey {
        package_digest: digest(1),
        sandboxed: true,
        paranoid: false,
        kore_lean_roots: &[],
        statements: &statements,
    };
    let keys: [(&str, KeyFor<'_>); 11] = [
        ("spec", &|tc| spec_on(CompareLeg::Lean).to_cache_key(tc)),
        ("object", &|tc| object_on(CompareLeg::Lean).to_cache_key(tc)),
        ("self-tests", &|tc| self_tests_on(CompareLeg::Lean).to_cache_key(tc)),
        ("grammar", &|tc| grammar_on(CompareLeg::Lean).to_cache_key(tc)),
        ("grammar summary", &|tc| {
            grammar_summary_over("core-eval,native,lean").to_cache_key(tc)
        }),
        ("killer", &|tc| killer_on("lean").to_cache_key(tc)),
        ("fuzz chunk", &|tc| fuzz_rust_on(FuzzRustLeg::Lean).to_cache_key(tc)),
        ("fuzz summary", &|tc| fuzz_summary_with(true).to_cache_key(tc)),
        ("live probe", &|tc| live.to_cache_key(tc)),
        ("package audit", &|tc| audit.to_cache_key(tc)),
        ("obligations", &|tc| {
            LeanObligationsKey { executable_key: "affe" }.to_cache_key(tc)
        }),
    ];
    for (kind, key) in keys {
        assert!(!survives_lean_bump(key), "{kind}");
    }
}

fn digest(byte: u8) -> ContentDigest {
    ContentDigest::from_bytes([byte; 32])
}

#[test]
fn package_audit_binds_sandbox_paranoid_and_sorted_statement_pairs() {
    let statements = |id: &str, text: &str| {
        BTreeMap::from([
            ("z".to_owned(), "last".to_owned()),
            (id.to_owned(), text.to_owned()),
        ])
    };
    let original = statements("a", "first");
    let changed = statements("a", "changed");
    let equiv = ["Equiv".to_owned()];
    let input = sensitive!(LeanPackageAuditKey {
        package_digest: digest(1) => digest(2),
        sandboxed: true => false,
        paranoid: false => true,
        kore_lean_roots: &equiv => &[],
        statements: &original => &changed,
    });
    let trust = Some(digest(7));
    let keyed = |k: LeanPackageAuditKey<'_>, trust| {
        k.to_cache_key_with_trust_base(ToolchainId::ephemeral(), trust)
    };
    let key = keyed(input, trust);
    let mut tagged_trust = vec![1_u8];
    tagged_trust.extend([7_u8; 32]);
    assert_eq!(
        key,
        legacy(
            "hillclimb-lean-package-audit",
            8,
            &[
                &[1; 32],
                &[1, 0],
                &tagged_trust,
                &1_u64.to_le_bytes(),
                b"Equiv",
                b"a",
                b"first",
                b"z",
                b"last",
            ]
        )
    );
    upgraded(
        &key,
        &legacy(
            "hillclimb-lean-package-audit",
            6,
            &[&[1; 32], &[1, 0], &tagged_trust, b"Equiv", b"a", b"first", b"z", b"last"],
        ),
    );
    upgraded(
        &key,
        &legacy(
            "hillclimb-lean-package-audit",
            5,
            &[&[1; 32], &[1, 0], &tagged_trust, b"a", b"first", b"z", b"last"],
        ),
    );
    upgraded(
        &key,
        &legacy(
            "hillclimb-lean-package-audit",
            4,
            &[&[1; 32], &[1, 0], b"a", b"first", b"z", b"last"],
        ),
    );
    assert_ne!(key.digest(), keyed(input, Some(digest(8))).digest());
    assert_ne!(key.digest(), keyed(input, None).digest());
    let swapped = LeanPackageAuditKey {
        sandboxed: false,
        paranoid: true,
        ..input
    };
    assert_ne!(key.digest(), keyed(swapped, trust).digest());
    let renamed = LeanPackageAuditKey {
        statements: &statements("b", "first"),
        ..input
    };
    assert_ne!(key.digest(), keyed(renamed, trust).digest());
}

#[test]
fn package_audit_root_lists_never_collide() {
    let statements = BTreeMap::from([("a".to_owned(), "b".to_owned())]);
    let lists: [&[&str]; 6] = [&[], &[""], &["a,b"], &["a", "b"], &["b", "a"], &["a"]];
    let digests: std::collections::BTreeSet<_> = lists
        .iter()
        .map(|roots| {
            let roots: Vec<String> = roots.iter().map(|root| (*root).to_owned()).collect();
            LeanPackageAuditKey {
                package_digest: digest(1),
                sandboxed: true,
                paranoid: false,
                kore_lean_roots: &roots,
                statements: &statements,
            }
            .to_cache_key_with_trust_base(ToolchainId::ephemeral(), None)
            .digest()
            .to_string()
        })
        .collect();
    assert_eq!(digests.len(), lists.len());
}

#[test]
fn lean_replay_binds_export_checkers_policy_axioms_and_obligations() {
    let checkers = |nanoda: &str| {
        BTreeMap::from([
            ("lean4lean".to_owned(), "aa".to_owned()),
            ("nanoda".to_owned(), nanoda.to_owned()),
        ])
    };
    let original = checkers("bb");
    let rebuilt = checkers("cc");
    let obligations = ["Spec.law_a".to_owned(), "Spec.law_b".to_owned()];
    let fewer = ["Spec.law_a".to_owned()];
    let input = sensitive!(LeanReplayKey {
        export_digest: digest(1) => digest(2),
        checkers: &original => &rebuilt,
        sandboxed: true => false,
        paranoid: true => false,
        permitted_axioms: &["propext", "Quot.sound"] => &["propext"],
        obligations: &obligations => &fewer,
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(key.domain, "lean-kernel-replay");
    let swapped = LeanReplayKey {
        sandboxed: false,
        paranoid: false,
        ..input
    };
    let relaxed = LeanReplayKey {
        paranoid: false,
        ..input
    };
    assert_ne!(
        swapped.to_cache_key(ToolchainId::ephemeral()).digest(),
        relaxed.to_cache_key(ToolchainId::ephemeral()).digest()
    );
    let moved_axiom = ["Quot.sound".to_owned(), "Spec.law_a".to_owned(), "Spec.law_b".to_owned()];
    let moved = LeanReplayKey {
        permitted_axioms: &["propext"],
        obligations: &moved_axiom,
        ..input
    };
    assert_ne!(
        key.digest(),
        moved.to_cache_key(ToolchainId::ephemeral()).digest()
    );
    let renamed = BTreeMap::from([
        ("lean4lean".to_owned(), "aa".to_owned()),
        ("con-ron".to_owned(), "bb".to_owned()),
    ]);
    let other_checker = LeanReplayKey {
        checkers: &renamed,
        ..input
    };
    assert_ne!(
        key.digest(),
        other_checker.to_cache_key(ToolchainId::ephemeral()).digest()
    );
}

#[test]
fn obligations_keep_hex_executable_identity() {
    let input = sensitive!(LeanObligationsKey { executable_key: "affe" => "effe" });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy("hillclimb-lean-obligations", 2, &[b"affe"])
    );
}

#[test]
fn killer_hint_keeps_ordered_world_digests_and_leg() {
    let input = sensitive!(MutantKillWitnessKey {
        baseline_world1: digest(1) => digest(3),
        mutant_world1: digest(2) => digest(3),
        mutant_world2: digest(6) => digest(7),
        leg: "core-eval" => "native",
        corpus_digest: digest(4) => digest(5),
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "mutant-kill-witness",
            5,
            &[
                b"kayo-dsl:v3:mutant-kill-key\0",
                &[1; 32],
                &[2; 32],
                &[6; 32],
                b"core-eval",
                &[4; 32],
            ]
        )
    );
}

#[test]
fn curated_mutant_key_tracks_all_fields() {
    let input = sensitive!(CuratedMutantCacheKey {
        sources_digest: digest(1) => digest(9),
        baseline_world1: digest(2) => digest(9),
        corpus_digest: digest(3) => digest(9),
        leg: "core-eval" => "native",
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "curated-mutant-entry",
            1,
            &[
                b"kayo-dsl:v1:curated-mutant-entry\0",
                &[1; 32],
                &[2; 32],
                &[3; 32],
                b"core-eval",
            ]
        )
    );
}

#[test]
fn schemata_hunt_receipt_key_tracks_all_fields() {
    let input = sensitive!(SchemataHuntReceiptKey {
        baseline_world1: digest(1) => digest(9),
        corpus_digest: digest(2) => digest(9),
        campaign_digest: digest(3) => digest(9),
        matrix_budget: 1024 => 2048,
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "schemata-hunt-receipt",
            2,
            &[
                b"kayo-dsl:v1:schemata-hunt-receipt\0",
                &[1; 32],
                &[2; 32],
                &[3; 32],
                &1024u64.to_le_bytes(),
            ]
        )
    );
}

#[test]
fn case_witnesses_share_case_tag_but_use_separate_namespaces() {
    let outcome = sensitive!(CaseOutcomeWitnessKey {
        case_id: "a" => "b",
        limits: NormativeLimits::DEFAULT => RAISED,
    });
    let coverage = sensitive!(CaseRichCoverageKey {
        case_id: "a" => "b",
        schema_dense_digest: [9; 32] => [8; 32],
        limits: NormativeLimits::DEFAULT => RAISED,
    });
    let limits = NormativeLimits::DEFAULT.canonical_bytes();
    let parts: &[&[u8]] = &[b"kayo-dsl:v1:case-id\0", b"a", &limits];
    assert_eq!(
        outcome.to_cache_key(ToolchainId::ephemeral()),
        legacy("case-outcome-witness", 3, parts)
    );
    let coverage_key = coverage.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(
        coverage_key,
        legacy(
            "case-rich-coverage",
            9,
            &[b"kayo-dsl:v1:case-id\0", b"a", &[9; 32], &limits]
        )
    );
    upgraded(
        &coverage_key,
        &legacy(
            "case-rich-coverage",
            8,
            &[b"kayo-dsl:v1:case-id\0", b"a", &[9; 32]],
        ),
    );
}

#[test]
fn formatter_binds_case_source_grammar_and_policy() {
    let input = sensitive!(Fmt2dCoverageKey {
        case_id: "backend:a" => "backend:b",
        source_blake3: "abcd" => "abce",
        fingerprint: "grammar:policy" => "grammar:other",
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(
        key,
        legacy(
            "fmt-2d-coverage",
            3,
            &[
                b"kayo-dsl:v1:fmt-2d-key\0",
                b"backend:a",
                b"abcd",
                b"grammar:policy"
            ]
        )
    );
    let changed = Fmt2dCoverageKey {
        fingerprint: "other:policy",
        ..input
    };
    assert_ne!(
        key.digest(),
        changed.to_cache_key(ToolchainId::ephemeral()).digest()
    );
}

#[test]
fn query_outcome_binds_class_solver_prefix_goal_and_framing() {
    let input = sensitive!(Z3QueryOutcomeKey {
        class: Z3ObligationClass::Overlap => Z3ObligationClass::Bound,
        encoding_version: 3 => 4,
        resource_limit: 5_000_000 => 10,
        z3_identity: b"z3:a" => b"z3:b",
        prefix_digest: digest(1) => digest(2),
        goal_digest: digest(3) => digest(4),
        framing_tag: b"reset" => b"push-pop",
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(
        key,
        legacy(
            "z3-query-outcome",
            2,
            &[
                b"kayo-dsl:v2:z3-query-key\0",
                b"overlap",
                &3u32.to_le_bytes(),
                &5_000_000u64.to_le_bytes(),
                b"z3:a",
                b"reset",
                &[1; 32],
                &[3; 32],
            ]
        )
    );
    upgraded(
        &key,
        &legacy(
            "z3-query-outcome",
            1,
            &[
                b"kayo-dsl:v1:z3-query-key\0",
                b"overlap",
                &3u32.to_le_bytes(),
                &5_000_000u64.to_le_bytes(),
                b"z3:a",
                b"(assert true)",
            ],
        ),
    );
    let swapped = Z3QueryOutcomeKey {
        prefix_digest: input.goal_digest,
        goal_digest: input.prefix_digest,
        ..input
    };
    assert_ne!(
        key.digest(),
        swapped.to_cache_key(ToolchainId::ephemeral()).digest()
    );
    assert_eq!(Z3ObligationClass::Bound.tag(), b"bound");
}

fn law_case(
    name: &str,
    intermediate: Option<&str>,
    script: &str,
    premises: Option<&str>,
) -> Z3LawCaseScripts {
    Z3LawCaseScripts {
        name: name.to_owned(),
        intermediate_safety: intermediate.map(str::to_owned),
        script: script.to_owned(),
        premises_only: premises.map(str::to_owned),
    }
}

#[test]
fn law_binds_solver_tagged_digest_and_every_case_script() {
    let cases = [
        law_case("a", Some("safe"), "first", Some("prem")),
        law_case("b", None, "second", None),
    ];
    let reordered = [cases[1].clone(), cases[0].clone()];
    let input = sensitive!(Z3LawVerdictKey {
        encoding_version: 3 => 4,
        resource_limit: 5_000_000 => 10,
        z3_identity: b"z3:a" => b"z3:b",
        law: "law" => "other",
        law_digest: Some(digest(1)) => Some(digest(2)),
        cases: &cases => &reordered,
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    let encoding = 3u32.to_le_bytes();
    let limit = 5_000_000u64.to_le_bytes();
    let count = 2u64.to_le_bytes();
    let present = [&[1u8][..], &[1u8; 32][..]].concat();
    let parts: Vec<&[u8]> = vec![
        b"kayo-dsl:v2:z3-law-key\0",
        &encoding,
        &limit,
        b"z3:a",
        b"law",
        present.as_slice(),
        &count,
        b"a",
        b"\x01safe",
        b"first",
        b"\x01prem",
        b"b",
        &[0],
        b"second",
        &[0],
    ];
    assert_eq!(key, legacy("z3-law-verdict", 2, &parts));
    let mut absent_parts = parts.clone();
    absent_parts[5] = &[0];
    let absent = Z3LawVerdictKey {
        law_digest: None,
        ..input
    }
    .to_cache_key(ToolchainId::ephemeral());
    assert_eq!(absent, legacy("z3-law-verdict", 2, &absent_parts));
    assert_ne!(absent.digest(), key.digest());
    for changed in [
        vec![cases[0].clone()],
        vec![cases[0].clone(), law_case("c", None, "second", None)],
        vec![cases[0].clone(), law_case("b", None, "other", None)],
        vec![cases[0].clone(), law_case("b", Some(""), "second", None)],
        vec![cases[0].clone(), law_case("b", None, "second", Some(""))],
        vec![law_case("a", None, "first", Some("prem")), cases[1].clone()],
        vec![law_case("a", Some("safe"), "first", None), cases[1].clone()],
    ] {
        let variant = Z3LawVerdictKey {
            cases: &changed,
            ..input
        };
        assert_ne!(
            key.digest(),
            variant.to_cache_key(ToolchainId::ephemeral()).digest()
        );
    }
}

#[test]
fn rule_window_keeps_machine_rule_direction_and_solver_identity() {
    let input = sensitive!(Z3RuleWindowKey {
        machine_digest: digest(1) => digest(2),
        machine: "M" => "N",
        rule_a: "a" => "c",
        rule_b: "b" => "c",
        z3_identity: b"z3:none" => b"z3:4.13",
        encoding_version: 3 => 4,
        resource_limit: 5_000_000 => 10,
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "z3-rule-window",
            3,
            &[
                b"kayo-dsl:v3:z3-rule-window-key\0",
                &[1; 32],
                b"M",
                b"a",
                b"b",
                b"z3:none",
                &3u32.to_le_bytes(),
                &5_000_000u64.to_le_bytes()
            ]
        )
    );
}

#[test]
fn grammar_gen_keys_bind_every_field_and_toolchain() {
    let batch = sensitive!(GrammarGenBatchKey {
        leg: CompareLeg::CoreEval => CompareLeg::Native,
        base_digest: "base" => "other",
        grammar_name: "KayoLang" => "ExprG",
        grammar_digest: digest(1) => digest(2),
        tier: "tier1-intrinsic" => "tier2-source-eval",
        eval_fn: "" => "eval_src",
        probe_count: 64 => 65,
        probes_digest: digest(3) => digest(4),
        hooks_digest: "hooks" => "other",
    });
    assert_eq!(
        OutcomeBatchKey::GrammarGen(batch).to_cache_key(ToolchainId::ephemeral()),
        batch.to_cache_key(ToolchainId::ephemeral())
    );
    let _summary = sensitive!(GrammarGenSummaryKey {
        base_digest: "base" => "other",
        grammar_name: "KayoLang" => "ExprG",
        grammar_digest: digest(1) => digest(2),
        eval_fn: "" => "eval_src",
        legs_tag: "core-eval,native" => "core-eval",
        hooks_digest: "hooks" => "other",
        max_k2: 96 => 128,
        max_negatives: 48 => 64,
    });
}

#[test]
fn raw_cache_keys_are_confined_to_the_typed_module() {
    fn check(dir: &Path, keys: &Path) {
        for entry in fs::read_dir(dir).expect("source directory") {
            let path = entry.expect("source entry").path();
            if path.is_dir() {
                check(&path, keys);
            } else if path.extension().is_some_and(|s| s == "rs") && path != keys {
                let source = fs::read_to_string(&path).expect("Rust source");
                let compact: String = source.split_whitespace().collect();
                assert!(
                    !compact.contains(concat!("CacheKey", "::from_parts")),
                    "use a typed key in {}",
                    path.display()
                );
            }
        }
    }
    let verify = Path::new(env!("CARGO_MANIFEST_DIR"));
    let keys = verify.join("src/lang/cache/keys.rs");
    check(&verify.join("src"), &keys);
    check(&verify.join("../kayo-lang-flow/src"), &keys);
}

#[test]
fn frozen_six_tuple_converts_to_edge_cert_and_judge_key_without_dep_manifest() {
    use crate::lang::v2_store::{EdgeSet, ImportPin, ObligationKey};
    let six = FrozenSixTuple {
        stmt_digest: digest(1),
        subject_bound_impl: digest(2),
        subject_bound_spec: digest(3),
        toolchain_id: digest(4),
        comparator_cfg_digest: digest(5),
        dep_manifest_digest: digest(6),
        claim_digest: digest(10),
    };
    let pin = ImportPin {
        pkg_id: "pkg".to_owned(),
        decl_path: "pkg::step".to_owned(),
        def_interface: digest(7),
        def_semantic: Some(digest(8)),
        edges: EdgeSet::IFACE | EdgeSet::SEM,
    };
    let cert = six.to_edge_cert(
        ObligationKey::Generic,
        vec![pin.clone(), pin.clone()],
        vec!["nanoda".to_owned(), "Lean default".to_owned()],
        vec!["p".to_owned()],
    );
    cert.validate().expect("valid cert");
    assert_eq!(cert.import_pins.len(), 1);
    assert_eq!(cert.kernels_passed, ["Lean default", "nanoda"]);
    assert_eq!(FrozenSixTuple::from_edge_cert(&cert), six);
    assert_eq!(cert.dep_manifest_digest, digest(6));

    let key = six.judge_key(ObligationKey::Generic, vec![pin.clone()]);
    assert_eq!(key, cert.judge_key());
    let bumped_lock = FrozenSixTuple {
        dep_manifest_digest: digest(60),
        ..six
    };
    assert_eq!(
        bumped_lock
            .judge_key(ObligationKey::Generic, vec![pin.clone()])
            .digest(),
        key.digest(),
        "kayo.lock / dep manifest never enters the JudgeKey"
    );
    assert_ne!(bumped_lock.digest(), six.digest());
    let other_claim = FrozenSixTuple {
        claim_digest: digest(61),
        ..six
    };
    assert_ne!(other_claim.digest(), six.digest());
    assert_eq!(six.drift(&bumped_lock), ["dep_manifest_digest"]);
    for (i, field) in FrozenSixTuple::FIELDS.iter().enumerate().take(5) {
        let mut digests = six.digests();
        digests[i] = digest(90);
        let changed = FrozenSixTuple {
            stmt_digest: digests[0],
            subject_bound_impl: digests[1],
            subject_bound_spec: digests[2],
            toolchain_id: digests[3],
            comparator_cfg_digest: digests[4],
            dep_manifest_digest: digests[5],
            claim_digest: six.claim_digest,
        };
        assert_eq!(six.drift(&changed), [*field]);
        let judged = changed
            .judge_key(ObligationKey::Generic, vec![pin.clone()])
            .digest();
        assert_ne!(judged, key.digest(), "{field}");
    }
    assert!(six.drift(&six).is_empty());
}

#[test]
fn frozen_six_tuple_component_digests_are_canonical() {
    let names = ["b".to_owned(), "a".to_owned(), "a".to_owned()];
    let sorted = ["a".to_owned(), "b".to_owned()];
    let cfg = |names: &[String], paranoid| {
        FrozenSixTuple::comparator_digest(
            "Pkg.Challenge",
            "Pkg.Proofs",
            names,
            &["propext", "Quot.sound"],
            paranoid,
            true,
        )
    };
    assert_eq!(cfg(&names, true), cfg(&sorted, true));
    assert_ne!(cfg(&sorted, true), cfg(&sorted, false));
    assert_ne!(cfg(&sorted, true), cfg(&sorted[..1], true));
    let tools = BTreeMap::from([("nanoda".to_owned(), "aa".to_owned())]);
    let bumped = BTreeMap::from([("nanoda".to_owned(), "bb".to_owned())]);
    assert_eq!(
        FrozenSixTuple::toolchain_digest("leanprover/lean4:v4.37.0\n", &tools),
        FrozenSixTuple::toolchain_digest("leanprover/lean4:v4.37.0", &tools)
    );
    assert_ne!(
        FrozenSixTuple::toolchain_digest("leanprover/lean4:v4.37.0", &tools),
        FrozenSixTuple::toolchain_digest("leanprover/lean4:v4.37.0", &bumped)
    );
    assert_ne!(
        FrozenSixTuple::dep_manifest_digest(b"a"),
        FrozenSixTuple::dep_manifest_digest(b"b")
    );
}

#[test]
fn lean_refine_verdict_binds_judge_key_subjects_and_discharges() {
    use crate::lang::v2_store::ObligationKey;
    let six = FrozenSixTuple {
        stmt_digest: digest(1),
        subject_bound_impl: digest(2),
        subject_bound_spec: digest(3),
        toolchain_id: digest(4),
        comparator_cfg_digest: digest(5),
        dep_manifest_digest: digest(6),
        claim_digest: digest(10),
    };
    let base = six.judge_key(ObligationKey::Generic, Vec::new());
    let variants = [
        FrozenSixTuple {
            stmt_digest: digest(9),
            ..six
        },
        FrozenSixTuple {
            subject_bound_impl: digest(9),
            ..six
        },
        FrozenSixTuple {
            subject_bound_spec: digest(9),
            ..six
        },
        FrozenSixTuple {
            toolchain_id: digest(9),
            ..six
        },
        FrozenSixTuple {
            comparator_cfg_digest: digest(9),
            ..six
        },
    ]
    .map(|v| v.judge_key(ObligationKey::Generic, Vec::new()));
    let one = ["p".to_owned()];
    let none: [String; 0] = [];
    let input = sensitive!(LeanRefineVerdictKey {
        judge_key: &base => &variants[0],
        discharged: &one => &none,
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(key.domain, "lean-refine-verdict");
    for (field, judge) in FrozenSixTuple::FIELDS.iter().zip(&variants) {
        let variant = LeanRefineVerdictKey {
            judge_key: judge,
            ..input
        };
        assert_ne!(
            key.digest(),
            variant.to_cache_key(ToolchainId::ephemeral()).digest(),
            "{field}"
        );
    }
    let bumped_lock = FrozenSixTuple {
        dep_manifest_digest: digest(9),
        ..six
    }
    .judge_key(ObligationKey::Generic, Vec::new());
    assert_eq!(
        key.digest(),
        LeanRefineVerdictKey {
            judge_key: &bumped_lock,
            ..input
        }
        .to_cache_key(ToolchainId::ephemeral())
        .digest(),
        "a dependency manifest bump that keeps every pin reuses the verdict"
    );
    assert_eq!(six.toolchain().content_digest(), digest(4));
}
