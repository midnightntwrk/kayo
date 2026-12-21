use super::*;
use std::{fs, path::Path};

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
        assert_ne!(key.digest(), base.to_cache_key(ToolchainId::ephemeral().with_rustc_version("other")).digest());
        base
    }};
}

fn upgraded(key: &CacheKey, old: &CacheKey) {
    assert_eq!(key.domain, old.domain);
    assert_eq!(key.schema_version, old.schema_version + 1);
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
            3,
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
            3,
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

#[test]
fn transform_probe_is_fixed_except_for_toolchain() {
    let key = TransformProbeKey.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(key, legacy("transform-probe", 2, &[b"core-eval", b"k"]));
    assert_ne!(
        key.digest(),
        TransformProbeKey
            .to_cache_key(ToolchainId::ephemeral().with_lean_version("other"))
            .digest()
    );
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
    let input = sensitive!(LeanPackageAuditKey {
        package_digest: digest(1) => digest(2),
        sandboxed: true => false,
        paranoid: false => true,
        statements: &original => &changed,
    });
    let key = input.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(
        key,
        legacy(
            "hillclimb-lean-package-audit",
            4,
            &[&[1; 32], &[1, 0], b"a", b"first", b"z", b"last"]
        )
    );
    upgraded(
        &key,
        &legacy(
            "hillclimb-lean-package-audit",
            3,
            &[&[1; 32], &[1], b"a", b"first", b"z", b"last"],
        ),
    );
    let swapped = LeanPackageAuditKey {
        sandboxed: false,
        paranoid: true,
        ..input
    };
    assert_ne!(
        key.digest(),
        swapped.to_cache_key(ToolchainId::ephemeral()).digest()
    );
    let renamed = LeanPackageAuditKey {
        statements: &statements("b", "first"),
        ..input
    };
    assert_ne!(
        key.digest(),
        renamed.to_cache_key(ToolchainId::ephemeral()).digest()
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
        leg: "core-eval" => "native",
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "mutant-kill-witness",
            1,
            &[
                b"kayo-dsl:v1:mutant-kill-key\0",
                &[1; 32],
                &[2; 32],
                b"core-eval"
            ]
        )
    );
}

#[test]
fn case_witnesses_share_case_tag_but_use_separate_namespaces() {
    let outcome = sensitive!(CaseOutcomeWitnessKey { case_id: "a" => "b" });
    let coverage = sensitive!(CaseRichCoverageKey {
        case_id: "a" => "b",
        schema_dense_digest: [9; 32] => [8; 32],
    });
    let parts: &[&[u8]] = &[b"kayo-dsl:v1:case-id\0", b"a"];
    assert_eq!(
        outcome.to_cache_key(ToolchainId::ephemeral()),
        legacy("case-outcome-witness", 2, parts)
    );
    let coverage_key = coverage.to_cache_key(ToolchainId::ephemeral());
    assert_eq!(
        coverage_key,
        legacy(
            "case-rich-coverage",
            5,
            &[b"kayo-dsl:v1:case-id\0", b"a", &[9; 32]]
        )
    );
    upgraded(
        &coverage_key,
        &legacy(
            "case-rich-coverage",
            4,
            &[b"kayo-dsl:v1:case-id\0", b"a", &[7; 32]],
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
fn query_outcome_binds_class_solver_and_exact_script() {
    let input = sensitive!(Z3QueryOutcomeKey {
        class: Z3ObligationClass::Overlap => Z3ObligationClass::Bound,
        encoding_version: 3 => 4,
        resource_limit: 5_000_000 => 10,
        z3_identity: b"z3:a" => b"z3:b",
        script: "(assert true)" => "(assert false)",
    });
    assert_eq!(
        input.to_cache_key(ToolchainId::ephemeral()),
        legacy(
            "z3-query-outcome",
            1,
            &[
                b"kayo-dsl:v1:z3-query-key\0",
                b"overlap",
                &3u32.to_le_bytes(),
                &5_000_000u64.to_le_bytes(),
                b"z3:a",
                b"(assert true)"
            ]
        )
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
