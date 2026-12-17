#![forbid(unsafe_code)]
//! Consolidated real-corpus and end-to-end integration tests for Kayo.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use kayo_bundle::{
    BundleManifest, BundleWriteOptions, ColdProvenanceTable, CollectingTelemetrySink,
    CompiledBundle, NullTelemetrySink,
};
use kayo_check::{
    ActiveKeySource, ArtifactKind, ArtifactStore, CasStore, CaseId, DiscoveryRule, EvaluatorId,
    PreparationTarget, RunArtifact, SpecId, discover_corpus_cases, prepare_haskell_definition,
    prepare_llvm_definition,
};
use kayo_dsl::lang::backend::Backend as _;
use kayo_dsl::lang::backend::symbolic::SymbolicBackend;
use kayo_dsl::lang::compile_spec;
use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_program};
use kayo_dsl::lang::core_ir::IntWidth;
use kayo_dsl::lang::hillclimb::generate_core_mutants;
use kayo_frontend::{
    CompileOptions, CompiledWorkspace, Grammar, Lexer, OuterSentence, PatchOutcome, RulePatch,
    SourceFile, parse_outer_file,
};
use kayo_kore::{
    KastBridgeError, digest_definition, kast_to_definition, parse_definition,
    parse_definition_to_kast, validate_definition,
};
use tempfile::TempDir;

fn kore_native_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore")
}

fn collect_sorted_definition_files(controls_dir: &Path, limit: usize) -> Vec<PathBuf> {
    let mut case_dirs: Vec<PathBuf> = fs::read_dir(controls_dir)
        .expect("controls directory should be readable")
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .filter(|path| path.is_dir())
        .collect();
    case_dirs.sort();

    let mut definitions = Vec::with_capacity(limit);
    for dir in case_dirs {
        let mut kore_files: Vec<PathBuf> = fs::read_dir(&dir)
            .expect("case directory should be readable")
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|path| {
                path.is_file()
                    && path.extension().and_then(std::ffi::OsStr::to_str) == Some("kore")
                    && path.file_name().and_then(std::ffi::OsStr::to_str) != Some("start.kore")
            })
            .collect();
        kore_files.sort();

        for file in kore_files {
            definitions.push(file);
            if definitions.len() >= limit {
                return definitions;
            }
        }
    }
    definitions
}

fn verify_roundtrip_and_prepare(path: &Path, source: &str) -> bool {
    match parse_definition_to_kast(source) {
        Ok(kast) => {
            let from_kast = kast_to_definition(&kast)
                .unwrap_or_else(|err| panic!("KAST decode failed for {}: {err}", path.display()));
            let direct = parse_definition(source).unwrap_or_else(|err| {
                panic!("direct KORE parse failed for {}: {err}", path.display())
            });
            assert_eq!(
                from_kast,
                direct,
                "KAST round-trip mismatch for {}",
                path.display()
            );

            let reparsed = parse_definition(&from_kast.to_kore_string()).unwrap_or_else(|err| {
                panic!("printed KORE reparse failed for {}: {err}", path.display())
            });
            assert_eq!(
                digest_definition(&from_kast),
                digest_definition(&reparsed),
                "printed KORE digest mismatch for {}",
                path.display()
            );

            let llvm_prepared = prepare_llvm_definition(&from_kast);
            assert_eq!(llvm_prepared.target, PreparationTarget::LlvmDirect);
            assert_eq!(
                llvm_prepared.digest,
                digest_definition(&llvm_prepared.definition)
            );

            let haskell_prepared = prepare_haskell_definition(&from_kast);
            assert_eq!(haskell_prepared.target, PreparationTarget::HaskellDirect);
            assert_eq!(
                haskell_prepared.digest,
                digest_definition(&haskell_prepared.definition)
            );
            true
        }
        Err(KastBridgeError::RequiresFallbackParser(_)) => false,
        Err(err) => panic!("unexpected KAST bridge error for {}: {err}", path.display()),
    }
}

#[test]
fn real_kore_controls_roundtrip_and_single_pass_preparation() {
    let controls_dir = kore_native_root().join("controls");
    if !controls_dir.exists() {
        return;
    }

    let sample_files = collect_sorted_definition_files(&controls_dir, 150);
    assert_eq!(
        sample_files.len(),
        150,
        "expected at least 150 KORE definition fixtures under {}",
        controls_dir.display()
    );

    let mut valid_roundtripped = 0_usize;
    let mut fallback_refusals = 0_usize;

    for path in &sample_files {
        let Ok(source) = fs::read_to_string(path) else {
            fallback_refusals += 1;
            continue;
        };
        if verify_roundtrip_and_prepare(path, &source) {
            valid_roundtripped += 1;
        } else {
            fallback_refusals += 1;
        }
    }

    assert!(
        valid_roundtripped >= 50,
        "expected at least 50 valid KORE definitions to round-trip, got {valid_roundtripped} (fallbacks: {fallback_refusals})"
    );
    assert_eq!(valid_roundtripped + fallback_refusals, sample_files.len());
}

#[test]
fn real_kore_syntax_grammar_lexer_and_large_semantics_outer_parse() {
    let native_root = kore_native_root();
    let syntax_path = native_root.join("kore-syntax.k");
    let semantics_path = native_root.join("kore.k");
    if !syntax_path.exists() || !semantics_path.exists() {
        return;
    }

    let syntax_source = fs::read_to_string(&syntax_path).expect("read kore-syntax.k");
    let syntax_outer = parse_outer_file(&syntax_source).expect("parse kore-syntax.k outer file");
    assert!(!syntax_outer.modules.is_empty());

    let grammar = Grammar::from_outer_modules(&syntax_outer.modules, "KORE-NATIVE-SYNTAX")
        .expect("build grammar from kore-syntax.k");
    assert!(!grammar.productions.is_empty());
    assert!(!grammar.tokens.is_empty());

    let lexer = Lexer::from_grammar(&grammar).expect("build hybrid DFA lexer from kore-syntax.k");
    let mut cache = lexer.create_cache();
    let tokens = lexer
        .tokenize("[] module M sort S{} [] endmodule []", &mut cache)
        .expect("tokenize sample KORE snippet with kore-syntax.k lexer");
    assert!(!tokens.is_empty());

    let mut semantics_paths: Vec<PathBuf> = fs::read_dir(&native_root)
        .expect("read kore.k module directory")
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .filter(|path| {
            path.extension().and_then(std::ffi::OsStr::to_str) == Some("k")
                && path
                    .file_name()
                    .and_then(std::ffi::OsStr::to_str)
                    .is_some_and(|name| name.starts_with("kore"))
        })
        .collect();
    semantics_paths.sort();
    assert!(semantics_paths.contains(&semantics_path));

    let mut elapsed = Duration::ZERO;
    let mut bubble_count = 0_usize;
    for path in &semantics_paths {
        let source = fs::read_to_string(path)
            .unwrap_or_else(|err| panic!("read {}: {err}", path.display()));
        let started = Instant::now();
        let outer = parse_outer_file(&source)
            .unwrap_or_else(|err| panic!("parse {} outer file: {err}", path.display()));
        elapsed += started.elapsed();
        assert!(
            !outer.modules.is_empty(),
            "expected at least one module in {}",
            path.display()
        );
        bubble_count += outer
            .modules
            .iter()
            .flat_map(|module| module.sentences.iter())
            .filter(|sentence| matches!(sentence, OuterSentence::Bubble(_)))
            .count();
    }
    assert!(
        bubble_count > 1_000,
        "expected more than 1,000 rule bubbles across kore*.k, found {bubble_count}"
    );
    assert!(
        elapsed < Duration::from_secs(2),
        "outer parsing of kore*.k took {elapsed:?}, exceeding the 2s budget"
    );
}

#[test]
fn real_kore_controls_zero_sidecar_discovery() {
    let native_root = kore_native_root();
    let controls_dir = native_root.join("controls");
    let shared_def = native_root.join("kore.k");
    if !controls_dir.exists() || !shared_def.exists() {
        return;
    }

    let rule = DiscoveryRule::new("*/*.kore").with_shared_definition(shared_def);
    let started = Instant::now();
    let cases = discover_corpus_cases(&controls_dir, &rule)
        .expect("discover real KORE cases without sidecar TOMLs");
    let elapsed = started.elapsed();

    assert!(
        cases.len() > 1_500,
        "expected > 1,500 discovered cases under controls/, found {}",
        cases.len()
    );
    assert!(
        cases.windows(2).all(|pair| pair[0].id < pair[1].id),
        "discovered cases must be in strictly deterministic sorted order"
    );
    assert!(
        elapsed < Duration::from_millis(500),
        "corpus discovery took {elapsed:?}, exceeding the 500ms budget"
    );
}

const PIPELINE_BASE_K: &str = r#"
module PIPELINE-BASE
  syntax Bool ::= "true" [token] | "false" [token]
  syntax Bool [hook(BOOL.Bool)]
  syntax Int ::= r"[0-9]+" [token]
  syntax Int [hook(INT.Int)]
  syntax Int ::= Int "+Int" Int [function, total, hook(INT.add), klabel(addInt), left]
  syntax Bool ::= Int "==Int" Int [function, total, hook(INT.eq), klabel(eqInt)]
endmodule
"#;

fn pipeline_main_k(eval_add_rule: &str) -> String {
    format!(
        r#"
requires "base.k"
module PIPELINE-MAIN
  imports PIPELINE-BASE
  syntax Val ::= Int | Bool
  syntax Exp ::= Val
               | "(" Exp ")" [bracket]
               | Exp "+" Exp [klabel(plus), left]
               | "eval" "(" Exp ")" [function, klabel(eval)]
               | "step" "(" Exp ")" [klabel(step)]

  rule [eval-int]: eval(I:Int) => I
  {eval_add_rule}
  rule [eval-default]: eval(E:Exp) => 0 [owise]
  rule [step-add]: step(A:Int + B:Int) => A +Int B
endmodule
"#
    )
}

fn compile_pipeline_workspace(eval_add_rule: &str) -> CompiledWorkspace {
    let sources = [
        SourceFile::new("base.k", PIPELINE_BASE_K),
        SourceFile::new("main.k", pipeline_main_k(eval_add_rule)),
    ];
    let options = CompileOptions {
        main_file: PathBuf::from("main.k"),
        main_module: "PIPELINE-MAIN".to_owned(),
        syntax_module: None,
        include_dirs: Vec::new(),
        emit_standard_kore: true,
    };
    CompiledWorkspace::compile_from_sources(&sources, &options, &NullTelemetrySink)
        .expect("multi-module pipeline definition should compile")
}

fn verify_cas_storage_and_gc(
    original_manifest: &BundleManifest,
    patched_manifest: &BundleManifest,
) {
    let cas_dir = TempDir::new().expect("create CAS temp dir");
    let store = CasStore::open(cas_dir.path().join("cas")).expect("open CAS store");
    let orig_ref = store
        .put_typed(ArtifactKind::CompiledBundleRef, original_manifest)
        .expect("store original bundle manifest");
    let patched_ref = store
        .put_typed(ArtifactKind::CompiledBundleRef, patched_manifest)
        .expect("store patched bundle manifest");

    let eval_id = EvaluatorId::Baseline(SpecId("pipeline".to_owned()));
    let case_id = CaseId("eval-case".to_owned());
    let run_artifact = RunArtifact {
        evaluator: eval_id.clone(),
        case: case_id.clone(),
        output_digest: patched_manifest.definition_digest,
        steps: 4,
        polls: 12,
    };
    store.put(&run_artifact).expect("store run artifact");
    assert_eq!(
        store.get(&eval_id, &case_id).expect("read run artifact"),
        Some(run_artifact)
    );
    assert_eq!(store.entry_count().expect("entry count before GC"), 3);

    let mut active_digests = BTreeSet::new();
    active_digests.insert(patched_ref);
    let mut active_runs = BTreeSet::new();
    active_runs.insert((eval_id, case_id));

    let report = store
        .gc(&[
            ActiveKeySource::Digests(active_digests),
            ActiveKeySource::RunKeys(active_runs),
        ])
        .expect("CAS GC should succeed");
    assert_eq!(report.total_before, 3);
    assert_eq!(report.kept_entries, 2);
    assert_eq!(report.swept_entries, 1);
    assert_eq!(store.entry_count().expect("entry count after GC"), 2);
    assert!(
        store
            .get_blob(&orig_ref)
            .expect("query swept blob")
            .is_none()
    );
    assert!(
        store
            .get_blob(&patched_ref)
            .expect("query retained blob")
            .is_some()
    );
}

#[test]
fn end_to_end_frontend_bundle_patch_and_cas_gc_pipeline() {
    let original_rule = "rule [eval-add]: eval(A:Int + B:Int) => A +Int B";
    let mutated_rule = "rule [eval-add]: eval(A:Int + B:Int) => A +Int 1 requires B ==Int 0";

    let original = compile_pipeline_workspace(original_rule);
    validate_definition(original.definition()).expect("compiled definition should validate");

    let bundle_dir = TempDir::new().expect("create bundle temp dir");
    let write_opts = BundleWriteOptions {
        emit_standard_kore: true,
        verify_roundtrip: true,
        ..BundleWriteOptions::default()
    };
    let saved_manifest = original
        .bundle()
        .save(
            bundle_dir.path(),
            Some(original.cold_provenance()),
            write_opts,
        )
        .expect("save compiled bundle with round-trip verification");
    let reloaded = CompiledBundle::load(bundle_dir.path()).expect("reload compiled bundle");
    assert_eq!(reloaded.manifest, saved_manifest);
    assert_eq!(reloaded.payload, original.bundle().payload);
    let reloaded_cold = ColdProvenanceTable::load(bundle_dir.path())
        .expect("reload cold provenance side-channel");
    assert_eq!(&reloaded_cold, original.cold_provenance().as_ref());

    let eval_add_idx = original
        .sentence_index_for_label("eval-add")
        .expect("eval-add sentence index");
    let telemetry = CollectingTelemetrySink::new();
    let (outcome, patched_opt) = original
        .patch_rules_to_workspace(
            &[RulePatch {
                sentence_index: eval_add_idx,
                replacement_source: mutated_rule.to_owned(),
            }],
            &telemetry,
        )
        .expect("incremental rule patch should succeed");
    assert_eq!(
        outcome,
        PatchOutcome::Applied {
            reemitted_sentences: 2,
        }
    );
    let patched = patched_opt.expect("patched workspace should be returned");
    assert!(Arc::ptr_eq(original.grammar(), patched.grammar()));
    assert!(Arc::ptr_eq(original.lexer(), patched.lexer()));
    assert!(Arc::ptr_eq(original.sort_dag(), patched.sort_dag()));
    validate_definition(patched.definition()).expect("patched definition should validate");

    let fresh = compile_pipeline_workspace(mutated_rule);
    assert_eq!(patched.definition_digest(), fresh.definition_digest());
    assert_eq!(patched.definition(), fresh.definition());
    assert_ne!(patched.definition_digest(), original.definition_digest());

    verify_cas_storage_and_gc(&original.bundle().manifest, &patched.bundle().manifest);
}

const STATEFUL_MACHINE_SPEC: &str = r"
    enum StepInput {
        Deposit(Int),
        Suspend(Int),
        Resume,
        Retire,
    }

    fn apply_credit(bal: Int, amt: Int) -> Int {
        if amt > 0 { bal + amt } else { bal }
    }

    machine Ledger {
        tapes {
            balance: Int,
            checkpoint: Int,
            inputs: List<StepInput>,
        }

        states {
            Running,
            Suspended,
            Retired,
        }

        rule deposit: Running -> Running {
            inputs: [StepInput::Deposit(amt), rest @ ..] => rest,
            balance: b => apply_credit(b, amt),
        }

        rule suspend: Running -> Suspended {
            inputs: [StepInput::Suspend(cp), rest @ ..] => rest,
            checkpoint: _ => cp,
        }

        rule auto_resume: Suspended -> Running {
            checkpoint: cp => cp,
        } where {
            requires cp == 0;
        }

        rule resume: Suspended -> Running {
            inputs: [StepInput::Resume, rest @ ..] => rest,
            checkpoint: cp => cp,
        } where {
            requires cp != 0;
        }

        rule retire: Running -> Retired {
            inputs: [StepInput::Retire, rest @ ..] => rest,
        }
    }

    test ledger_lifecycle {
        let tr = Ledger::run({
            balance: 10,
            checkpoint: 0,
            inputs: [
                StepInput::Deposit(5),
                StepInput::Suspend(0),
                StepInput::Deposit(7),
                StepInput::Retire,
            ],
        });
        tr.last.tapes.balance
    }
";

#[test]
fn generic_multi_sort_stateful_semantics_lowers_checks_and_mutates() {
    let compiled = compile_spec(STATEFUL_MACHINE_SPEC).expect("compile stateful kayo-lang spec");
    assert!(
        compiled.core.overlaps.unresolved.is_empty(),
        "expected clean overlaps, found: {:?}",
        compiled.core.overlaps.unresolved
    );
    assert_eq!(
        eval_program(&compiled.core),
        EvalOutcome::Finished(Val::Int(IntWidth::Int, 22))
    );

    let kore_file = compiled
        .symbolic
        .files
        .iter()
        .find(|f| f.path == "definition.kore")
        .expect("SymbolicBackend emits definition.kore");
    let def = parse_definition(&kore_file.contents).expect("parse lowered KORE");
    validate_definition(&def).expect("validate lowered KORE");
    assert!(kore_file.contents.contains(r#"hook{}("INT.add")"#));

    let baseline_bundle = CompiledBundle::build(
        "KAYO-SPEC".to_owned(),
        def.clone(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
    .expect("build compiled bundle from lowered spec");
    let bundle_dir = TempDir::new().expect("create DSL bundle dir");
    let saved_manifest = baseline_bundle
        .save(
            bundle_dir.path(),
            None,
            BundleWriteOptions {
                emit_standard_kore: true,
                verify_roundtrip: true,
                ..BundleWriteOptions::default()
            },
        )
        .expect("save and verify DSL bundle");
    let loaded_bundle = CompiledBundle::load(bundle_dir.path()).expect("reload DSL bundle");
    assert_eq!(loaded_bundle.manifest, saved_manifest);

    let llvm_prepared = prepare_llvm_definition(&def);
    let haskell_prepared = prepare_haskell_definition(&def);
    assert_eq!(
        llvm_prepared.digest,
        digest_definition(&llvm_prepared.definition)
    );
    assert_eq!(
        haskell_prepared.digest,
        digest_definition(&haskell_prepared.definition)
    );

    let mutants = generate_core_mutants(&compiled.core, 32);
    assert!(!mutants.is_empty(), "expected generated Core-IR mutants");
    let mut killed = 0_usize;
    for (id, mutated) in &mutants {
        assert_ne!(
            mutated.compute_world1_digest(),
            compiled.core.semantic_digest,
            "mutant `{id}` must change World-1 digest"
        );
        let mutated_sym = SymbolicBackend.emit(mutated).expect("lower mutant to KORE");
        let mutated_kore = mutated_sym
            .files
            .iter()
            .find(|f| f.path == "definition.kore")
            .expect("mutant definition.kore");
        let mutated_def = parse_definition(&mutated_kore.contents).expect("parse mutant KORE");
        validate_definition(&mutated_def).expect("validate mutant KORE");
        if eval_program(mutated) != EvalOutcome::Finished(Val::Int(IntWidth::Int, 22)) {
            killed += 1;
        }
    }
    assert!(killed > 0, "expected stateful test to kill at least one Core-IR mutant");
}
