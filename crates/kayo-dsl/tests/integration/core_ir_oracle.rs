//! Differential checks across the surface and serialized-core boundaries.

use crate::support::seeded;

use kayo_dsl::lang::{
    compare::{CompareLeg, canonicalize_val_for},
    core_dump::dump_pure_core,
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage, eval_program},
    core_ir::CoreProgram,
    elaborate_spec,
    flow::KayoFlowManifest,
    project::load_project,
};
use std::{collections::BTreeMap, fs, path::Path};

const SEMANTICS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../semantics");

fn hosted(spec: &CoreProgram, name: &str, input: &str) -> EvalOutcome {
    eval_fn_with_coverage(spec, name, vec![Val::str(input)], &BTreeMap::new()).0
}

fn compare(ir: &CoreProgram, surface: &CoreProgram, src: &str) -> String {
    let core = elaborate_spec(src).expect("pure program");
    let dump = dump_pure_core(&core).expect("pure core");
    let expected = EvalOutcome::Finished(match eval_program(&core) {
        EvalOutcome::Finished(v) => Val::Ok(Box::new(Val::str(canonicalize_val_for(&v, Some(&core))))),
        EvalOutcome::Refused(reason) => Val::Err(Box::new(Val::str(reason))),
        EvalOutcome::Incomplete { reason } => {
            Val::Err(Box::new(Val::str(format!("incomplete:{reason}"))))
        }
        EvalOutcome::SoundnessFault { reason } => panic!("soundness fault: {reason}\n{src}"),
    });
    assert_eq!(
        hosted(ir, "eval_core_dump", &dump),
        expected,
        "{src}\n{dump}"
    );
    assert_eq!(hosted(surface, "eval_kayo_source", src), expected, "{src}");
    dump
}

fn oracles() -> (CoreProgram, CoreProgram) {
    let load = |name: &str| {
        load_project(&Path::new(SEMANTICS).join(name))
            .expect("oracle")
            .core
    };
    (
        load("kayo-lang-ir/kayo.toml"),
        load("kayo-lang/spec/kayo.toml"),
    )
}

#[test]
fn seeded_core_parity() {
    let (ir, surface) = oracles();
    compare(
        &ir,
        &surface,
        "fn f(unconstrained: Int) -> Bool { unconstrained < 2 } test t { f(1) }",
    );
    let mut count = 0;
    for (i, expr) in seeded::expressions().enumerate() {
        let src = format!("{}test p{i} {{ {expr} }}\n", seeded::PRELUDE);
        compare(&ir, &surface, &src);
        count += 1;
    }
    assert!(
        count >= 100,
        "seed {} only exercised {count} cases",
        seeded::SEED
    );
}

#[test]
fn pinned_dumps_are_live() {
    let (ir, surface) = oracles();
    let root = Path::new(SEMANTICS).join("kayo-lang-ir");
    let manifest = KayoFlowManifest::load(&root.join("hillclimb.toml")).expect("manifest");
    assert_eq!(
        manifest.spec_legs(),
        CompareLeg::CANONICAL
    );
    for case in manifest.cases {
        assert!(case.expect.is_some(), "unpinned {}", case.id);
        if case.file.starts_with("syntax-refusals/") {
            continue;
        }
        let fixture = case
            .file
            .strip_prefix("corpus/fmt/")
            .ok()
            .and_then(Path::to_str)
            .and_then(|name| {
                name.strip_suffix(".in.core")
                    .or_else(|| name.strip_suffix(".out.core"))
            });
        let file = format!("{}.kayo", fixture.unwrap_or(&case.id));
        let original = root.join("../kayo-lang/corpus").join(&file);
        let path = if original.is_file() {
            original
        } else {
            root.join("examples").join(file)
        };
        let pinned = fs::read_to_string(root.join(&case.file)).expect("dump");
        if !path.is_file() {
            // Hand-authored IR-only corpus fixture (no paired `.kayo` source): still verify
            // `eval_core_dump` executes cleanly against `case.expect`.
            let out = hosted(&ir, "eval_core_dump", &pinned);
            let actual = match out {
                EvalOutcome::Finished(Val::Ok(v)) => match *v {
                    Val::Str(s) => format!("ok:{s}"),
                    other => panic!("unexpected ok payload for {}: {other:?}", case.id),
                },
                EvalOutcome::Finished(Val::Err(v)) => match *v {
                    Val::Str(s) if s.starts_with("incomplete:") => s.to_string(),
                    Val::Str(s) => format!("refused:{s}"),
                    other => panic!("unexpected err payload for {}: {other:?}", case.id),
                },
                other => panic!("unexpected eval_core_dump outcome for {}: {other:?}", case.id),
            };
            assert_eq!(
                Some(actual.as_str()),
                case.expect.as_deref(),
                "IR-only fixture {} mismatch",
                case.id
            );
            continue;
        }
        let src = fs::read_to_string(path).expect("fixture source");
        if case
            .expect
            .as_deref()
            .is_some_and(|s| s.starts_with("refused:"))
        {
            assert_eq!(
                hosted(&surface, "check_kayo_source", &src),
                EvalOutcome::Finished(Val::Ok(Box::new(Val::str("ok")))),
                "{}",
                case.id
            );
        }
        let dump = compare(&ir, &surface, &src);
        if let Some(name) = fixture {
            assert_eq!(
                hosted(&ir, "eval_core_dump", &pinned),
                hosted(&ir, "eval_core_dump", &dump)
            );
            let formatted = kayo_dsl::lang::fmt::generic::format_grammar_source(&ir.grammars[0], &pinned)
                .expect("format pinned dump");
            let golden = root.join(case.file.with_file_name(format!("{name}.out.core")));
            let golden = fs::read_to_string(golden).expect("golden");
            assert_eq!(formatted, golden, "{}", case.id);
            let fresh = kayo_dsl::lang::fmt::generic::format_grammar_source(&ir.grammars[0], &dump)
                .expect("format generated dump");
            assert_eq!(fresh, golden, "stale {}", case.id);
        } else {
            assert_eq!(dump, pinned, "stale {}", case.id);
        }
    }
}

#[test]
fn native_matches_core_and_oracle_on_all_source_projections_and_dumps() {
    let legs = [CompareLeg::CoreEval, CompareLeg::Native];
    for spec in ["kayo-lang", "kayo-lang-ir"] {
        let path = Path::new(SEMANTICS).join(spec).join("hillclimb.toml");
        let (manifest, _, report) =
            kayo_dsl::lang::flow::run_kayo_flow(&path, Some(&legs), None).expect("flow");
        let modules = manifest.cases.iter().filter(|p| p.modules()).count();
        let singles = manifest.cases.len() - modules;
        let checks = if spec == "kayo-lang" { singles } else { 0 };
        assert_eq!(report.total, singles + checks + modules);
        assert_eq!(report.waived, 0);
        let gaps: Vec<_> = manifest
            .cases
            .iter()
            .filter(|c| c.gap.is_some())
            .map(|c| c.id.as_str())
            .collect();
        let expected_gaps: &[&str] = match spec {
            "kayo-lang" => &[
                "gap-non-terminating-recursion",
                "gap-recursion-through-partial",
                "gap-recursion-in-contract",
                "gap-recursion-through-grammar",
            ],
            _ => &[],
        };
        assert_eq!(gaps, expected_gaps);
        for case in &report.cases {
            assert!(case.holds || case.gap, "{}: {:?}", case.id, case.detail);
            if case.gap {
                assert_eq!(case.legs["core-eval"], case.legs["native"], "{}", case.id);
                continue;
            }
            let oracle = case.oracle.as_ref().expect("oracle or pinned expectation");
            assert_eq!(&case.legs["core-eval"], oracle, "{}", case.id);
            assert_eq!(&case.legs["native"], oracle, "{}", case.id);
        }
    }
}

#[test]
fn comparison_never_discards_a_referenced_grammar() {
    use kayo_dsl::lang::compare::{CanonicalOutcome, evaluate_core_leg};
    let src = include_str!("../../../../semantics/kayo-lang/corpus/grammar-tiers/tier-c.kayo");
    let core = elaborate_spec(src).expect("dependent grammar");
    for leg in [CompareLeg::Native, CompareLeg::Lean] {
        let outcome = evaluate_core_leg(leg, &core);
        if leg == CompareLeg::Lean && !kayo_dsl::lang::compare::lean_toolchain_available() {
            continue;
        }
        assert!(
            matches!(&outcome, CanonicalOutcome::Error { message }
            if message.contains("Tier B/C")),
            "{outcome:?}"
        );
    }
}
