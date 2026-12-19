//! Differential checks across the surface and serialized-core boundaries.
#![forbid(unsafe_code)]

#[path = "support/seeded.rs"]
mod seeded;

use kayo_dsl::lang::{
    compare::{CompareLeg, canonicalize_val},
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
    eval_fn_with_coverage(spec, name, vec![Val::Str(input.into())], &BTreeMap::new()).0
}

fn compare(ir: &CoreProgram, surface: &CoreProgram, src: &str) -> String {
    let core = elaborate_spec(src).expect("pure program");
    let dump = dump_pure_core(&core).expect("pure core");
    let expected = EvalOutcome::Finished(match eval_program(&core) {
        EvalOutcome::Finished(v) => Val::Ok(Box::new(Val::Str(canonicalize_val(&v)))),
        EvalOutcome::Refused(reason) => Val::Err(Box::new(Val::Str(reason))),
        EvalOutcome::Incomplete { reason } => {
            Val::Err(Box::new(Val::Str(format!("incomplete:{reason}"))))
        }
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
        manifest.spec.legs,
        CompareLeg::CANONICAL.map(CompareLeg::as_str)
    );
    for case in manifest.program {
        assert!(case.expect.is_some(), "unpinned {}", case.id);
        let file = format!("{}.kayo", case.id);
        let original = root.join("../kayo-lang/corpus").join(&file);
        let path = if original.is_file() {
            original
        } else {
            root.join("examples").join(file)
        };
        let src = fs::read_to_string(path).expect("fixture source");
        if case
            .expect
            .as_deref()
            .is_some_and(|s| s.starts_with("refused:"))
        {
            assert_eq!(
                hosted(&surface, "check_kayo_source", &src),
                EvalOutcome::Finished(Val::Ok(Box::new(Val::Str("ok".into())))),
                "{}",
                case.id
            );
        }
        let dump = compare(&ir, &surface, &src);
        assert_eq!(
            dump,
            fs::read_to_string(root.join(case.file)).expect("dump"),
            "stale {}",
            case.id
        );
    }
}
