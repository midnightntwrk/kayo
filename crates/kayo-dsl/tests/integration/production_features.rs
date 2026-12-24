//! Differential 4-leg verification (`core-eval == native == symbolic == lean`) for production
//! `kayo-lang` features: 256-bit `U256`, `Bytes`, extended `List`/`Map`/casts, multi-head list
//! patterns, N-tuples, `else if`, field shorthand, multi-arg hooks, and `kayo.toml` multi-file
//! projects.

use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, compare_core_all_tests, lean_toolchain_available,
};
use kayo_dsl::lang::project::load_project;
use std::fs;

fn active_legs() -> Vec<CompareLeg> {
    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    if lean_toolchain_available() {
        legs.push(CompareLeg::Lean);
    }
    legs
}

#[test]
fn multifile_kayo_toml_diamond_imports_and_private_helpers_agree_across_all_legs() {
    let dir = std::env::temp_dir().join(format!("kayo-proj-test-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp project dir");

    fs::write(
        dir.join("kayo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
    )
    .expect("write kayo.toml");

    // `base.kayo` has a private helper `double_u64` used by `quad_u64` AND a test that must be ignored on import!
    fs::write(
        dir.join("base.kayo"),
        r"
        fn double_u64(x: U64) -> U64 { x + x }
        pub fn quad_u64(x: U64) -> U64 { double_u64(double_u64(x)) }
        test ignored_dep_test { 999 }
        ",
    )
    .expect("write base.kayo");

    fs::write(
        dir.join("mid.kayo"),
        r"
        import base::{quad_u64};
        pub fn quad_plus_one(x: U64) -> U64 { quad_u64(x) + 1 }
        ",
    )
    .expect("write mid.kayo");

    fs::write(
        dir.join("main.kayo"),
        r"
        import base::{quad_u64};
        import mid::{quad_plus_one};
        test t_one { quad_plus_one(10) }
        test t_two { quad_u64(5) + quad_plus_one(5) }
        ",
    )
    .expect("write main.kayo");

    let proj = load_project(&dir).expect("load_project");
    assert_eq!(proj.manifest.name, "demo");
    assert_eq!(proj.core.tests.len(), 2, "imported tests must be excluded");

    let legs = active_legs();
    let results = compare_core_all_tests(&proj.core, &legs);
    assert_eq!(results.len(), 2);
    for (tname, expected) in [("t_one", "int(41)"), ("t_two", "int(41)")] {
        let (_, outcomes) = results
            .iter()
            .find(|(n, _)| n == tname)
            .expect("test result present");
        for (&leg, out) in outcomes {
            assert_eq!(
                out,
                &CanonicalOutcome::Finished {
                    value: expected.to_owned(),
                },
                "multifile test `{tname}` disagreed on leg `{leg:?}`"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
