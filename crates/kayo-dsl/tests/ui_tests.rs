#![forbid(unsafe_code)]
//! UI diagnostic snapshot tests (`tests/ui/{pass,fail}/*.kayo`).

use std::fs;
use std::path::Path;

use kayo_dsl::lang::compile_spec;

#[test]
fn ui_pass_fixtures_compile_across_all_three_backends() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui/pass");
    let mut entries: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/ui/pass")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "expected pass UI fixtures");

    for path in entries {
        let src = fs::read_to_string(&path).expect("read pass fixture");
        let compiled = compile_spec(&src)
            .unwrap_or_else(|err| panic!("pass fixture `{}` failed: {err}", path.display()));
        assert!(!compiled.native.files.is_empty());
        assert!(!compiled.symbolic.files.is_empty());
        assert!(!compiled.lean.files.is_empty());
    }
}

#[test]
fn ui_fail_fixtures_match_expected_diagnostics() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui/fail");
    let mut entries: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/ui/fail")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "expected fail UI fixtures");

    for path in entries {
        let src = fs::read_to_string(&path).expect("read fail fixture");
        let expected = src
            .lines()
            .find_map(|line| line.strip_prefix("// EXPECT_ERROR:").map(str::trim))
            .unwrap_or_else(|| panic!("fail fixture `{}` missing `// EXPECT_ERROR:`", path.display()));
        let err = compile_spec(&src)
            .expect_err(&format!("fail fixture `{}` unexpectedly passed", path.display()));
        let msg = err.to_string();
        assert!(
            msg.contains(expected),
            "fail fixture `{}` error `{msg}` did not contain `{expected}`",
            path.display()
        );
    }
}
