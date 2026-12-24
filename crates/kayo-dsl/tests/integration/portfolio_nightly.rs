//! Nightly run of the external spec portfolio, a checkout named `semantics` outside this repository.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use kayo_dsl::lang::{
    compare::CompareLeg, elaborate_project_or_path_for_check, flow::run_kayo_flow,
};
use kayo_process::env_config;

const INDEX: &str = "PORTFOLIO.toml";
const MANIFEST: &str = "hillclimb.toml";
/// Manifest limited to the vectors that the built-in adapters accept.
const ACCEPTED_MANIFEST: &str = "hillclimb.accepted.toml";

#[derive(Debug, PartialEq, Eq)]
struct PortfolioSpec {
    name: String,
    manifest: PathBuf,
}

#[derive(Debug, PartialEq, Eq)]
enum Discovery {
    Absent(String),
    Found(Vec<PortfolioSpec>),
}

/// Finds the first root that holds a portfolio index and lists every spec directory below it.
///
/// Returns `Err` if a portfolio exists but its index is unreadable or names a missing spec.
fn discover(roots: &[PathBuf]) -> Result<Discovery, String> {
    let Some(root) = roots.iter().find(|root| root.join(INDEX).is_file()) else {
        let tried: Vec<_> = roots.iter().map(|r| r.display().to_string()).collect();
        return Ok(Discovery::Absent(format!(
            "skipped: no external spec portfolio ({INDEX}) in [{}]",
            tried.join(", ")
        )));
    };
    let index_path = root.join(INDEX);
    let text = fs::read_to_string(&index_path)
        .map_err(|e| format!("read {}: {e}", index_path.display()))?;
    let index: toml::Table =
        toml::from_str(&text).map_err(|e| format!("parse {}: {e}", index_path.display()))?;

    let mut listed = BTreeSet::new();
    let rows = index.get("spec").and_then(toml::Value::as_array);
    for row in rows.into_iter().flatten() {
        let path = row
            .get("path")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| format!("{}: [[spec]] without `path`", index_path.display()))?;
        listed.insert(path.to_owned());
    }

    let mut specs = Vec::new();
    let entries = fs::read_dir(root).map_err(|e| format!("read {}: {e}", root.display()))?;
    for entry in entries {
        let dir = entry
            .map_err(|e| format!("read {}: {e}", root.display()))?
            .path();
        let Some(manifest) = [ACCEPTED_MANIFEST, MANIFEST]
            .iter()
            .map(|name| dir.join(name))
            .find(|path| path.is_file())
        else {
            continue;
        };
        let name = dir
            .file_name()
            .expect("directory entry has a name")
            .to_string_lossy()
            .into_owned();
        listed.remove(&name);
        specs.push(PortfolioSpec { name, manifest });
    }
    if !listed.is_empty() {
        return Err(format!(
            "{} lists specs without a manifest: {listed:?}",
            index_path.display()
        ));
    }
    if specs.is_empty() {
        return Err(format!("{} holds no spec", root.display()));
    }
    specs.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(Discovery::Found(specs))
}

/// The directory of `KAYO_EXTERNAL_SEMANTICS_DIR` when set.
/// Otherwise the `semantics` checkout beside this repository, then the one under the home directory.
fn portfolio_roots() -> Vec<PathBuf> {
    if let Some(dir) = env_config::external_semantics_dir() {
        return vec![dir];
    }
    let mut roots = Vec::new();
    if let Some(parent) = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3) {
        roots.push(parent.join("semantics"));
    }
    if let Some(home) = env_config::home_dir() {
        roots.push(PathBuf::from(home).join("git/workspaces/matching-logic/semantics"));
    }
    roots
}

/// Runs every spec on `core-eval` and returns the number of vectors, or one report per failure.
fn run_portfolio(specs: &[PortfolioSpec]) -> Result<usize, Vec<String>> {
    let mut vectors = 0;
    let mut failures = Vec::new();
    for spec in specs {
        match run_kayo_flow(&spec.manifest, Some(&[CompareLeg::CoreEval]), None) {
            Ok((_, _, report)) => {
                eprintln!(
                    "{}: {}/{} hold in {} ms",
                    spec.name, report.holds, report.total, report.wall_ms
                );
                vectors += report.total;
                if !report.is_clean() {
                    failures.push(format!("{}: {}", spec.name, report.render_text()));
                }
            }
            Err(e) => failures.push(format!("{}: {e}", spec.name)),
        }
    }
    if failures.is_empty() {
        Ok(vectors)
    } else {
        Err(failures)
    }
}

/// Elaborates the `[spec] entry` of a manifest, whatever the version of its case tables.
fn elaborate_spec(spec: &PortfolioSpec) -> Result<(), String> {
    let text = fs::read_to_string(&spec.manifest).map_err(|e| format!("{}: {e}", spec.name))?;
    let manifest: toml::Table =
        toml::from_str(&text).map_err(|e| format!("{}: {e}", spec.name))?;
    let entry = manifest
        .get("spec")
        .and_then(|table| table.get("entry"))
        .and_then(toml::Value::as_str)
        .ok_or_else(|| format!("{}: manifest without `[spec] entry`", spec.name))?;
    elaborate_project_or_path_for_check(&spec.manifest.with_file_name(entry))
        .map(|_| ())
        .map_err(|e| format!("{}: {e}", spec.name))
}

/// Lists the portfolio, or prints the reason of the skip and returns `None`.
fn portfolio() -> Option<Vec<PortfolioSpec>> {
    match discover(&portfolio_roots()).expect("portfolio index") {
        Discovery::Absent(reason) => {
            eprintln!("{reason}");
            None
        }
        Discovery::Found(specs) => Some(specs),
    }
}

fn assert_no_failures(specs: &[PortfolioSpec], failures: &[String]) {
    assert!(
        failures.is_empty(),
        "{} of {} specs fail:\n{}",
        failures.len(),
        specs.len(),
        failures.join("\n")
    );
}

#[test]
#[ignore = "nightly external portfolio"]
fn external_portfolio_specs_elaborate() {
    let Some(specs) = portfolio() else { return };
    let failures: Vec<_> = specs
        .iter()
        .filter_map(|spec| elaborate_spec(spec).err())
        .collect();
    assert_no_failures(&specs, &failures);
}

#[test]
#[ignore = "nightly external portfolio"]
fn external_portfolio_vectors_hold_on_core_eval() {
    kayo_flow_adapters::register_builtin_adapters();
    let Some(specs) = portfolio() else { return };
    match run_portfolio(&specs) {
        Ok(vectors) => assert!(vectors > 0, "portfolio has no vectors"),
        Err(failures) => assert_no_failures(&specs, &failures),
    }
}

fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
    fs::write(path, text).expect("write");
}

#[test]
fn absent_portfolio_is_skipped_with_a_diagnostic() {
    let temp = tempfile::tempdir().expect("tempdir");
    let missing = temp.path().join("missing");
    let unindexed = temp.path().join("unindexed");
    write(&unindexed, "alpha/hillclimb.toml", "");

    let Ok(Discovery::Absent(reason)) = discover(&[missing.clone(), unindexed.clone()]) else {
        panic!("a root without {INDEX} is not a portfolio");
    };
    assert!(reason.starts_with("skipped: "), "{reason}");
    for root in [missing, unindexed] {
        assert!(reason.contains(&root.display().to_string()), "{reason}");
    }
    assert!(matches!(discover(&[]), Ok(Discovery::Absent(_))));
}

#[test]
fn discovery_lists_every_spec_directory_in_name_order() {
    let temp = tempfile::tempdir().expect("tempdir");
    let root = temp.path().join("semantics");
    write(&root, INDEX, "[[spec]]\nname = \"beta\"\npath = \"beta\"\n");
    write(&root, "beta/hillclimb.toml", "");
    write(&root, "beta/hillclimb.accepted.toml", "");
    write(&root, "alpha/hillclimb.toml", "");
    write(&root, "_tools/readme.txt", "");

    assert_eq!(
        discover(&[temp.path().join("missing"), root.clone()]),
        Ok(Discovery::Found(vec![
            PortfolioSpec {
                name: "alpha".to_owned(),
                manifest: root.join("alpha/hillclimb.toml"),
            },
            PortfolioSpec {
                name: "beta".to_owned(),
                manifest: root.join("beta/hillclimb.accepted.toml"),
            },
        ]))
    );
}

#[test]
fn damaged_portfolio_is_an_error_instead_of_a_skip() {
    let temp = tempfile::tempdir().expect("tempdir");
    let roots = [temp.path().to_path_buf()];

    write(temp.path(), INDEX, "");
    assert!(discover(&roots).expect_err("no specs").contains("no spec"));

    write(temp.path(), "alpha/hillclimb.toml", "");
    write(temp.path(), INDEX, "[[spec]]\npath = \"gone\"\n");
    assert!(discover(&roots).expect_err("missing spec").contains("gone"));

    write(temp.path(), INDEX, "[[spec]]\nname = \"alpha\"\n");
    assert!(discover(&roots).expect_err("no path").contains("without `path`"));

    write(temp.path(), INDEX, "[[spec]");
    assert!(discover(&roots).expect_err("bad toml").contains("parse"));
}

#[test]
fn portfolio_run_separates_passing_and_failing_specs() {
    let temp = tempfile::tempdir().expect("tempdir");
    let root = temp.path();
    let spec = "pub fn eval_source(src: Str) -> Result<Str, Str> { Result::Ok(src) }\n";
    let manifest = |expect: &str| {
        format!(
            "[spec]\nentry = \"spec.kayo\"\ndriver = \"source\"\neval = \"eval_source\"\n\n[[case]]\nid = \"echo\"\nfile = \"echo.txt\"\nexpect = \"ok:{expect}\"\n"
        )
    };
    write(root, INDEX, "");
    for (name, expect) in [("bad", "b"), ("good", "a")] {
        write(root, &format!("{name}/spec.kayo"), spec);
        write(root, &format!("{name}/echo.txt"), "a");
        write(root, &format!("{name}/hillclimb.toml"), &manifest(expect));
    }
    let Ok(Discovery::Found(specs)) = discover(&[root.to_path_buf()]) else {
        panic!("portfolio in temp dir");
    };
    assert_eq!(elaborate_spec(&specs[0]), Ok(()));
    write(root, "bad/spec.kayo", "pub fn eval_source(");
    assert!(elaborate_spec(&specs[0]).is_err());
    write(root, "bad/spec.kayo", spec);

    assert_eq!(run_portfolio(&specs[1..]), Ok(1));
    let failures = run_portfolio(&specs).expect_err("one spec fails");
    assert_eq!(failures.len(), 1, "{failures:?}");
    assert!(failures[0].starts_with("bad: "), "{failures:?}");
}
