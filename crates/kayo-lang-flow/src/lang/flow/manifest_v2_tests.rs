//! Manifest v2: corpus discovery, domains, subjects, and domain-scoped audits.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use tempfile::TempDir;

use super::manifest_v2::{
    CheckRelation, DomainExpr, DomainPredicate, DomainResolver, ExpandedCase, MAX_CALL_DEPTH,
    SubjectRole,
};
use super::{
    Domain, KayoFlowCaseReport, KayoFlowManifest, KayoFlowMutationInput, NormativeLimits,
    ProjectedOutcome, evaluate_cross_projection_checks, kills_on, prepare_kayo_flow,
    run_kayo_flow, run_kayo_flow_mutations, source_corpus_files,
};
use crate::lang::audit::review::CaseReviewStatus;
use crate::lang::audit::{
    AuditOptions, AuditReport, AxisStatus, CaseKind, CorpusPruneReport, GapSeverity,
    LegCellStatus, render_prune_text, run_audit,
};
use crate::lang::compare::{CompareLeg, LegVerdict, RefusalPhase};

const SPEC: &str = "[spec]\nentry = \"spec.kayo\"\ndriver = \"source\"\n";

fn tree(files: &[(&str, &str)]) -> TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    dir
}

fn write(root: &Path, path: &str, text: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
    fs::write(path, text).expect("write");
}

fn load(dir: &TempDir, manifest: &str) -> Result<KayoFlowManifest, String> {
    let path = dir.path().join("hillclimb.toml");
    fs::write(&path, format!("{SPEC}{manifest}")).expect("manifest");
    KayoFlowManifest::load(&path).map_err(|e| e.to_string())
}

fn load_err(dir: &TempDir, manifest: &str) -> String {
    load(dir, manifest).expect_err("manifest must be rejected")
}

fn assert_rejects(dir: &TempDir, manifest: &str, needle: &str) {
    let err = load_err(dir, manifest);
    assert!(err.contains(needle), "expected {needle:?} in {err:?}");
}

fn ids(manifest: &KayoFlowManifest) -> Vec<&str> {
    manifest.cases.iter().map(|p| p.id.as_str()).collect()
}

#[test]
fn corpus_discovery_sorts_excludes_and_orders_after_explicit_cases() {
    let dir = tree(&[
        ("corpus/b.txt", "b"),
        ("corpus/a.txt", "a"),
        ("corpus/B.txt", "B"),
        ("corpus/skip/x.txt", "x"),
        ("corpus/draft-1.txt", "d"),
        ("corpus/note.md", "n"),
        ("deep/z/2.txt", "2"),
        ("deep/a/1.txt", "1"),
        ("solo.txt", "s"),
    ]);
    let manifest = load(
        &dir,
        r#"
[[case]]
id = "solo"
file = "solo.txt"

[[corpus]]
name = "deep"
globs = ["deep/**/*.txt"]

[[corpus]]
name = "flat"
glob = "corpus/*.txt"
exclude = ["corpus/draft-*"]
tags = ["flat"]
budget = { call_fuel = 7 }
"#,
    )
    .expect("load");
    assert_eq!(ids(&manifest), ["solo", "B", "a", "b", "a/1", "z/2"]);
    let a = &manifest.cases[2];
    assert_eq!(a.corpus.as_deref(), Some("flat"));
    assert_eq!(a.tags, ["flat"]);
    assert_eq!(manifest.limits_for(a).call_fuel, 7);
    assert_eq!(manifest.limits_for(&manifest.cases[0]), NormativeLimits::DEFAULT);

    let owned: BTreeSet<_> = source_corpus_files(dir.path())
        .expect("files")
        .into_iter()
        .map(|p| p.strip_prefix(dir.path()).unwrap_or(&p).display().to_string())
        .collect();
    let expected = ["corpus/B.txt", "corpus/a.txt", "corpus/b.txt", "deep/a/1.txt", "deep/z/2.txt", "solo.txt"];
    let canonical = fs::canonicalize(dir.path()).expect("canonicalize");
    let owned: BTreeSet<_> = owned
        .iter()
        .map(|p| {
            Path::new(p)
                .strip_prefix(&canonical)
                .map_or_else(|_| p.clone(), |p| p.display().to_string())
        })
        .collect();
    assert_eq!(owned, expected.map(str::to_owned).into());
}

#[test]
fn corpus_expectations_index_resolves_over_corpus_defaults() {
    let dir = tree(&[
        ("c/a.txt", "a"),
        ("c/b.txt", "b"),
        ("c/d.txt", "d"),
        (
            "c/expectations.toml",
            r#"
[a]
expect = "ok:1"
tags = ["core"]
budget = { call_depth = 9 }

["c/b.txt"]
expect = "ok:2"
gap = "ok:unsupported"

[d]
waive = "out of scope"
"#,
        ),
    ]);
    let corpus = r#"
[[corpus]]
name = "c"
glob = "c/*"
tags = ["base"]
expectations = "c/expectations.toml"
budget = { call_fuel = 5, call_depth = 3 }
"#;
    let manifest = load(&dir, corpus).expect("load");
    let [a, b, d] = manifest.cases.as_slice() else {
        panic!("the index file is not a case: {:?}", ids(&manifest));
    };
    assert_eq!(a.expect.as_deref(), Some("ok:1"));
    assert_eq!(a.tags, ["base", "core"]);
    let limits = manifest.limits_for(a);
    assert_eq!((limits.call_fuel, limits.call_depth), (5, 9));
    assert_eq!(b.expect.as_deref(), Some("ok:2"));
    assert!(b.gap.is_some());
    assert_eq!(d.waive.as_deref(), Some("out of scope"));

    write(dir.path(), "c/expectations.toml", "[missing]\nexpect = \"ok:1\"\n");
    assert_rejects(&dir, corpus, "does not own: missing");
    write(dir.path(), "c/expectations.toml", "[a]\ntime_ms = 1\n");
    assert_rejects(&dir, corpus, "unknown field `time_ms`");
    write(
        dir.path(),
        "c/expectations.toml",
        "[a]\nexpect = \"ok:1\"\n[\"c/a.txt\"]\nexpect = \"ok:2\"\n",
    );
    assert_rejects(&dir, corpus, "both its ID and its path");
    write(dir.path(), "c/expectations.toml", "[a]\nbudget = { call_depth = 0 }\n");
    assert_rejects(&dir, corpus, "call_depth = 0");
}

#[test]
fn corpus_sidecars_supply_trimmed_expectations() {
    let dir = tree(&[
        ("c/a.txt", "a"),
        ("c/a.expect", "\n  ok:1\n"),
        ("c/b.txt", "b"),
        ("c/b.expect", "refused:x"),
    ]);
    let corpus = "[[corpus]]\nname = \"c\"\nglob = \"c/*\"\nexpect_ext = \".expect\"\n";
    let manifest = load(&dir, corpus).expect("load");
    let pins: Vec<_> = manifest
        .cases
        .iter()
        .map(|p| (p.id.as_str(), p.expect.as_deref()))
        .collect();
    assert_eq!(pins, [("a", Some("ok:1")), ("b", Some("refused:x"))]);

    write(dir.path(), "index.toml", "[a]\nexpect = \"ok:1\"\n");
    assert_rejects(
        &dir,
        &format!("{corpus}expectations = \"index.toml\"\n"),
        "both an `expectations` outcome and a sidecar",
    );
    fs::write(dir.path().join("c/b.expect"), " \n").expect("empty sidecar");
    assert_rejects(&dir, corpus, "is empty");
    fs::remove_file(dir.path().join("c/b.expect")).expect("remove sidecar");
    assert_rejects(&dir, corpus, "case `b` has no expected-outcome sidecar");
}

#[test]
fn corpus_paths_are_confined_to_the_manifest_directory() {
    let outer = tree(&[("secret.txt", "s"), ("m/c/a.txt", "a")]);
    let load = |manifest: &str| {
        let path = outer.path().join("m/hillclimb.toml");
        fs::write(&path, format!("{SPEC}{manifest}")).expect("manifest");
        KayoFlowManifest::load(&path).map_err(|e| e.to_string())
    };
    let absolute = format!("{}/*.txt", outer.path().display());
    for glob in ["../*.txt", "c/../../*.txt", &absolute] {
        let err = load(&format!("[[corpus]]\nname = \"c\"\nglob = \"{glob}\"\n"))
            .expect_err("escaping glob");
        assert!(err.contains("without `..`"), "{err}");
    }
    let corpus = "[[corpus]]\nname = \"c\"\nglob = \"c/*.txt\"\n";
    assert!(load(&format!("{corpus}expectations = \"../secret.txt\"\n")).is_err());
    assert_eq!(load(corpus).expect("load").cases.len(), 1);

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let link = outer.path().join("m/c/link.txt");
        symlink(outer.path().join("secret.txt"), &link).expect("symlink");
        assert!(load(corpus).is_err(), "a symlink must not leave the manifest directory");
        fs::remove_file(&link).expect("remove symlink");
        symlink(outer.path(), outer.path().join("m/c/up")).expect("symlink");
        let err = load(corpus).expect_err("symlinked directory");
        assert!(err.contains("symlinked directory"), "{err}");
        assert!(load(&format!("{corpus}exclude = [\"c/up\"]\n")).is_ok());
    }
}

#[test]
fn case_ownership_is_disjoint() {
    let dir = tree(&[("c/a.txt", "a"), ("d/a.txt", "a"), ("d/b.txt", "b")]);
    let corpus = |name: &str, glob: &str| {
        format!("[[corpus]]\nname = \"{name}\"\nglob = \"{glob}\"\n")
    };
    let c = corpus("c", "c/*.txt");
    assert_rejects(&dir, &format!("{c}{}", corpus("c2", "c/a*")), "owned by both");
    assert_rejects(
        &dir,
        &format!("{c}[[case]]\nid = \"other\"\nfile = \"c/a.txt\"\n"),
        "owned by both [[case]] `other` and [[corpus]] `c`",
    );
    assert_rejects(&dir, &format!("{c}{}", corpus("d", "d/*.txt")), "duplicate case ID `a`");
    assert_rejects(
        &dir,
        &format!("{c}[[case]]\nid = \"a\"\nfile = \"d/b.txt\"\n"),
        "duplicate case ID `a`",
    );
    assert_rejects(&dir, &format!("{c}{c}"), "duplicate [[corpus]] name `c`");
    assert_rejects(&dir, &corpus("none", "c/*.md"), "discovers no file");
    assert_rejects(&dir, "[[corpus]]\nname = \"c\"\n", "requires a `glob` or `globs`");
    assert_rejects(
        &dir,
        &format!("{c}budget = {{ time_ms = 1 }}\n"),
        "unknown field `time_ms`",
    );
    assert_rejects(
        &dir,
        "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\ncorpus = \"ghost\"\n",
        "unknown corpus `ghost`",
    );
}

#[test]
fn call_depth_outside_the_evaluator_stack_is_rejected() {
    let dir = tree(&[("c/a.txt", "a")]);
    let case = "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\n";
    let sites = |depth: usize| {
        [
            format!("{case}[budget]\ncall_depth = {depth}\n"),
            format!("{case}budget = {{ call_depth = {depth} }}\n"),
            format!(
                "[[corpus]]\nname = \"c\"\nglob = \"c/*\"\nbudget = {{ call_depth = {depth} }}\n"
            ),
        ]
    };
    for depth in [0, MAX_CALL_DEPTH + 1] {
        for manifest in sites(depth) {
            assert_rejects(&dir, &manifest, &format!("call_depth = {depth} is outside 1..=8192"));
        }
    }
    for depth in [1, MAX_CALL_DEPTH] {
        for manifest in sites(depth) {
            load(&dir, &manifest).expect("supported depth");
        }
    }
}

#[test]
fn domains_are_read_only_and_acyclic() {
    let dir = tree(&[("c/a.txt", "a")]);
    let c = "[[corpus]]\nname = \"c\"\nglob = \"c/*\"\n";
    for field in ["budget = { call_fuel = 1 }", "expect = \"x\"", "gap = \"x\"", "waive = \"x\"", "file = \"x\"", "files = [\"x\"]"] {
        let name = field.split(' ').next().expect("field name");
        let needle = format!("unknown field `{name}`");
        assert_rejects(&dir, &format!("{c}[domain.d]\ncorpus = \"c\"\n{field}\n"), &needle);
        assert_rejects(
            &dir,
            &format!("{c}[review]\ndomain = {{ corpus = \"c\", {field} }}\n"),
            &needle,
        );
    }
    let cases = [
        ("[domain.x]\nany = [\"y\"]\n[domain.y]\nall = [{ any = [\"x\"] }]\n", "domain cycle: x -> y -> x"),
        ("[domain.x]\nany = [\"x\"]\n", "domain cycle: x -> x"),
        ("[domain.x]\nany = [\"ghost\"]\n", "unknown domain `ghost`"),
        ("[domain.x]\ncorpus = \"ghost\"\n", "unknown corpus `ghost`"),
        ("[domain.x]\ncases = [\"ghost\"]\n", "unknown case `ghost`"),
        ("[domain.x]\nregex = \"(\"\n", "invalid domain regex"),
        ("[domain.x]\nglob = \"[\"\n", "invalid glob"),
        ("[domain.x]\n", "declares no criterion"),
        ("[domain.all]\ncorpus = \"c\"\n", "`all` is reserved"),
        ("[domain.c]\ntags = [\"t\"]\n", "names both a [[corpus]] and a [domain.c]"),
        ("[coverage]\ndomain = \"ghost\"\n", "unknown domain `ghost`"),
        ("[coverage]\ndomain = { tags = [\"none\"] }\n", "matches no case"),
        ("[mutations]\nlimit = 1\n", "unknown field `limit`"),
    ];
    for (domain, needle) in cases {
        assert_rejects(&dir, &format!("{c}{domain}"), needle);
    }
}

#[test]
fn domain_predicates_select_cases() {
    let tags = |names: &[&str]| names.iter().map(|t| (*t).to_owned()).collect::<Vec<_>>();
    let (core, slow, none) = (tags(&["core", "fast"]), tags(&["core", "slow"]), tags(&[]));
    let case = |id, corpus, tags, shape, paths: &[&str]| ExpandedCase {
        id,
        corpus,
        tags,
        shape,
        paths: paths.iter().map(|p| (*p).to_owned()).collect(),
    };
    let cases = [
        case("a1", Some("c"), &core, Domain::Single, &["c/a1.k"]),
        case("a2", Some("c"), &slow, Domain::Single, &["c/sub/a2.k"]),
        case("m", None, &none, Domain::Modules, &["m/main.k", "m/lib.k"]),
    ];
    let domains: BTreeMap<String, DomainPredicate> = toml::from_str(
        "[quick]\ntags = [\"core\"]\nexclude_tags = [\"slow\"]\n[either]\nany = [\"quick\", { shape = \"modules\" }]\n",
    )
    .expect("domains");
    let resolver = DomainResolver::new(
        BTreeSet::from(["c".to_owned()]),
        &domains,
        cases.iter().map(|c| c.id.to_owned()).collect(),
    )
    .expect("resolver");
    let table = [
        (r#""all""#, "a1 a2 m"),
        (r#""c""#, "a1 a2"),
        (r#""quick""#, "a1"),
        (r#""either""#, "a1 m"),
        (r#"{ corpus = "c" }"#, "a1 a2"),
        (r#"{ corpora = ["c"], cases = ["a2", "m"] }"#, "a2"),
        (r#"{ glob = "c/*.k" }"#, "a1"),
        (r#"{ globs = ["c/**/*.k", "m/lib.k"] }"#, "a1 a2 m"),
        (r#"{ exclude_glob = ["m/lib.k", "c/a1.k"] }"#, "a2"),
        (r#"{ regex = "^a\\d$" }"#, "a1 a2"),
        (r#"{ regex = "sub/" }"#, "a2"),
        (r#"{ tags = ["core", "fast"] }"#, "a1"),
        (r#"{ any_tags = ["fast", "slow"] }"#, "a1 a2"),
        (r#"{ exclude_tags = ["slow"] }"#, "a1 m"),
        (r#"{ shape = "single" }"#, "a1 a2"),
        (r#"{ shape = "modules" }"#, "m"),
        (r#"{ all = ["c", { tags = ["slow"] }] }"#, "a2"),
        (r#"{ any = ["quick", { cases = ["m"] }], shape = "modules" }"#, "m"),
    ];
    for (source, want) in table {
        let mut row: BTreeMap<String, DomainExpr> =
            toml::from_str(&format!("domain = {source}")).expect("domain expression");
        let expr = row.remove("domain").expect("domain");
        let got: Vec<_> = cases
            .iter()
            .filter(|case| resolver.matches(&expr, case).expect("match"))
            .map(|case| case.id)
            .collect();
        assert_eq!(got.join(" "), want, "{source}");
    }
}

#[test]
fn subjects_default_to_core_eval_and_are_validated() {
    let dir = tree(&[("c/a.txt", "a"), ("c/b.txt", "b")]);
    let c = "[[corpus]]\nname = \"c\"\nglob = \"c/*\"\n";
    let default = load(&dir, c).expect("default");
    let roles: Vec<_> = default.subject.iter().map(|s| (s.role, s.label())).collect();
    assert_eq!(roles, [(SubjectRole::Spec, "core-eval")]);
    assert_eq!(default.oracle_label(), "none");
    assert!(default.object_legs().is_empty() && !default.proves_objects());

    let v2 = load(
        &dir,
        &format!(
            "{c}[[subject]]\nkind = \"native\"\n[[subject]]\nkind = \"core-eval\"\ndomain = {{ cases = [\"a\"] }}\n[[subject]]\nkind = \"native\"\nrole = \"object\"\nprove = true\njobs = 2\ndomain = {{ cases = [\"b\"] }}\n"
        ),
    )
    .expect("v2");
    assert_eq!(v2.spec_legs(), [CompareLeg::Native, CompareLeg::CoreEval]);
    assert_eq!(v2.object_legs(), [CompareLeg::Native]);
    assert_eq!((v2.proves_objects(), v2.worker_jobs()), (true, Some(2)));
    let [a, b] = v2.cases.as_slice() else { panic!("two cases") };
    assert!(v2.leg_in_domain(a, None, CompareLeg::CoreEval));
    assert!(!v2.leg_in_domain(b, None, CompareLeg::CoreEval));
    assert!(v2.leg_in_domain(b, None, CompareLeg::Native));
    assert!(!v2.object_leg_in_domain(a, CompareLeg::Native));
    assert!(v2.object_leg_in_domain(b, CompareLeg::Native));
    assert!(!v2.proves_object(a) && v2.proves_object(b));

    let native = "[[subject]]\nkind = \"native\"\n";
    let cases = [
        (format!("{c}{native}{native}"), "duplicate [[subject]] name `native`"),
        (format!("{c}[[subject]]\nkind = \"ghost\"\n"), "[[subject]] `ghost`"),
        (format!("{c}{native}prove = true\n"), "`prove` requires role `object`"),
        (format!("{c}{native}time_ms = 0\n"), "host limits must be positive"),
        (format!("{c}{native}call_fuel = 1\n"), "unknown field `call_fuel`"),
        (format!("{c}{native}cmd = [\"x\"]\n"), "`cmd` is required by"),
        (
            format!("{c}[[subject]]\nkind = \"none\"\nrole = \"oracle\"\n"),
            "declare no `role = \"spec\"` subject",
        ),
        (
            format!("{c}{native}domain = {{ cases = [\"a\"] }}\n"),
            "case `b` is outside the domain of every spec",
        ),
        (
            format!("{c}{native}[[projection]]\nname = \"p\"\nsubjects = [\"ghost\"]\n"),
            "unknown spec or oracle subject `ghost`",
        ),
    ];
    for (manifest, needle) in cases {
        assert_rejects(&dir, &manifest, needle);
    }
}

#[test]
fn manifest_v1_keys_are_rejected_with_their_replacement() {
    let dir = tree(&[("c/a.txt", "a")]);
    let case = "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\n";
    let table = [
        ("[[program]]\nid = \"a\"\n".to_owned(), "`program` was removed", "`[[case]]`"),
        ("[oracle]\nkind = \"none\"\n".to_owned(), "`oracle` was removed", "role = \"oracle\""),
        ("legs = [\"native\"]\n".to_owned(), "`legs` in `spec` was removed", "`[[subject]]`"),
        (
            "[[projection]]\nname = \"p\"\napplies_to = \"single\"\n".to_owned(),
            "`applies_to` in `projection` was removed",
            "`domain = { shape = \"single\" }`",
        ),
        (
            format!("{case}object_legs = [\"native\"]\n"),
            "`object_legs` in `case` was removed",
            "role = \"object\"",
        ),
        (
            "[budget]\nmax_depth = 7\n".to_owned(),
            "`max_depth` in `budget` was removed",
            "`call_depth`",
        ),
        (
            "[budget]\nwork_factor = 4\n".to_owned(),
            "`work_factor` in `budget` was removed",
            "`call_fuel`",
        ),
    ];
    for (manifest, removed, replacement) in table {
        let err = load_err(&dir, &manifest);
        assert!(err.contains(removed) && err.contains(replacement), "{manifest}: {err}");
    }
}

#[test]
fn a_kayo_dsl_oracle_is_recognized_under_both_spellings() {
    let dir = tree(&[("c/a.txt", "a")]);
    let compares = |oracle: &str| {
        let manifest = format!(
            "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\n[[subject]]\nkind = \"core-eval\"\n[[subject]]\nkind = \"{oracle}\"\nrole = \"oracle\"\n"
        );
        load(&dir, &manifest).expect("load").compares_with_kayo_dsl()
    };
    assert!(compares("kayo-dsl") && compares("kayo-dsl-eval"));
    assert!(!compares("expected") && !compares("kayo-dsl-check"));
}

#[test]
fn a_module_projection_is_never_the_primary_single_file_evaluator() {
    let dir = tree(&[("c/a.txt", "a")]);
    let base = "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\n[domain.graphs]\nshape = \"modules\"\n";
    for domain in ["\"graphs\"", "{ shape = \"modules\" }"] {
        let manifest = format!(
            "{base}[[projection]]\nname = \"m\"\neval = \"check_modules\"\ndomain = {domain}\n[[projection]]\nname = \"s\"\neval = \"eval_single\"\n"
        );
        let manifest = load(&dir, &manifest).expect("load");
        assert_eq!(manifest.primary_source_eval(), "eval_single", "{domain}");
    }
}

#[test]
fn projection_domains_select_vectors_and_bind_subjects() {
    let dir = tree(&[
        ("spec.kayo", "fn eval_source(s: Str) -> Str { s } fn twice(s: Str) -> Str { s + s }"),
        ("c/a.txt", "a"),
        ("c/b.txt", "b"),
    ]);
    load(
        &dir,
        r#"
[[corpus]]
name = "c"
glob = "c/*.txt"
[[subject]]
kind = "core-eval"
[[subject]]
kind = "native"
[[projection]]
name = "one"
[[projection]]
name = "two"
eval = "twice"
domain = { cases = ["b"] }
subjects = ["native"]
"#,
    )
    .expect("load");
    let (manifest, loaded) =
        prepare_kayo_flow(&dir.path().join("hillclimb.toml"), None).expect("prepare");
    let vectors: Vec<_> = loaded.vectors.iter().flat_map(|(_, vs)| vs).collect();
    let names: Vec<_> = vectors.iter().map(|v| v.id.as_str()).collect();
    assert_eq!(names, ["a", "b", "b::two"]);
    let plan = [CompareLeg::CoreEval, CompareLeg::Native];
    let legs = |index| {
        manifest
            .legs_for_projection(manifest.projection_for(vectors[index]), &plan)
            .expect("legs")
    };
    assert_eq!(legs(1), plan);
    assert_eq!(legs(2), [CompareLeg::Native]);
}

const MIXED_SPEC: &str = r#"
partial fn count(n: Int) -> Int { if n == 0 { 0 } else { count(n - 1) } }
fn core_only(s: Str) -> Str { "ok:core" }
fn regression_only(s: Str) -> Str { "ok:regression" }
fn eval_source(s: Str) -> Str {
    if (s == "core") { core_only(s) }
    else if (s == "heavy") { if count(200000) == 0 { "ok:heavy" } else { "ok:wrong" } }
    else { regression_only(s) }
}
"#;

const MIXED_MANIFEST: &str = r#"
[[corpus]]
name = "core"
glob = "core/*.txt"
budget = { call_fuel = 100_000 }

[[corpus]]
name = "regression"
glob = "regression/*.txt"
budget = { call_fuel = 500_000 }

[[subject]]
kind = "native"

[[subject]]
kind = "core-eval"
domain = "core"

[coverage]
domain = "core"

[mutations]
domain = "core"

[review]
domain = "core"
"#;

/// Four `core` cases and six `regression` cases, two of which need the raised `call_fuel`.
fn mixed_tree() -> TempDir {
    let dir = tree(&[
        ("spec.kayo", MIXED_SPEC),
        (
            "MUTATIONS.toml",
            r#"
[[mutation]]
id = "core-branch"
[[mutation.edit]]
file = "spec.kayo"
find = "ok:core"
replace = "ok:mutant"

[[mutation]]
id = "regression-branch"
[[mutation.edit]]
file = "spec.kayo"
find = "ok:regression"
replace = "ok:mutant"
"#,
        ),
    ]);
    for i in 0..4 {
        write(dir.path(), &format!("core/c{i}.txt"), "core");
    }
    for i in 0..6 {
        let text = if i < 2 { "heavy" } else { "light" };
        write(dir.path(), &format!("regression/r{i}.txt"), text);
    }
    dir
}

/// Gate failures other than the disabled fuzzer and the transform self-check, which do not depend
/// on the corpus.
fn gate_failures(report: &AuditReport) -> Vec<&str> {
    report
        .gate_failures
        .iter()
        .map(String::as_str)
        .filter(|f| !f.contains("__isolated_rule_probe") && !f.contains("--no-fuzz"))
        .collect()
}

#[test]
fn mixed_subject_domains_pass_the_gate_and_scope_every_analysis() {
    let dir = mixed_tree();
    load(&dir, MIXED_MANIFEST).expect("load");
    let opts = AuditOptions {
        mutation_cap: 0,
        run_prove: false,
        run_fuzz: false,
        gate: true,
        ..AuditOptions::default()
    };
    let report = run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit");

    let failures = gate_failures(&report);
    let expected = "regression-branch";
    assert!(
        failures.iter().all(|f| f.contains(expected)),
        "only the mutant outside [mutations].domain may fail the gate: {failures:?}"
    );

    assert_eq!(report.cases.len(), 10);
    for case in &report.cases {
        let core = case.id.starts_with('c');
        assert_eq!(case.determination_kind(), CaseKind::Holds, "{}", case.id);
        assert_eq!(case.legs["native"].status, LegCellStatus::Agree, "{}", case.id);
        let (leg, review) = if core {
            (LegCellStatus::Agree, CaseReviewStatus::New)
        } else {
            (LegCellStatus::NotApplicable, CaseReviewStatus::NotTracked)
        };
        assert_eq!(case.legs["core-eval"].status, leg, "{}", case.id);
        assert_eq!(case.review.status, review, "{}", case.id);
        assert_eq!(case.review.blake3.is_empty(), !core);
        assert_eq!(case.source.is_empty(), !core, "{}", case.id);
    }
    let row = |name: &str| {
        let row = report.subjects.iter().find(|s| s.name == name).expect("subject");
        (row.runtime_holds, row.runtime_domain, row.outside_domain)
    };
    assert_eq!(row("core-eval"), (4, 4, 6));
    assert_eq!(row("native"), (10, 10, 0));
    let html = crate::lang::audit::html::render_audit_html(&report, false);
    assert!(html.contains("domain: 4/10"));

    let mut reviewed: Vec<_> = report
        .gaps
        .iter()
        .filter(|g| g.severity == GapSeverity::Review)
        .map(|g| g.id.as_str())
        .collect();
    reviewed.sort_unstable();
    assert_eq!(reviewed, ["c0", "c1", "c2", "c3"]);

    let rich = report.coverage.rich.as_deref().expect("coverage");
    assert_eq!(rich.fn_hits.get("core_only"), Some(&4));
    assert_eq!(rich.fn_hits.get("regression_only").copied().unwrap_or(0), 0);
    assert_eq!(rich.fn_hits.get("count").copied().unwrap_or(0), 0);

    let curated = report.curated_mutations.as_ref().expect("mutations");
    let status = |id: &str| {
        let row = curated.entries.iter().find(|e| e.id == id).expect("mutant");
        (row.status.as_str(), row.killer_cases.iter().all(|k| k.starts_with('c')))
    };
    assert_eq!(status("core-branch"), ("killed", true));
    assert_eq!(status("regression-branch"), ("survived", true));
}

#[test]
fn mixed_subject_domains_pass_the_gate_when_every_mutant_is_in_domain() {
    let dir = mixed_tree();
    let mutations = dir.path().join("MUTATIONS.toml");
    let catalog = fs::read_to_string(&mutations).expect("catalog");
    let (core, _) = catalog.split_once("[[mutation]]\nid = \"regression").expect("two mutants");
    fs::write(&mutations, core).expect("catalog");
    load(&dir, MIXED_MANIFEST).expect("load");
    let opts = AuditOptions {
        mutation_cap: 0,
        run_prove: false,
        gate: true,
        ..AuditOptions::default()
    };
    let report = run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit");
    assert!(report.gate_ok, "{:?}", report.gate_failures);
    assert!(report.soundness_ok, "{:?}", report.soundness_failures);
}

#[test]
fn narrowing_the_mutation_domain_drops_cached_killers() {
    let dir = mixed_tree();
    let cache = crate::lang::cache::MemoryCache::new();
    let opts = AuditOptions {
        run_prove: false,
        run_fuzz: false,
        ..AuditOptions::default()
    };
    let objects = crate::lang::audit::ObjectOptions {
        cache: Some(&cache),
        ..Default::default()
    };
    let everywhere = MIXED_MANIFEST.replace("[mutations]\ndomain = \"core\"\n", "").replace(
        "kind = \"core-eval\"\ndomain = \"core\"\n",
        "kind = \"core-eval\"\n",
    );
    let killers = |manifest: &str| {
        load(&dir, manifest).expect("load");
        let path = dir.path().join("hillclimb.toml");
        let report = crate::lang::audit::run_audit_with_objects(&path, &opts, &objects)
            .expect("audit");
        let curated = report.curated_mutations.expect("curated mutations");
        let auto = report.mutations.killed_by_all.into_values().flatten();
        curated
            .entries
            .into_iter()
            .flat_map(|e| e.killer_cases)
            .chain(auto)
            .collect::<BTreeSet<_>>()
    };
    let wide = killers(&everywhere);
    assert!(wide.iter().any(|id| id.starts_with('r')), "{wide:?}");
    let narrow = killers(&everywhere.replace(
        "[review]",
        "[mutations]\ndomain = \"core\"\n\n[review]",
    ));
    assert!(!narrow.is_empty());
    assert!(narrow.iter().all(|id| id.starts_with('c')), "{narrow:?}");
}

#[test]
fn a_leg_override_skips_cases_outside_its_domain() {
    let dir = mixed_tree();
    let mut manifest = MIXED_MANIFEST.to_owned();
    writeln!(manifest, "[hillclimb]\ntitle = \"mixed\"").expect("title");
    load(&dir, &manifest).expect("load");
    let opts = AuditOptions {
        legs_source: crate::lang::audit::LegsSource::Cli,
        legs: vec![CompareLeg::CoreEval],
        mutation_cap: 0,
        run_mutations: false,
        run_prove: false,
        run_fuzz: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit");
    for case in &report.cases {
        let want = if case.id.starts_with('c') {
            CaseKind::Holds
        } else {
            CaseKind::Skipped
        };
        assert_eq!(case.determination_kind(), want, "{}", case.id);
    }
    assert!(
        gate_failures(&report)
            .iter()
            .any(|f| f.contains("[[subject]] role `spec` requires native")),
        "{:?}",
        report.gate_failures
    );
}

/// Three `core` cases in `[coverage].domain` and three `regression` cases outside it.
fn prune_tree() -> TempDir {
    let dir = tree(&[("spec.kayo", MIXED_SPEC)]);
    for i in 0..3 {
        write(dir.path(), &format!("core/c{i}.txt"), "core");
        write(dir.path(), &format!("regression/r{i}.txt"), "light");
    }
    let domains = "[domain.tail]\ncases = [\"c2\", \"r2\"]\n";
    load(&dir, &format!("{MIXED_MANIFEST}{domains}")).expect("load");
    dir
}

fn prune(dir: &TempDir, domain: Option<&str>) -> Result<AuditReport, String> {
    let opts = AuditOptions {
        run_mutations: false,
        run_prove: false,
        run_fuzz: false,
        prune: true,
        prune_domain: domain.map(str::to_owned),
        ..AuditOptions::default()
    };
    run_audit(&dir.path().join("hillclimb.toml"), &opts).map_err(|e| e.to_string())
}

fn candidates(report: &CorpusPruneReport) -> Vec<(&str, Option<&str>)> {
    report
        .zero_marginal_cases
        .iter()
        .map(|c| (c.case_id.as_str(), c.corpus.as_deref()))
        .collect()
}

#[test]
fn minimization_covers_only_the_coverage_domain() {
    let dir = prune_tree();
    let report = prune(&dir, None).expect("audit");
    assert_eq!(report.cases.len(), 6);
    assert!(report.cases.iter().all(|c| c.determination_kind() == CaseKind::Holds));
    let summary = report.coverage.corpus_minimization.as_ref().expect("minimization");
    assert_eq!(summary.total_holding_cases, 3);
    assert_eq!(summary.minimal_spanning_cases, ["c0"]);
    assert_eq!(summary.zero_marginal_cases, ["c1", "c2"]);
    assert!(summary.unique_witness_cases.is_empty());

    let pruned = report.prune.as_deref().expect("prune report");
    assert_eq!(pruned.domain, "core");
    assert_eq!(candidates(pruned), [("c1", Some("core")), ("c2", Some("core"))]);
    assert_eq!(pruned.uncollected_evidence, ["mutations"]);
    let text = render_prune_text(pruned);
    let header = format!(
        "Corpus prune report [domain=core]: spanning=1/3 cases ({} obligations) | unique_witness=0 | zero_marginal=2\n",
        pruned.total_covered_obligations
    );
    assert!(text.starts_with(&header), "{text}");
    assert!(text.contains("\n  c1  (") && text.contains("core/c1.txt, corpus=core)\n"), "{text}");
    assert_eq!(text, render_prune_text(prune(&dir, None).expect("rerun").prune.as_deref().expect("prune")));
}

#[test]
fn prune_domain_is_intersected_with_the_coverage_domain() {
    let dir = prune_tree();
    let scoped = |name: &str| *prune(&dir, Some(name)).expect("audit").prune.expect("prune");

    let tail = scoped("tail");
    assert_eq!((tail.total_holding_cases, tail.outside_coverage), (1, 1));
    assert_eq!(tail.minimal_spanning_cases, ["c2"]);
    assert!(tail.zero_marginal_cases.is_empty());

    let regression = scoped("regression");
    assert_eq!((regression.total_holding_cases, regression.outside_coverage), (0, 3));
    assert!(regression.zero_marginal_cases.is_empty());
    assert!(render_prune_text(&regression).contains("3 case(s) of this domain are outside"));

    assert_eq!(scoped("all").zero_marginal_cases, scoped("core").zero_marginal_cases);
    let err = prune(&dir, Some("ghost")).expect_err("unknown domain");
    assert!(err.contains("unknown domain `ghost` (expected one of: all, core, regression, tail)"), "{err}");
    assert!(run_audit(&dir.path().join("hillclimb.toml"), &AuditOptions {
        run_mutations: false,
        run_prove: false,
        run_fuzz: false,
        ..AuditOptions::default()
    })
    .expect("audit")
    .prune
    .is_none());
}

#[test]
fn cases_outside_the_coverage_domain_are_never_instrumented() {
    let dir = prune_tree();
    let (manifest, loaded) =
        prepare_kayo_flow(&dir.path().join("hillclimb.toml"), None).expect("prepare");
    let core = super::check_and_elaborate(&loaded.base_program).expect("core");
    let mut native = super::NativeBatch::default();
    let report = super::run_prepared(
        &dir.path().join("hillclimb.toml"),
        &manifest,
        &loaded,
        &core,
        None,
        false,
        &super::artifacts::Outcomes::new(None),
        Some(&mut native),
        std::time::Instant::now(),
    )
    .expect("flow");
    assert_eq!(report.cases.iter().filter(|c| c.holds).count(), 6);
    assert_eq!(native.coverage.keys().collect::<Vec<_>>(), ["c0", "c1", "c2"]);
    let holds: BTreeSet<String> = report.cases.iter().map(|c| c.id.clone()).collect();
    let coverage =
        super::collect_with_native(&core, &loaded, Some(&holds), None, None, native.coverage);
    assert_eq!(coverage.per_case_rich.keys().collect::<Vec<_>>(), ["c0", "c1", "c2"]);
}

#[test]
fn object_legs_and_pinned_object_proofs_protect_their_cases() {
    let dir = tree(&[
        ("spec.kayo", "fn eval_source(s: Str) -> Str { \"ok\" }"),
        ("a.kayo", "test a { 1 }"),
        ("b.kayo", "test b { 1 }"),
        ("leg.kayo", "test leg { 1 }"),
        ("law.kayo", "law l: 1 == 1; test law_case { 1 }"),
        ("bound.kayo", "fn add(x: U8, y: U8) -> U8 { x + y } test bound { 1 }"),
    ]);
    let mut manifest = String::from(
        "[[subject]]\nkind = \"core-eval\"\n[[subject]]\nkind = \"native\"\nrole = \"object\"\ndomain = { cases = [\"leg\"] }\n",
    );
    for (id, pin) in [
        ("a", ""),
        ("b", ""),
        ("leg", ""),
        ("law", "expected_laws = { l = \"proved\" }"),
        ("bound", "expected_bounds = [\"fn add:U8::Add\"]"),
        ("empty", "expected_overlaps = {}"),
    ] {
        let file = if id == "empty" { "empty.kayo".to_owned() } else { format!("{id}.kayo") };
        writeln!(manifest, "[[case]]\nid = \"{id}\"\nfile = \"{file}\"\n{pin}").expect("manifest");
    }
    write(dir.path(), "empty.kayo", "test empty { 1 }");
    load(&dir, &manifest).expect("load");
    let report = *prune(&dir, None).expect("audit").prune.expect("prune");
    let witness = |id: &str| {
        report
            .unique_witness_cases
            .iter()
            .find(|row| row.case_id == id)
            .map(|row| row.unique_obligations.join(","))
    };
    assert_eq!(witness("leg").as_deref(), Some("object_leg::native"));
    assert_eq!(witness("law").as_deref(), Some("object_proof::law::l"));
    assert_eq!(witness("bound").as_deref(), Some("object_proof::bound::fn add:U8::Add"));
    assert_eq!(witness("empty").as_deref(), Some("object_proof::overlap::<none>"));
    assert_eq!(candidates(&report), [("a", None), ("b", None)]);
    assert!(render_prune_text(&report).contains("a.kayo, corpus=-)\n"));
}

#[test]
fn secondary_projection_without_oracle_omits_empty_oracle_subject_row() {
    let dir = tree(&[
        (
            "spec.kayo",
            "fn eval_source(s: Str) -> Str { s }\nfn check_source(s: Str) -> Str { \"ok\" }",
        ),
        ("c/a.txt", "ok"),
    ]);
    load(
        &dir,
        r#"
[[case]]
id = "a"
file = "c/a.txt"
expect = "ok"

[[subject]]
kind = "core-eval"
role = "spec"

[[subject]]
kind = "native"
role = "spec"

[[subject]]
kind = "expected"
role = "oracle"

[[projection]]
name = "result"
eval = "eval_source"

[[projection]]
name = "static-check"
eval = "check_source"
subjects = ["core-eval", "native"]
"#,
    )
    .expect("load");
    let opts = AuditOptions {
        run_mutations: false,
        run_prove: false,
        run_fuzz: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit");
    let names: Vec<_> = report.subjects.iter().map(|s| s.name.as_str()).collect();
    assert!(
        names.contains(&"static-check:core-eval") && names.contains(&"static-check:native"),
        "expected secondary spec subjects in {names:?}"
    );
    assert!(
        !names.iter().any(|n| n.starts_with("static-check:oracle:")),
        "secondary projection without oracle should not emit empty oracle row: {names:?}"
    );
    assert!(
        !report
            .axes
            .iter()
            .any(|a| a.key.starts_with("static-check:oracle:")),
        "secondary projection without oracle should not emit empty oracle axis"
    );
}

#[test]
fn per_projection_budget_override_precedence_validation_and_runtime() {
    let dir = tree(&[
        (
            "spec.kayo",
            r#"
partial fn spin(n: Int) -> Int { if n == 0 { 0 } else { spin(n - 1) } }
fn eval_tight(s: Str) -> Str { if spin(200) == 0 { "ok:done" } else { "ok:bad" } }
fn eval_generous(s: Str) -> Str { if spin(200) == 0 { "ok:done" } else { "ok:bad" } }
"#,
        ),
        ("c/a.txt", "a"),
        ("c/expectations.toml", "[a]\nbudget = { call_fuel = 100, call_depth = 300 }\n"),
    ]);

    // Validation: fmt with budget, call_depth out of range, unknown host field in projection.budget.
    let base = "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\n";
    assert_rejects(
        &dir,
        &format!("{base}[[projection]]\nname = \"fmt\"\nkind = \"fmt\"\nbudget = {{ call_fuel = 10 }}\n"),
        "`kind = \"fmt\"` cannot declare `budget`",
    );
    for bad_depth in [0, MAX_CALL_DEPTH + 1] {
        assert_rejects(
            &dir,
            &format!("{base}[[projection]]\nname = \"p\"\nbudget = {{ call_depth = {bad_depth} }}\n"),
            &format!("call_depth = {bad_depth} is outside 1..=8192"),
        );
    }
    assert_rejects(
        &dir,
        &format!("{base}[[projection]]\nname = \"p\"\nbudget = {{ time_ms = 5 }}\n"),
        "unknown field `time_ms`",
    );

    // Precedence: projection > case > corpus > [budget] > DEFAULT.
    let manifest = load(
        &dir,
        r#"
[budget]
call_fuel = 50
call_depth = 100
machine_steps = 1000

[[corpus]]
name = "c"
glob = "c/*.txt"
expectations = "c/expectations.toml"
budget = { call_fuel = 80, call_depth = 200, machine_steps = 2000 }

[[subject]]
kind = "core-eval"

[[projection]]
name = "tight"
eval = "eval_tight"
budget = { call_fuel = 50 }

[[projection]]
name = "generous"
eval = "eval_generous"
budget = { call_fuel = 1000 }
"#,
    )
    .expect("load");
    let entry = &manifest.cases[0];
    let case_limits = manifest.limits_for(entry);
    assert_eq!(
        (case_limits.call_fuel, case_limits.call_depth, case_limits.machine_steps),
        (100, 300, 2000)
    );
    let tight_limits = manifest.limits_for_projection(entry, Some(&manifest.projection[0]));
    assert_eq!(
        (tight_limits.call_fuel, tight_limits.call_depth, tight_limits.machine_steps),
        (50, 300, 2000)
    );
    let gen_limits = manifest.limits_for_projection(entry, Some(&manifest.projection[1]));
    assert_eq!(
        (gen_limits.call_fuel, gen_limits.call_depth, gen_limits.machine_steps),
        (1000, 300, 2000)
    );

    // Runtime: prepare_kayo_flow attaches per-projection limits; tight exhausts fuel while generous holds.
    let (_, loaded) = prepare_kayo_flow(&dir.path().join("hillclimb.toml"), None).expect("prepare");
    let vecs = &loaded.vectors[0].1;
    assert_eq!(vecs[0].limits.call_fuel, 50);
    assert_eq!(vecs[1].limits.call_fuel, 1000);
    let (_, _, report) = run_kayo_flow(&dir.path().join("hillclimb.toml"), None, None).expect("run");
    assert_eq!(report.cases.len(), 2);
    assert!(!report.cases[0].holds, "tight projection should exhaust call_fuel");
    assert!(
        matches!(
            report.cases[0].leg_verdicts.get("core-eval"),
            Some(LegVerdict::Incomplete { reason }) if reason.contains("call-fuel-exhausted")
        ),
        "{:?}",
        report.cases[0].leg_verdicts
    );
    assert!(report.cases[1].holds, "generous projection should hold: {:?}", report.cases[1]);
}

#[test]
fn kills_on_skips_secondary_projection_without_mut_leg_or_oracle() {
    let mut native_only = KayoFlowCaseReport {
        id: "a::sec".to_owned(),
        holds: true,
        waived: false,
        gap: false,
        xpass: false,
        skipped: false,
        oracle: None,
        leg_verdicts: BTreeMap::from([("native".to_owned(), LegVerdict::Agree)]),
        legs: BTreeMap::from([("native".to_owned(), "ok:1".to_owned())]),
        outcomes: BTreeMap::from([(
            "native".to_owned(),
            ProjectedOutcome::Finished {
                value: "ok:1".to_owned(),
            },
        )]),
        detail: None,
        wall_ms: 0,
    };
    assert!(!kills_on(&native_only, CompareLeg::CoreEval));
    assert!(kills_on(&native_only, CompareLeg::Native));

    // With an oracle present, CoreEval can still compare against the oracle.
    native_only.oracle = Some("ok:1".to_owned());
    assert!(kills_on(&native_only, CompareLeg::CoreEval));

    // End-to-end mutation campaign: secondary projection runs on `native` only with no oracle;
    // mutation on the secondary function survives cleanly (never `not_run` inconclusive),
    // and mutation on the primary function is killed cleanly.
    let dir = tree(&[
        (
            "spec.kayo",
            "fn eval_primary(s: Str) -> Str { \"ok:primary\" }\nfn eval_secondary(s: Str) -> Str { \"ok:sec\" }\n",
        ),
        ("c/a.txt", "a"),
    ]);
    load(
        &dir,
        r#"
[[case]]
id = "a"
file = "c/a.txt"
expect = "ok:primary"

[[subject]]
kind = "core-eval"
[[subject]]
kind = "native"
[[subject]]
kind = "expected"
role = "oracle"

[[projection]]
name = "primary"
eval = "eval_primary"

[[projection]]
name = "secondary"
eval = "eval_secondary"
subjects = ["native"]
"#,
    )
    .expect("load");
    let manifest_path = dir.path().join("hillclimb.toml");
    let (manifest, loaded, baseline) = run_kayo_flow(&manifest_path, None, None).expect("baseline");
    assert!(baseline.is_clean(), "{}", baseline.render_text());
    let spec_path = dir.path().join("spec.kayo");
    let orig = fs::read_to_string(&spec_path).expect("spec");
    let mutations = vec![
        KayoFlowMutationInput {
            id: "primary-bug".to_owned(),
            misunderstanding: "primary changes".to_owned(),
            expect_survive: false,
            overrides: BTreeMap::from([(spec_path.clone(), orig.replace("ok:primary", "ok:wrong"))]),
        },
        KayoFlowMutationInput {
            id: "secondary-native-only-bug".to_owned(),
            misunderstanding: "only observable on native-only secondary projection".to_owned(),
            expect_survive: true,
            overrides: BTreeMap::from([(spec_path, orig.replace("ok:sec", "ok:wrong"))]),
        },
    ];
    let mut_report =
        run_kayo_flow_mutations(&manifest, &loaded, &baseline, &mutations, None, false)
            .expect("mutations");
    assert_eq!(mut_report.entries[0].status, "killed");
    assert!(mut_report.entries[0].holds);
    assert_eq!(
        mut_report.entries[1].status, "survived",
        "must not return `not_run` inconclusive: {:?}",
        mut_report.entries[1]
    );
    assert!(mut_report.entries[1].holds);
}

#[test]
#[expect(clippy::too_many_lines, reason = "exercises every static validation rule for [[check]]")]
fn cross_projection_check_validation_rules() {
    let dir = tree(&[("c/a.txt", "a"), ("c/b.txt", "b")]);
    let base = r#"
[[case]]
id = "a"
file = "c/a.txt"
[[case]]
id = "b"
file = "c/b.txt"
[[projection]]
name = "p1"
eval = "f1"
[[projection]]
name = "p2"
eval = "f2"
domain = { cases = ["a"] }
[[projection]]
name = "fmt"
kind = "fmt"
"#;

    // Empty / duplicate projection names.
    assert_rejects(
        &dir,
        "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\n[[projection]]\nname = \"  \"\n",
        "empty `name`",
    );
    assert_rejects(
        &dir,
        "[[case]]\nid = \"a\"\nfile = \"c/a.txt\"\n[[projection]]\nname = \"p\"\n[[projection]]\nname = \"p\"\n",
        "duplicate [[projection]] name `p`",
    );

    // Non-source driver rejected.
    let non_source = dir.path().join("non_source.toml");
    fs::write(
        &non_source,
        r#"
[spec]
entry = "spec.kayo"
driver = "kayo-tests"
[[case]]
id = "t"
file = "t"
[[projection]]
name = "p1"
[[projection]]
name = "p2"
[[check]]
name = "eq"
relation = "equal"
projections = ["p1", "p2"]
"#,
    )
    .expect("write");
    let err = KayoFlowManifest::load(&non_source).expect_err("non-source driver").to_string();
    assert!(err.contains("requires `spec.driver = \"source\"`"), "{err}");

    let invalid = [
        (
            "[[check]]\nname = \" \"\nrelation = \"equal\"\nprojections = [\"p1\", \"p2\"]\n",
            "empty `name`",
        ),
        (
            "[[check]]\nname = \"dup\"\nrelation = \"equal\"\ndomain = { cases = [\"a\"] }\nprojections = [\"p1\", \"p2\"]\n[[check]]\nname = \"dup\"\nrelation = \"equal\"\ndomain = { cases = [\"a\"] }\nprojections = [\"p1\", \"p2\"]\n",
            "duplicate [[check]] name `dup`",
        ),
        (
            "[[check]]\nname = \"one\"\nrelation = \"equal\"\nprojections = [\"p1\"]\n",
            "at least 2 projections",
        ),
        (
            "[[check]]\nname = \"same\"\nrelation = \"equal\"\nprojections = [\"p1\", \"p1\"]\n",
            "duplicate projection `p1`",
        ),
        (
            "[[check]]\nname = \"ghost\"\nrelation = \"equal\"\nprojections = [\"p1\", \"nope\"]\n",
            "unknown projection `nope`",
        ),
        (
            "[[check]]\nname = \"fmt_chk\"\nrelation = \"equal\"\nprojections = [\"p1\", \"fmt\"]\n",
            "has `kind = \"fmt\"`",
        ),
        (
            "[[check]]\nname = \"blank_waive\"\nrelation = \"equal\"\ndomain = { cases = [\"a\"] }\nprojections = [\"p1\", \"p2\"]\nwaive = \"   \"\n",
            "`waive` reason must be non-empty",
        ),
        (
            "[[check]]\nname = \"unknown_field\"\nrelation = \"equal\"\nprojections = [\"p1\", \"p2\"]\nextra = 1\n",
            "unknown field `extra`",
        ),
        (
            "[[check]]\nname = \"empty_dom\"\nrelation = \"equal\"\ndomain = { tags = [\"missing\"] }\nprojections = [\"p1\", \"p2\"]\n",
            "matches no case",
        ),
        (
            "[[check]]\nname = \"subset_violation\"\nrelation = \"equal\"\ndomain = \"all\"\nprojections = [\"p1\", \"p2\"]\n",
            "case `b` which is outside the domain of [[projection]] `p2`",
        ),
    ];
    for (snippet, needle) in invalid {
        assert_rejects(&dir, &format!("{base}{snippet}"), needle);
    }

    // Valid subset domain passes validation.
    let ok = load(
        &dir,
        &format!(
            "{base}[[check]]\nname = \"subset_ok\"\ndescription = \"p1 agrees with p2 on a\"\ndomain = {{ cases = [\"a\"] }}\nrelation = \"equal\"\nprojections = [\"p1\", \"p2\"]\n"
        ),
    )
    .expect("valid check");
    assert_eq!(ok.check.len(), 1);
    assert_eq!(ok.check[0].relation, CheckRelation::Equal);
    assert!(ok.cases[0].scope.check(0));
    assert!(!ok.cases[1].scope.check(0));
}

#[test]
#[expect(clippy::too_many_lines, reason = "end-to-end check equivalence, mismatch, audit, and HTML assertions")]
fn cross_projection_check_equivalence_mismatch_audit_and_html() {
    let dir = tree(&[
        (
            "spec.kayo",
            r#"
fn eval_a(s: Str) -> Str { if s == "same" { "ok:42" } else { "ok:left" } }
fn eval_b(s: Str) -> Str { if s == "same" { "ok:42" } else { "ok:right" } }
"#,
        ),
        ("c/same.txt", "same"),
        ("c/diff.txt", "diff"),
    ]);

    // 1. Holding check scoped to `same`.
    load(
        &dir,
        r#"
[[case]]
id = "same"
file = "c/same.txt"
[[case]]
id = "diff"
file = "c/diff.txt"

[[subject]]
kind = "core-eval"

[[projection]]
name = "a"
eval = "eval_a"
[[projection]]
name = "b"
eval = "eval_b"

[[check]]
name = "eq_same"
description = "a and b match on same"
domain = { cases = ["same"] }
relation = "equal"
projections = ["a", "b"]
"#,
    )
    .expect("load");
    let path = dir.path().join("hillclimb.toml");
    let (_, _, flow) = run_kayo_flow(&path, None, None).expect("run");
    assert!(flow.is_clean(), "{}", flow.render_text());
    assert_eq!(flow.checks.len(), 1);
    let chk = &flow.checks[0];
    assert_eq!(
        (chk.total, chk.holds, chk.does_not_hold, chk.inconclusive, chk.gaps, chk.case_waived, chk.skipped),
        (1, 1, 0, 0, 0, 0, 0)
    );
    assert!(flow.render_text().contains("CHECK eq_same [equal a == b]: ok (1/1 holds"));

    let opts = AuditOptions {
        run_mutations: false,
        run_prove: false,
        run_fuzz: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&path, &opts).expect("audit");
    assert!(report.soundness_ok, "{:?}", report.soundness_failures);
    assert_eq!(report.checks.len(), 1);
    let ax = report
        .axes
        .iter()
        .find(|a| a.key == "check:eq_same")
        .expect("check axis");
    assert_eq!((ax.section.as_str(), ax.passed, ax.total, ax.status), ("checks", 1, 1, AxisStatus::Pass));
    let html = crate::lang::audit::html::render_audit_html(&report, false);
    assert!(html.contains("id=\"sec-cross-checks\""));
    assert!(html.contains("data-anchor=\"sec-cross-checks\""));
    assert!(html.contains("eq_same"));

    // 2. Failing check over all cases -> DoesNotHold with witness, soundness failure, and HTML fail box.
    load(
        &dir,
        r#"
[[case]]
id = "same"
file = "c/same.txt"
[[case]]
id = "diff"
file = "c/diff.txt"

[[subject]]
kind = "core-eval"

[[projection]]
name = "a"
eval = "eval_a"
[[projection]]
name = "b"
eval = "eval_b"

[[check]]
name = "eq_all"
relation = "equal"
projections = ["a", "b"]
"#,
    )
    .expect("load");
    let (_, _, flow) = run_kayo_flow(&path, None, None).expect("run");
    assert!(!flow.is_clean());
    assert_eq!(flow.determination(), kayo_verify::Determination::DoesNotHold);
    let chk = &flow.checks[0];
    assert_eq!((chk.total, chk.holds, chk.does_not_hold), (2, 1, 1));
    assert_eq!(chk.witnesses.len(), 1);
    assert_eq!(chk.witnesses[0].case_id, "diff");
    assert_eq!(chk.witnesses[0].outcomes.get("a").map(String::as_str), Some("ok:left"));
    assert_eq!(chk.witnesses[0].outcomes.get("b").map(String::as_str), Some("ok:right"));
    assert!(chk.witnesses[0].detail.contains("ok:left") && chk.witnesses[0].detail.contains("ok:right"));
    assert!(flow.render_text().contains("CHECK eq_all [equal a == b]: FAIL"));

    let report = run_audit(&path, &opts).expect("audit");
    assert!(!report.soundness_ok);
    assert!(!report.gate_ok);
    assert!(report.soundness_failures.iter().any(|f| f.contains("Check `eq_all`")));
    let check_gaps: Vec<_> = report.gaps.iter().filter(|g| g.axis == "cross-checks").collect();
    assert_eq!(check_gaps.len(), 1);
    assert_eq!(check_gaps[0].severity, GapSeverity::Soundness);
    assert_eq!(check_gaps[0].id, "check:eq_all::diff");
    let html = crate::lang::audit::html::render_audit_html(&report, false);
    assert!(html.contains("Failing Cross-Projection Checks"));
    assert!(html.contains("ok:left"));
}

#[test]
fn cross_projection_check_caps_gap_witnesses_at_ten() {
    let mut files: Vec<(String, String)> = vec![(
        "spec.kayo".to_owned(),
        "fn eval_a(s: Str) -> Str { \"ok:a\" }\nfn eval_b(s: Str) -> Str { \"ok:b\" }\n".to_owned(),
    )];
    let mut cases_toml = String::new();
    for i in 0..12 {
        let f = format!("c/c{i:02}.txt");
        files.push((f.clone(), format!("{i}")));
        writeln!(cases_toml, "[[case]]\nid = \"c{i:02}\"\nfile = \"{f}\"").expect("write");
    }
    let refs: Vec<(&str, &str)> = files.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
    let dir = tree(&refs);
    load(
        &dir,
        &format!(
            "{cases_toml}[[subject]]\nkind = \"core-eval\"\n[[projection]]\nname = \"a\"\neval = \"eval_a\"\n[[projection]]\nname = \"b\"\neval = \"eval_b\"\n[[check]]\nname = \"many\"\nrelation = \"equal\"\nprojections = [\"a\", \"b\"]\n"
        ),
    )
    .expect("load");
    let opts = AuditOptions {
        run_mutations: false,
        run_prove: false,
        run_fuzz: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit");
    assert_eq!(report.checks[0].witnesses.len(), 12);
    assert_eq!(
        report.gaps.iter().filter(|g| g.axis == "cross-checks").count(),
        10,
        "witness gaps must be capped at 10 per check"
    );
}

#[test]
fn cross_projection_check_phase_transitivity_across_three_projections() {
    let dir = tree(&[
        (
            "spec.kayo",
            r#"
fn p_unphased(s: Str) -> Str { "refused:E" }
fn p_static(s: Str) -> Str { "refused:static:E" }
fn p_runtime(s: Str) -> Str { "refused:runtime:E" }
"#,
        ),
        ("c/a.txt", "a"),
    ]);
    load(
        &dir,
        r#"
[[case]]
id = "a"
file = "c/a.txt"

[[subject]]
kind = "core-eval"

[[projection]]
name = "unphased"
eval = "p_unphased"
[[projection]]
name = "static_p"
eval = "p_static"
[[projection]]
name = "runtime_p"
eval = "p_runtime"

[[check]]
name = "pair_compatible"
relation = "equal"
projections = ["unphased", "static_p"]

[[check]]
name = "triple_intransitive"
relation = "equal"
projections = ["unphased", "static_p", "runtime_p"]
"#,
    )
    .expect("load");
    let (_, _, report) =
        run_kayo_flow(&dir.path().join("hillclimb.toml"), None, None).expect("run");
    assert_eq!(report.checks.len(), 2);
    let pair = &report.checks[0];
    let triple = &report.checks[1];
    assert_eq!((pair.holds, pair.does_not_hold), (1, 0), "{pair:?}");
    assert_eq!(
        (triple.holds, triple.does_not_hold),
        (0, 1),
        "phase must propagate from static_p to catch runtime_p: {triple:?}"
    );
    assert!(triple.witnesses[0].detail.contains("refused:static:E"));
    assert!(triple.witnesses[0].detail.contains("refused:runtime:E"));
}

#[test]
#[expect(clippy::too_many_lines, reason = "exercises all disjoint check buckets, waivers, xpass, and skip")]
fn cross_projection_check_inconclusive_gap_case_waive_check_waive_xpass_and_skip() {
    let dir = tree(&[
        (
            "spec.kayo",
            r#"
partial fn spin(n: Int) -> Int { if n == 0 { 0 } else { spin(n - 1) } }
fn eval_a(s: Str) -> Str {
    if s == "gap" { "ok:unimpl" }
    else if s == "waived" { "ok:wrong" }
    else if s == "inc" { if spin(200) == 0 { "ok:done" } else { "ok:bad" } }
    else if s == "diff" { "ok:left" }
    else { "ok:same" }
}
fn eval_b(s: Str) -> Str {
    if s == "gap" { "ok:other" }
    else if s == "waived" { "ok:other" }
    else if s == "inc" { "ok:done" }
    else if s == "diff" { "ok:right" }
    else { "ok:same" }
}
"#,
        ),
        ("c/ok.txt", "ok"),
        ("c/gap.txt", "gap"),
        ("c/waived.txt", "waived"),
        ("c/inc.txt", "inc"),
        ("c/diff.txt", "diff"),
    ]);

    let manifest = r#"
[[end]]
class = "unimplemented"
prefix = "ok:unimpl"
incomplete = true

[[case]]
id = "ok"
file = "c/ok.txt"
expect = "ok:same"

[[case]]
id = "gap"
file = "c/gap.txt"
expect = "ok:wanted"
gap = "ok:unimpl"

[[case]]
id = "waived"
file = "c/waived.txt"
expect = "ok:wanted"
waive = "known case issue"

[[case]]
id = "inc"
file = "c/inc.txt"
budget = { call_fuel = 30 }

[[case]]
id = "diff"
file = "c/diff.txt"

[[subject]]
kind = "core-eval"
domain = { cases = ["ok", "gap", "waived", "inc", "diff"] }

[[subject]]
kind = "native"
domain = { cases = ["ok"] }

[[projection]]
name = "a"
eval = "eval_a"
[[projection]]
name = "b"
eval = "eval_b"

[[check]]
name = "with_gap_and_case_waive"
domain = { cases = ["ok", "gap", "waived"] }
relation = "equal"
projections = ["a", "b"]

[[check]]
name = "hits_incomplete"
domain = { cases = ["ok", "inc"] }
relation = "equal"
projections = ["a", "b"]

[[check]]
name = "waived_diff"
domain = { cases = ["ok", "diff"] }
relation = "equal"
projections = ["a", "b"]
waive = "known divergence"

[[check]]
name = "stale_waive_xpass"
domain = { cases = ["ok"] }
relation = "equal"
projections = ["a", "b"]
waive = "no longer needed"
"#;
    load(&dir, manifest).expect("load");
    let path = dir.path().join("hillclimb.toml");
    let (_, _, flow) = run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("run");

    let by_name = |name: &str| flow.checks.iter().find(|c| c.name == name).expect("check");

    // Case-level gap + case-level waive.
    let gw = by_name("with_gap_and_case_waive");
    assert_eq!(
        (gw.total, gw.holds, gw.does_not_hold, gw.inconclusive, gw.gaps, gw.case_waived, gw.skipped),
        (3, 1, 0, 0, 1, 1, 0)
    );
    assert!(gw.is_clean());

    // Inconclusive projection -> inconclusive bucket on check.
    let inc = by_name("hits_incomplete");
    assert_eq!((inc.total, inc.holds, inc.does_not_hold, inc.inconclusive), (2, 1, 0, 1));
    assert!(!inc.is_clean());

    // Check-level waive covering a disagreement -> waived == true, clean.
    let wd = by_name("waived_diff");
    assert_eq!((wd.total, wd.holds, wd.does_not_hold, wd.waived, wd.xpass), (2, 1, 1, true, false));
    assert!(wd.is_clean());

    // Check-level waive when all cases hold -> xpass == true, fails.
    let xp = by_name("stale_waive_xpass");
    assert_eq!((xp.total, xp.holds, xp.does_not_hold, xp.waived, xp.xpass), (1, 1, 0, false, true));
    assert!(!xp.is_clean());

    // Leg override to `native` skips `diff` (out of native's domain), which blocks xpass on `waived_diff`!
    let (_, _, native_flow) = run_kayo_flow(&path, Some(&[CompareLeg::Native]), None).expect("native");
    let wd_native = native_flow
        .checks
        .iter()
        .find(|c| c.name == "waived_diff")
        .expect("waived_diff");
    assert_eq!(
        (wd_native.total, wd_native.holds, wd_native.skipped, wd_native.waived, wd_native.xpass),
        (2, 1, 1, false, false),
        "skipped case must block xpass: {wd_native:?}"
    );
    assert!(wd_native.is_clean());

    // Audit & HTML check for waived + xpass rendering.
    let opts = AuditOptions {
        legs_source: crate::lang::audit::LegsSource::Cli,
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        run_fuzz: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&path, &opts).expect("audit");
    let wd_ax = report.axes.iter().find(|a| a.key == "check:waived_diff").expect("wd axis");
    assert_eq!(wd_ax.status, AxisStatus::PassWithWaivers);
    let xp_ax = report.axes.iter().find(|a| a.key == "check:stale_waive_xpass").expect("xp axis");
    assert_eq!(xp_ax.status, AxisStatus::Fail);
    let html = crate::lang::audit::html::render_audit_html(&report, false);
    assert!(html.contains("Waived Cross-Projection Checks"));
    assert!(html.contains("XPass (stale waive)"));
}

#[test]
fn cross_projection_check_soundness_fault_is_never_waived() {
    let dir = tree(&[
        ("spec.kayo", "fn eval_a(s: Str) -> Str { \"ok:1\" }\nfn eval_b(s: Str) -> Str { \"ok:1\" }\n"),
        ("c/a.txt", "a"),
    ]);
    load(
        &dir,
        r#"
[[case]]
id = "a"
file = "c/a.txt"
[[subject]]
kind = "core-eval"
[[projection]]
name = "a"
eval = "eval_a"
[[projection]]
name = "b"
eval = "eval_b"
[[check]]
name = "waived_check"
relation = "equal"
projections = ["a", "b"]
waive = "attempts to waive everything"
"#,
    )
    .expect("load");
    let (manifest, loaded) =
        prepare_kayo_flow(&dir.path().join("hillclimb.toml"), None).expect("prepare");
    let mut c_a = KayoFlowCaseReport {
        id: "a".to_owned(),
        holds: false,
        waived: false,
        gap: false,
        xpass: false,
        skipped: false,
        oracle: None,
        leg_verdicts: BTreeMap::from([(
            "core-eval".to_owned(),
            LegVerdict::SoundnessFault {
                reason: "evaluator invariant broken".to_owned(),
            },
        )]),
        legs: BTreeMap::from([("core-eval".to_owned(), "soundness-fault:evaluator invariant broken".to_owned())]),
        outcomes: BTreeMap::new(),
        detail: Some("leg `core-eval`: soundness fault: evaluator invariant broken".to_owned()),
        wall_ms: 0,
    };
    let c_b = KayoFlowCaseReport {
        id: "a::b".to_owned(),
        holds: true,
        waived: false,
        gap: false,
        xpass: false,
        skipped: false,
        oracle: None,
        leg_verdicts: BTreeMap::from([("core-eval".to_owned(), LegVerdict::Agree)]),
        legs: BTreeMap::from([("core-eval".to_owned(), "ok:1".to_owned())]),
        outcomes: BTreeMap::from([(
            "core-eval".to_owned(),
            ProjectedOutcome::Finished {
                value: "ok:1".to_owned(),
            },
        )]),
        detail: None,
        wall_ms: 0,
    };
    let results = evaluate_cross_projection_checks(&manifest, &loaded, &[c_a.clone(), c_b.clone()]);
    assert_eq!(results.len(), 1);
    let chk = &results[0];
    assert_eq!(
        (chk.total, chk.holds, chk.does_not_hold, chk.soundness_faults, chk.waived, chk.xpass),
        (1, 0, 1, 1, false, false),
        "soundness fault must never be waived: {chk:?}"
    );
    assert!(!chk.is_clean());
    assert!(chk.witnesses[0].detail.contains("soundness fault: evaluator invariant broken"));

    // Also verify static vs runtime phase refusal in direct evaluation.
    c_a.holds = true;
    c_a.leg_verdicts = BTreeMap::from([("core-eval".to_owned(), LegVerdict::StaticRefusalAgree)]);
    c_a.legs = BTreeMap::from([("core-eval".to_owned(), "refused:E".to_owned())]);
    c_a.outcomes = BTreeMap::from([(
        "core-eval".to_owned(),
        ProjectedOutcome::Refused {
            code: "E".to_owned(),
            phase: Some(RefusalPhase::Static),
        },
    )]);
    let mut c_b_rt = c_b;
    c_b_rt.legs = BTreeMap::from([("core-eval".to_owned(), "refused:E".to_owned())]);
    c_b_rt.outcomes = BTreeMap::from([(
        "core-eval".to_owned(),
        ProjectedOutcome::Refused {
            code: "E".to_owned(),
            phase: Some(RefusalPhase::Runtime),
        },
    )]);
    let results = evaluate_cross_projection_checks(&manifest, &loaded, &[c_a, c_b_rt]);
    assert_eq!((results[0].does_not_hold, results[0].waived), (1, true));
}
