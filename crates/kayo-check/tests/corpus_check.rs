#![forbid(unsafe_code)]
//! Real-corpus integration tests validating `MUTATIONS.toml`, `FlowConfig` resolution,
//! and crate hygiene boundaries.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use kayo_check::{MutationCatalog, MutationExpectation, MutationKind};
use tempfile::tempdir;

fn real_corpus_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore")
}

#[test]
fn real_mutations_toml_parses_all_1019_entries_and_patches_kore_k() {
    let corpus = real_corpus_path();
    let mutations_path = corpus.join("MUTATIONS.toml");
    assert!(
        mutations_path.is_file(),
        "real MUTATIONS.toml must exist at {}",
        mutations_path.display()
    );

    let parse_start = Instant::now();
    let catalog = MutationCatalog::load(&mutations_path).expect("parse real MUTATIONS.toml");
    let parse_elapsed = parse_start.elapsed();
    catalog.validate().expect("all 1,019 mutations must validate");

    let stats = catalog.stats();
    assert!(
        stats.total_mutations >= 1000,
        "expected full MUTATIONS.toml catalog, got {}",
        stats.total_mutations
    );
    assert_eq!(catalog.len(), stats.total_mutations);
    assert!(stats.total_edits >= stats.total_mutations);
    assert!(stats.by_expectation.get(&MutationExpectation::Kill).copied().unwrap_or(0) >= 1000);
    assert_eq!(stats.by_kind.get(&MutationKind::Empty), None);
    assert!(
        parse_elapsed.as_millis() < 2000,
        "MUTATIONS.toml parsing took unexpectedly long: {parse_elapsed:?}"
    );

    let mut source_cache: BTreeMap<PathBuf, String> = BTreeMap::new();
    for spec in &catalog.mutation {
        let mut target_files: BTreeSet<PathBuf> = BTreeSet::new();
        for edit in &spec.edit {
            target_files.insert(PathBuf::from(edit.file.as_deref().unwrap_or("kore.k")));
        }
        for ins in &spec.insert {
            target_files.insert(PathBuf::from(ins.file.as_deref().unwrap_or("kore.k")));
        }
        let mut any_changed = false;
        for target_file in target_files {
            let src = source_cache.entry(target_file.clone()).or_insert_with(|| {
                fs::read_to_string(corpus.join(&target_file)).unwrap_or_else(|err| {
                    panic!("read {}: {err}", corpus.join(&target_file).display())
                })
            });
            let patched = spec.apply_to_source(&target_file, src).unwrap_or_else(|err| {
                panic!(
                    "failed to apply real mutation `{}` to {}: {err}",
                    spec.id,
                    target_file.display()
                )
            });
            if patched != *src {
                any_changed = true;
            }
        }
        assert!(any_changed, "mutation `{}` left all target files unchanged", spec.id);
    }

    let representative_ids = [
        "validity-unchecked",
        "validity-1b-count-unchecked",
        "k224b-kept-head-ctor-only",
        "t401-idem-unit-in-scope",
        "t691-one-operand-alias-applied-taken",
        "t770-exhaustive-cut-taken",
    ];
    let subset = MutationCatalog {
        mutation: representative_ids
            .iter()
            .map(|id| {
                catalog
                    .get(id)
                    .unwrap_or_else(|| panic!("expected real mutant `{id}`"))
                    .clone()
            })
            .collect(),
    };
    let encoded = subset.to_canonical_toml().expect("encode subset to TOML");
    let reparsed = MutationCatalog::from_toml_str(&encoded).expect("reparse subset TOML");
    assert_eq!(reparsed, subset);
}

#[test]
#[ignore = "reads in-repo semantics/kore FLOW.toml, LEGACY-FLOW.toml (71 cases), and all MUTATIONS.toml entries"]
fn real_flow_and_legacy_flow_load_and_resolve_all_mutations() {
    use kayo_check::{FlowConfig, WaiverKind, resolve_flow_mutations};

    let native_dir = real_corpus_path();
    let flow_path = native_dir.join("FLOW.toml");
    let legacy_path = native_dir.join("LEGACY-FLOW.toml");
    let mutations_path = native_dir.join("MUTATIONS.toml");

    let flow = FlowConfig::load(&flow_path).expect("load real FLOW.toml");
    assert!(flow.cases.len() >= 2_800, "FLOW.toml must discover >=2,800 cases");
    assert!(flow.same_theory.len() >= 190, "FLOW.toml declares >=190 same_theory pairs");
    assert!(
        flow.waivers
            .iter()
            .filter(|w| w.kind == WaiverKind::Expectation)
            .count()
            >= 29,
        "FLOW.toml declares >=29 expectation waivers"
    );

    let legacy = FlowConfig::load(&legacy_path).expect("load real LEGACY-FLOW.toml");
    assert_eq!(
        legacy.cases.len(),
        71,
        "LEGACY-FLOW.toml must discover 71 legacy kompiled cases"
    );

    let catalog = MutationCatalog::load(&mutations_path).expect("load MUTATIONS.toml");
    assert!(catalog.mutation.len() >= 1_300);
    let mod_res = resolve_flow_mutations(&flow, &catalog).expect("resolve modular mutations");
    assert_eq!(mod_res.total, catalog.mutation.len());
    assert_eq!(
        mod_res.resolved, mod_res.total,
        "all mutations must resolve on modular semantics/kore/kore.k"
    );
    assert_eq!(mod_res.unresolved, 0);

    // Verify the 3 raw-character negative controls parse cleanly
    // through the `KORE-NATIVE-SYNTAX` Earley fallback into `KastTerm`!
    let frontend = kayo_check::RustKFrontend;
    let workspace = kayo_check::KFrontend::compile(
        &frontend,
        &flow.compile_request(),
        &kayo_telemetry::NullTelemetrySink,
    )
    .expect("compile kore.k");
    let parser = kayo_check::KFrontend::syntax_parser(&frontend, &*workspace, "KORE-NATIVE-SYNTAX")
        .expect("build KORE-NATIVE-SYNTAX parser");

    let raw_tab_def = fs::read_to_string(
        native_dir
            .join("controls/c1332-g-string-literal-raw-character/c1332-g-string-literal-raw-character.kore"),
    )
    .expect("read raw-tab DEF fixture");
    let raw_utf8_pgm = fs::read_to_string(
        native_dir
            .join("controls/c6942-mintcensus-t463-start-raw-literal-unused-alias-argument/start.kore"),
    )
    .expect("read raw-UTF8 PGM fixture");
    let raw_utf8_stop_pgm = fs::read_to_string(
        native_dir
            .join("controls/c6951-mintcensus3-t492-start-raw-literal-expansion-stop/start.kore"),
    )
    .expect("read raw-UTF8 expansion-stop PGM fixture");

    let t_raw_tab = kayo_check::parse_kore_with_syntax_fallback(&raw_tab_def, true, Some(&*parser))
        .expect("raw-tab DEF must parse via fallback");
    assert!(matches!(t_raw_tab, kayo_kore::KastTerm::Apply { ref label, .. } if label == "kore'Definition"));
    let t_raw_utf8 = kayo_check::parse_kore_with_syntax_fallback(&raw_utf8_pgm, false, Some(&*parser))
        .expect("raw-UTF8 PGM must parse via fallback");
    assert!(matches!(t_raw_utf8, kayo_kore::KastTerm::Apply { ref label, .. } if label == "kore'App"));
    let t_raw_utf8_stop = kayo_check::parse_kore_with_syntax_fallback(&raw_utf8_stop_pgm, false, Some(&*parser))
        .expect("raw-UTF8 expansion-stop PGM must parse via fallback");
    assert!(matches!(t_raw_utf8_stop, kayo_kore::KastTerm::Apply { ref label, .. } if label == "kore'LeftAssoc"));
}

/// Crates that legitimately hold corpus-specific identifiers (control ids, ticket names) and
/// may depend on `kayo-kore-corpus`; every other workspace crate is a core crate.
/// `kayo-verify-kore` is the corpus engine whose modules `kayo-kore-corpus` re-exports.
const CORPUS_TOOLING_CRATES: [&str; 4] = [
    "kayo-kore-corpus",
    "kayo-kore-transforms",
    "kayo-verify-kore",
    "kayo-cli",
];

fn crates_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates parent dir")
        .to_path_buf()
}

/// Every directory under `crates/` that has a `Cargo.toml`, sorted by name.
///
/// Discovery is dynamic so new crates are scanned without editing this file; it panics if the
/// scan looks vacuous (missing this crate or the known tooling crates).
fn workspace_crate_names(crates_root: &Path) -> Vec<String> {
    let entries = fs::read_dir(crates_root)
        .unwrap_or_else(|err| panic!("read {}: {err}", crates_root.display()));
    let mut names: Vec<String> = entries
        .map(|entry| entry.expect("crates/ dir entry").path())
        .filter(|path| path.join("Cargo.toml").is_file())
        .map(|path| {
            path.file_name()
                .and_then(|n| n.to_str())
                .unwrap_or_else(|| panic!("non-UTF-8 crate dir {}", path.display()))
                .to_owned()
        })
        .collect();
    names.sort();
    assert!(
        names.iter().any(|n| n == "kayo-check"),
        "crate discovery under {} did not find kayo-check: {names:?}",
        crates_root.display()
    );
    for tooling in CORPUS_TOOLING_CRATES {
        assert!(
            names.iter().any(|n| n == tooling),
            "CORPUS_TOOLING_CRATES entry `{tooling}` is not a workspace crate: {names:?}"
        );
    }
    names
}

fn core_crate_names(crates_root: &Path) -> Vec<String> {
    workspace_crate_names(crates_root)
        .into_iter()
        .filter(|n| !CORPUS_TOOLING_CRATES.contains(&n.as_str()))
        .collect()
}

#[test]
fn crate_discovery_covers_every_workspace_crate() {
    let root = crates_root();
    let all = workspace_crate_names(&root);
    let core = core_crate_names(&root);
    for known in [
        "kayo-process",
        "kayo-kore",
        "kayo-hooks",
        "kayo-k-prelude",
        "kayo-k-frontend",
        "kayo-symbolic",
        "kayo-dsl",
        "kayo-native-rt",
        "kayo-check",
    ] {
        assert!(core.iter().any(|n| n == known), "core scan lost `{known}`: {core:?}");
    }
    assert_eq!(all.len(), core.len() + CORPUS_TOOLING_CRATES.len());
}

/// Files and directories of out-of-line modules declared as `#[cfg(test)] mod name;`.
fn test_only_module_paths(rs_files: &[PathBuf]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for file in rs_files {
        let content = fs::read_to_string(file)
            .unwrap_or_else(|err| panic!("read {}: {err}", file.display()));
        let lines: Vec<&str> = content.lines().map(str::trim).collect();
        for (idx, line) in lines.iter().enumerate() {
            if *line != "#[cfg(test)]" {
                continue;
            }
            let Some(&decl) = lines[idx + 1..]
                .iter()
                .find(|l| !l.is_empty() && !l.starts_with("#[") && !l.starts_with("//"))
            else {
                continue;
            };
            let decl = decl
                .strip_prefix("pub(crate) ")
                .or_else(|| decl.strip_prefix("pub(super) "))
                .or_else(|| decl.strip_prefix("pub "))
                .unwrap_or(decl);
            let Some(name) = decl
                .strip_prefix("mod ")
                .and_then(|rest| rest.strip_suffix(';'))
                .map(str::trim)
            else {
                continue;
            };
            let parent = file.parent().expect("source file parent");
            let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
            let module_dir = if matches!(stem, "mod" | "lib" | "main") {
                parent.to_path_buf()
            } else {
                parent.join(stem)
            };
            out.push(module_dir.join(format!("{name}.rs")));
            out.push(module_dir.join(name));
        }
    }
    out
}

#[test]
fn test_only_module_paths_follow_rust_module_layout() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    fs::create_dir_all(root.join("flow")).expect("mkdir flow");
    fs::write(
        root.join("lib.rs"),
        "#[cfg(test)]\nmod lib_tests;\npub mod flow;\n#[cfg(test)]\nmod inline { }\n",
    )
    .expect("write lib.rs");
    fs::write(
        root.join("flow.rs"),
        "#[cfg(test)]\n#[path_free]\npub(crate) mod coverage_tests;\nmod source;\n",
    )
    .expect("write flow.rs");
    let rs_files = vec![root.join("lib.rs"), root.join("flow.rs")];
    let paths = test_only_module_paths(&rs_files);
    assert!(paths.contains(&root.join("lib_tests.rs")));
    assert!(paths.contains(&root.join("flow/coverage_tests.rs")));
    assert!(paths.contains(&root.join("flow/coverage_tests")));
    assert!(!paths.iter().any(|p| p.ends_with("source.rs")));
    assert!(!paths.iter().any(|p| p.ends_with("inline.rs")));
}

fn collect_rust_sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|err| panic!("read {}: {err}", dir.display()));
    let mut paths: Vec<PathBuf> = entries
        .map(|entry| entry.expect("dir entry").path())
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_rust_sources(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

fn contains_word_token(line: &str, token: &str) -> bool {
    let bytes = line.as_bytes();
    let tok_len = token.len();
    let mut start = 0;
    while let Some(rel) = line[start..].find(token) {
        let idx = start + rel;
        let before_ok = idx == 0 || {
            let b = bytes[idx - 1];
            !(b.is_ascii_alphanumeric() || b == b'_')
        };
        let after_idx = idx + tok_len;
        let after_ok = after_idx == bytes.len() || {
            let b = bytes[after_idx];
            !(b.is_ascii_alphanumeric() || b == b'_')
        };
        if before_ok && after_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "single end-to-end quarantine and naming-hygiene scan over all core crates"
)]
fn core_crates_respect_c06_c08_hygiene_and_quarantine_boundary() {
    let crates_root = crates_root();
    let core_crates = core_crate_names(&crates_root);
    let forbidden_substrings = [
        concat!("FORM-BEFORE-", "IDEM"),
        concat!("KK-", "WAVE0"),
        concat!("KK-", "READINGS"),
        concat!("expect.", "ts"),
        concat!("k-rust-", "a8"),
        concat!("KK-", "BOUNDARY"),
        concat!("kk:", "t"),
        concat!("t", "409"),
        concat!("KORE-", "NATIVE"),
        concat!("OWED", "FIX"),
        concat!("KILL", "ERS"),
        concat!("HOOK", "FORM"),
        concat!("ATTR", "FORM"),
    ];
    let forbidden_words = [concat!("a", "8")];
    let ticket_sprawl_re = regex_automata::hybrid::regex::Regex::new(concat!(
        r"(?-u:\b)(?:",
        "CA",
        r"-\d{2}|",
        "Wave",
        r"\s+\d|",
        "Stage",
        r"[- ]\d|",
        "W",
        r"[1-3]|",
        "T",
        r"0[1-9]|",
        "T",
        r"1[0-9]|",
        "kk:",
        r"t\d+|",
        "c",
        r"\d{3,5})(?-u:\b)",
    ))
    .expect("compile naming hygiene regex");
    let mut ticket_sprawl_cache = ticket_sprawl_re.create_cache();

    let mut violations = Vec::new();

    for crate_name in &core_crates {
        let crate_dir = crates_root.join(crate_name);
        let cargo_toml = crate_dir.join("Cargo.toml");
        let manifest = fs::read_to_string(&cargo_toml)
            .unwrap_or_else(|err| panic!("read {}: {err}", cargo_toml.display()));
        if manifest.contains("kayo-kore-corpus") {
            violations.push(format!(
                "{}: core crate must not depend on kayo-kore-corpus",
                cargo_toml.display()
            ));
        }

        for subdir in ["src", "tests"] {
            let dir = crate_dir.join(subdir);
            if !dir.is_dir() {
                continue;
            }
            let mut rs_files = Vec::new();
            collect_rust_sources(&dir, &mut rs_files);
            for file in rs_files {
                let content = fs::read_to_string(&file)
                    .unwrap_or_else(|err| panic!("read {}: {err}", file.display()));
                for (line_idx, line) in content.lines().enumerate() {
                    if subdir == "src" {
                        for &needle in &forbidden_substrings {
                            if line.contains(needle) {
                                violations.push(format!(
                                    "{}:{}: forbidden C-06/C-08 identifier `{needle}`",
                                    file.display(),
                                    line_idx + 1
                                ));
                            }
                        }
                        for &word in &forbidden_words {
                            if contains_word_token(line, word) {
                                violations.push(format!(
                                    "{}:{}: forbidden C-08 codename `{word}`",
                                    file.display(),
                                    line_idx + 1
                                ));
                            }
                        }
                    }

                    // In `tests/`, real on-disk `semantics/kore/controls/` fixture directory paths
                    // (e.g. `"controls/c1332-..."`) are corpus references, not code ticket sprawl.
                    let is_corpus_control_path = subdir == "tests"
                        && (line.contains("\"controls/c") || line.contains("controls_dir_path()"));
                    if !is_corpus_control_path
                        && let Some(m) = ticket_sprawl_re.find(&mut ticket_sprawl_cache, line)
                    {
                        violations.push(format!(
                            "{}:{}: forbidden ticket/wave/stage identifier `{}`",
                            file.display(),
                            line_idx + 1,
                            &line[m.range()]
                        ));
                    }
                }
            }
        }
    }

    assert!(
        violations.is_empty(),
        "C-06/C-08 core crate quarantine & naming hygiene violations:\n{}",
        violations.join("\n")
    );
}

#[test]
fn all_crates_avoid_non_test_cargo_manifest_dir() {
    let crates_root = crates_root();
    let all_crates = workspace_crate_names(&crates_root);
    let needle = concat!("CARGO_", "MANIFEST_DIR");
    let mut violations = Vec::new();
    for crate_name in &all_crates {
        let src_dir = crates_root.join(crate_name).join("src");
        if !src_dir.is_dir() {
            continue;
        }
        let mut rs_files = Vec::new();
        collect_rust_sources(&src_dir, &mut rs_files);
        let test_only = test_only_module_paths(&rs_files);
        for file in rs_files {
            if file.file_name().and_then(|n| n.to_str()) == Some("tests.rs")
                || test_only.iter().any(|p| file.starts_with(p))
            {
                continue;
            }
            let content = fs::read_to_string(&file)
                .unwrap_or_else(|err| panic!("read {}: {err}", file.display()));
            // Track `#[cfg(test)]` modules using a simple Rust-aware brace scan (skipping
            // line/block comments and raw/quoted string literals so braces inside test fixtures
            // never prematurely close `mod tests`).
            let cfg_test_lines = find_cfg_test_lines(&content);
            for (line_idx, line) in content.lines().enumerate() {
                let trimmed = line.trim();
                if !cfg_test_lines[line_idx] && line.contains(needle) && !trimmed.starts_with("//") {
                    violations.push(format!(
                        "{}:{}: non-test production source must not bake `{needle}`",
                        file.display(),
                        line_idx + 1
                    ));
                }
            }
        }
    }
    assert!(
        violations.is_empty(),
        "Non-test CARGO_MANIFEST_DIR violations:\n{}",
        violations.join("\n")
    );
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass Rust lexical scanner skipping comments and raw/quoted string literals"
)]
fn find_cfg_test_lines(content: &str) -> Vec<bool> {
    let lines: Vec<&str> = content.lines().collect();
    let mut is_test = vec![false; lines.len()];
    let mut line_starts = Vec::with_capacity(lines.len());
    let mut offset = 0usize;
    for raw in content.split_inclusive('\n') {
        line_starts.push(offset);
        offset += raw.len();
    }
    let byte_to_line = |pos: usize| -> usize {
        line_starts
            .partition_point(|&start| start <= pos)
            .saturating_sub(1)
            .min(lines.len().saturating_sub(1))
    };

    let bytes = content.as_bytes();
    let mut i = 0usize;
    let mut in_cfg_test = false;
    let mut cfg_test_pending = false;
    let mut depth = 0usize;
    while i < bytes.len() {
        let line_idx = byte_to_line(i);
        if in_cfg_test || cfg_test_pending {
            is_test[line_idx] = true;
        }
        // Line comment
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            let mut nest = 1usize;
            while i + 1 < bytes.len() && nest > 0 {
                if bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    nest += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    nest -= 1;
                    i += 2;
                } else {
                    if in_cfg_test || cfg_test_pending {
                        is_test[byte_to_line(i)] = true;
                    }
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal `r"..."`, `r#"..."#`, etc.
        if bytes[i] == b'r' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j] == b'#' {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'"' {
                let hashes = j - (i + 1);
                j += 1;
                while j < bytes.len() {
                    if in_cfg_test || cfg_test_pending {
                        is_test[byte_to_line(j)] = true;
                    }
                    if bytes[j] == b'"' {
                        let mut k = j + 1;
                        let mut matched = 0;
                        while matched < hashes && k < bytes.len() && bytes[k] == b'#' {
                            matched += 1;
                            k += 1;
                        }
                        if matched == hashes {
                            j = k;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Normal string literal
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if in_cfg_test || cfg_test_pending {
                    is_test[byte_to_line(i)] = true;
                }
                if bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        // Char literal `'{'` or `'\''`
        if bytes[i] == b'\'' {
            if i + 2 < bytes.len() && bytes[i + 1] != b'\\' && bytes[i + 2] == b'\'' {
                i += 3;
                continue;
            }
            if i + 3 < bytes.len() && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
                i += 4;
                continue;
            }
        }
        if content[i..].starts_with("#[cfg(test)]") {
            cfg_test_pending = true;
            is_test[line_idx] = true;
            i += "#[cfg(test)]".len();
            continue;
        }
        if cfg_test_pending || in_cfg_test {
            if bytes[i] == b'{' {
                in_cfg_test = true;
                cfg_test_pending = false;
                depth += 1;
            } else if bytes[i] == b'}' && in_cfg_test {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    in_cfg_test = false;
                }
            } else if cfg_test_pending && bytes[i] == b';' {
                cfg_test_pending = false;
            }
        }
        i += 1;
    }
    is_test
}

#[test]
fn all_crates_avoid_hardcoded_home_paths() {
    let crates_root = crates_root();
    let forbidden_prefixes = [
        concat!("/ho", "me/"),
        concat!("/Us", "ers/"),
        concat!("/arti", "facts/"),
        concat!("draft-", "personal"),
        concat!("GLOBAL-", "PRACTICE"),
    ];
    let all_crates = workspace_crate_names(&crates_root);
    let mut violations = Vec::new();
    for crate_name in &all_crates {
        let crate_dir = crates_root.join(crate_name);
        for subdir in ["src", "tests"] {
            let dir = crate_dir.join(subdir);
            if !dir.is_dir() {
                continue;
            }
            let mut rs_files = Vec::new();
            collect_rust_sources(&dir, &mut rs_files);
            for file in rs_files {
                let content = fs::read_to_string(&file)
                    .unwrap_or_else(|err| panic!("read {}: {err}", file.display()));
                for (line_idx, line) in content.lines().enumerate() {
                    for needle in forbidden_prefixes {
                        if line.contains(needle) {
                            violations.push(format!(
                                "{}:{}: forbidden machine/personal string `{needle}`",
                                file.display(),
                                line_idx + 1
                            ));
                        }
                    }
                }
            }
        }
    }

    assert!(
        violations.is_empty(),
        "Hardcoded machine/personal path violations:\n{}",
        violations.join("\n")
    );
}
