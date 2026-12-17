#![forbid(unsafe_code)]
//! Full-corpus battle tests and `kore-syntax.k` bridge parity verification for `kayo-kore`.

use std::collections::{BTreeMap, HashMap};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use kayo_kore::{
    ALL_KORE_SYNTAX_SYMBOLS, Definition, KastBridgeError, KastTerm, KoreError, Sentence,
    definition_to_kast, digest_definition, digest_pattern, kast_bridge, kast_label_to_kore_symbol,
    kast_to_definition, kast_to_pattern, kore_symbol_to_kast_label, kore_token_sort,
    parse_definition, parse_definition_to_kast, parse_pattern, parse_pattern_to_kast,
    pattern_to_kast, validate_definition, validate_pattern,
};

fn controls_dir_path() -> PathBuf {
    std::env::var_os("KAYO_CONTROLS_DIR").map_or_else(
        || {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../semantics/kore/controls")
        },
        PathBuf::from,
    )
}

fn frozen_definition_path() -> PathBuf {
    std::env::var_os("KAYO_DEFINITION_PATH").map_or_else(
        || {
            let home = std::env::var_os("HOME").unwrap_or_default();
            PathBuf::from(home).join(".cache/kayo/frozen/kore-native-definition.kore")
        },
        PathBuf::from,
    )
}

#[derive(Clone, Debug)]
struct ExpectedSignature {
    kore_symbol: String,
    arg_sorts: Vec<String>,
    result_sort: String,
}

fn collect_all_control_files(controls_dir: &Path) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut case_dirs: Vec<PathBuf> = fs::read_dir(controls_dir)
        .expect("controls directory should be readable")
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .filter(|path| path.is_dir())
        .collect();
    case_dirs.sort();

    let mut definitions = Vec::new();
    let mut patterns = Vec::new();
    for dir in case_dirs {
        let mut kore_files: Vec<PathBuf> = fs::read_dir(&dir)
            .expect("case directory should be readable")
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|path| path.is_file() && path.extension() == Some(OsStr::new("kore")))
            .collect();
        kore_files.sort();
        for file in kore_files {
            if file.file_name() == Some(OsStr::new("start.kore")) {
                patterns.push(file);
            } else {
                definitions.push(file);
            }
        }
    }
    (definitions, patterns)
}

fn extract_kore_syntax_signatures(def: &Definition) -> HashMap<String, ExpectedSignature> {
    let mut sigs = HashMap::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            let Sentence::SymbolDecl {
                symbol,
                arg_sorts,
                result_sort,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            let Some(kast_label) = attributes.string_arg("symbol'Kywd'") else {
                continue;
            };
            if kast_label.starts_with("kore'") || kast_label.starts_with(".List{\"kore'") {
                sigs.insert(
                    kast_label.to_owned(),
                    ExpectedSignature {
                        kore_symbol: symbol.as_str().to_owned(),
                        arg_sorts: arg_sorts
                            .iter()
                            .map(kayo_kore::Sort::to_kore_string)
                            .collect(),
                        result_sort: result_sort.to_kore_string(),
                    },
                );
            }
        }
    }
    sigs
}

fn check_kast_sort_conformance(
    term: &KastTerm,
    expected_sort: &str,
    sigs: &HashMap<String, ExpectedSignature>,
) -> Result<(), String> {
    let mut stack = vec![(term, expected_sort.to_owned())];
    while let Some((node, want_sort)) = stack.pop() {
        match node {
            KastTerm::Token { sort, .. } => {
                let Some(kore_sort) = kore_token_sort(sort) else {
                    return Err(format!("unknown KAST token sort `{sort}`"));
                };
                let actual_sort = format!("{kore_sort}{{}}");
                let ok = actual_sort == want_sort
                    || (want_sort == "SortKoreSymbolId{}"
                        && matches!(sort.as_str(), "KoreId" | "KoreSlashId"))
                    || (want_sort == "SortKoreSort{}" && sort == "KoreId")
                    || (want_sort == "SortKorePattern{}" && sort == "KoreString");
                if !ok {
                    return Err(format!(
                        "token sort `{actual_sort}` does not conform to `{want_sort}`"
                    ));
                }
            }
            KastTerm::Apply { label, args } => {
                let Some(sig) = sigs.get(label) else {
                    return Err(format!("unknown KAST label `{label}` not in frozen definition"));
                };
                if kast_label_to_kore_symbol(label) != Some(sig.kore_symbol.as_str()) {
                    return Err(format!(
                        "KORE symbol name mismatch for `{label}`: bridge has {:?}, frozen has `{}`",
                        kast_label_to_kore_symbol(label),
                        sig.kore_symbol
                    ));
                }
                if sig.arg_sorts.len() != args.len() {
                    return Err(format!(
                        "label `{label}` (`{}`) arity mismatch: expected {}, got {}",
                        sig.kore_symbol,
                        sig.arg_sorts.len(),
                        args.len()
                    ));
                }
                let ok = sig.result_sort == want_sort
                    || (want_sort == "SortKorePattern{}"
                        && matches!(
                            sig.result_sort.as_str(),
                            "SortKoreElemVar{}" | "SortKoreSetVar{}" | "SortKoreApp{}"
                        ));
                if !ok {
                    return Err(format!(
                        "label `{label}` result sort `{}` does not conform to `{want_sort}`",
                        sig.result_sort
                    ));
                }
                for (arg, arg_sort) in args.iter().zip(sig.arg_sorts.iter()).rev() {
                    stack.push((arg, arg_sort.clone()));
                }
            }
        }
    }
    Ok(())
}

fn verify_definition_file(
    path: &Path,
    source: &str,
    sigs: Option<&HashMap<String, ExpectedSignature>>,
) -> Result<(Option<String>, Option<String>), String> {
    match parse_definition_to_kast(source) {
        Ok(kast) => {
            if let Some(sigs) = sigs {
                check_kast_sort_conformance(&kast, "SortKoreDefinition{}", sigs)
                    .map_err(|err| format!("{}: {err}", path.display()))?;
            }
            let direct = parse_definition(source)
                .map_err(|err| format!("direct parse failed for {}: {err}", path.display()))?;
            let decoded = kast_to_definition(&kast)
                .map_err(|err| format!("KAST decode failed for {}: {err}", path.display()))?;
            if direct != decoded {
                return Err(format!("KAST round-trip AST mismatch for {}", path.display()));
            }
            let rebridged = definition_to_kast(&decoded)
                .map_err(|err| format!("KAST re-encode failed for {}: {err}", path.display()))?;
            if kast != rebridged {
                return Err(format!("KAST round-trip term mismatch for {}", path.display()));
            }

            let printed = direct.to_kore_string();
            let reparsed = parse_definition(&printed)
                .map_err(|err| format!("printed reparse failed for {}: {err}", path.display()))?;
            if digest_definition(&direct) != digest_definition(&reparsed) {
                return Err(format!(
                    "parse->print->reparse digest mismatch for {}",
                    path.display()
                ));
            }
            if direct != reparsed {
                return Err(format!(
                    "parse->print->reparse AST mismatch for {}",
                    path.display()
                ));
            }

            let val_err = validate_definition(&direct).err().map(|e| e.to_string());
            Ok((val_err, None))
        }
        Err(KastBridgeError::RequiresFallbackParser(err)) => Ok((None, Some(err.to_string()))),
        Err(err) => Err(format!("unexpected bridge error for {}: {err}", path.display())),
    }
}

fn verify_pattern_file(
    path: &Path,
    source: &str,
    sigs: Option<&HashMap<String, ExpectedSignature>>,
) -> Result<(Option<String>, Option<String>), String> {
    match parse_pattern_to_kast(source) {
        Ok(kast) => {
            if let Some(sigs) = sigs {
                check_kast_sort_conformance(&kast, "SortKorePattern{}", sigs)
                    .map_err(|err| format!("{}: {err}", path.display()))?;
            }
            let direct = parse_pattern(source)
                .map_err(|err| format!("direct parse failed for {}: {err}", path.display()))?;
            let decoded = kast_to_pattern(&kast)
                .map_err(|err| format!("KAST decode failed for {}: {err}", path.display()))?;
            if direct != decoded {
                return Err(format!("KAST round-trip AST mismatch for {}", path.display()));
            }
            let rebridged = pattern_to_kast(&decoded)
                .map_err(|err| format!("KAST re-encode failed for {}: {err}", path.display()))?;
            if kast != rebridged {
                return Err(format!("KAST round-trip term mismatch for {}", path.display()));
            }

            let printed = direct.to_kore_string();
            let reparsed = parse_pattern(&printed)
                .map_err(|err| format!("printed reparse failed for {}: {err}", path.display()))?;
            if digest_pattern(&direct) != digest_pattern(&reparsed) {
                return Err(format!(
                    "parse->print->reparse digest mismatch for {}",
                    path.display()
                ));
            }
            if direct != reparsed {
                return Err(format!(
                    "parse->print->reparse AST mismatch for {}",
                    path.display()
                ));
            }

            let val_err = validate_pattern(&direct).err().map(|e| e.to_string());
            Ok((val_err, None))
        }
        Err(KastBridgeError::RequiresFallbackParser(err)) => Ok((None, Some(err.to_string()))),
        Err(err) => Err(format!("unexpected bridge error for {}: {err}", path.display())),
    }
}

#[test]
fn fast_representative_controls_and_bridge_parity() {
    // Verify bijection table completeness independently of filesystem fixtures.
    assert_eq!(ALL_KORE_SYNTAX_SYMBOLS.len(), 48);
    for &(label, kore_sym, _) in ALL_KORE_SYNTAX_SYMBOLS {
        assert_eq!(kast_label_to_kore_symbol(label), Some(kore_sym));
        assert_eq!(kore_symbol_to_kast_label(kore_sym), Some(label));
    }

    // Verify all 24 pattern forms + wide/raw SortBytes strings round-trip cleanly.
    let synthetic_def = r#"
    [source{}("synthetic"), \customAttr{}(f{}("\xc4\x80"))]
    module BASE
      sort SortS{} []
      hooked-sort SortBytes{} [hook{}("BYTES.Bytes")]
      symbol \slashSym{S}(S, S) : S [assoc{}()]
      hooked-symbol concat{}(SortBytes{}, SortBytes{}) : SortBytes{} [hook{}("BYTES.concat")]
      alias dup{S}(S) : S where dup{S}(X:S) := \and{S}(X:S, X:S) []
    endmodule []
    module MAIN
      import BASE []
      axiom{S}
        \iff{S}(
          \exists{S}(X:S, \forall{S}(Y:S, \equals{S, S}(X:S, Y:S))),
          \mu{}(@A:S, \nu{}(@B:S, \or{S}(
            \top{S}(),
            \bottom{S}(),
            \not{S}(\ceil{S, S}(@A:S)),
            \floor{S, S}(\next{S}(@B:S)),
            \in{S, S}(@A:S, @B:S),
            \implies{S}(\rewrites{S}(@A:S, @B:S), \left-assoc{}(\slashSym{S}(@A:S, @B:S, @A:S))),
            \right-assoc{}(\slashSym{S}(@A:S, @B:S))
          )))
        ) [label{}("all-connectives")]
      claim{}
        \equals{SortBytes{}, SortBytes{}}(
          \dv{SortBytes{}}("\xc4\x80"),
          \dv{SortBytes{}}("\u0100")
        ) []
    endmodule []
    "#;
    let syn_def = parse_definition(synthetic_def).expect("synthetic definition parses");
    validate_definition(&syn_def).expect("synthetic definition validates");
    let syn_kast = parse_definition_to_kast(synthetic_def).expect("synthetic definition bridges");
    let syn_decoded = kast_to_definition(&syn_kast).expect("synthetic KAST decodes");
    assert_eq!(syn_def, syn_decoded);
    assert_eq!(definition_to_kast(&syn_decoded), Ok(syn_kast));
    let syn_reparsed =
        parse_definition(&syn_def.to_kore_string()).expect("synthetic printed reparses");
    assert_eq!(digest_definition(&syn_def), digest_definition(&syn_reparsed));

    let controls_dir = controls_dir_path();
    if !controls_dir.exists() {
        return;
    }

    let (defs, pats) = collect_all_control_files(&controls_dir);
    assert!(defs.len() >= 2000, "expected full controls definitions");
    assert!(pats.len() >= 2000, "expected full controls patterns");

    // Strided sample of 200 definitions + 200 start patterns for fast default CI.
    let step = (defs.len() / 200).max(1);
    let mut parsed_defs = 0_usize;
    let mut parsed_pats = 0_usize;
    for path in defs.iter().step_by(step).take(200) {
        let src = fs::read_to_string(path).expect("readable definition");
        let (_, fallback) = verify_definition_file(path, &src, None).expect("definition parity");
        if fallback.is_none() {
            parsed_defs += 1;
        }
    }
    for path in pats.iter().step_by(step).take(200) {
        let src = fs::read_to_string(path).expect("readable pattern");
        let (_, fallback) = verify_pattern_file(path, &src, None).expect("pattern parity");
        if fallback.is_none() {
            parsed_pats += 1;
        }
    }
    assert!(
        parsed_defs > 180,
        "expected >180 valid sampled definitions, got {parsed_defs}"
    );
    assert!(
        parsed_pats > 180,
        "expected >180 valid sampled patterns, got {parsed_pats}"
    );
}

fn file_label(path: &Path) -> String {
    path.file_name()
        .expect("control file must have a file name")
        .to_string_lossy()
        .into_owned()
}

fn parent_label(path: &Path) -> String {
    path.parent()
        .and_then(Path::file_name)
        .expect("start.kore must have a parent case directory")
        .to_string_lossy()
        .into_owned()
}

fn verify_frozen_definition(frozen_path: &Path) -> HashMap<String, ExpectedSignature> {
    let frozen_src = fs::read_to_string(frozen_path).expect("frozen definition readable");
    let t_parse = Instant::now();
    let frozen_def = parse_definition(&frozen_src).expect("frozen definition must parse");
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1000.0;

    let t_val = Instant::now();
    validate_definition(&frozen_def).expect("frozen definition must validate");
    let val_ms = t_val.elapsed().as_secs_f64() * 1000.0;

    let t_digest = Instant::now();
    let d1 = digest_definition(&frozen_def);
    let digest_ms = t_digest.elapsed().as_secs_f64() * 1000.0;

    let t_print = Instant::now();
    let printed = frozen_def.to_kore_string();
    let print_ms = t_print.elapsed().as_secs_f64() * 1000.0;

    let reparsed = parse_definition(&printed).expect("printed frozen definition must reparse");
    assert_eq!(
        d1,
        digest_definition(&reparsed),
        "frozen definition round-trip digest mismatch"
    );

    let t_bridge = Instant::now();
    let frozen_kast =
        definition_to_kast(&frozen_def).expect("29k-sentence frozen definition bridges to KAST");
    let bridge_ms = t_bridge.elapsed().as_secs_f64() * 1000.0;

    let t_decode = Instant::now();
    let frozen_decoded =
        kast_to_definition(&frozen_kast).expect("29k-sentence frozen KAST decodes cleanly");
    let decode_ms = t_decode.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(
        d1,
        digest_definition(&frozen_decoded),
        "frozen definition KAST bridge round-trip digest mismatch"
    );
    drop(frozen_kast);

    let sigs = extract_kore_syntax_signatures(&frozen_def);
    for &(label, kore_sym, arity) in ALL_KORE_SYNTAX_SYMBOLS {
        let sig = sigs
            .get(label)
            .unwrap_or_else(|| panic!("frozen definition missing KAST label `{label}`"));
        assert_eq!(
            sig.kore_symbol, kore_sym,
            "KORE symbol name mismatch for `{label}`"
        );
        assert_eq!(
            sig.arg_sorts.len(),
            arity,
            "arity mismatch for `{label}` (`{}`)",
            sig.kore_symbol
        );
    }
    assert_eq!(
        sigs.len(),
        ALL_KORE_SYNTAX_SYMBOLS.len(),
        "unexpected extra kore-syntax.k symbols in frozen definition: {:?}",
        sigs.keys().collect::<Vec<_>>()
    );

    for token_sort in [
        kast_bridge::TOKEN_SORT_ID,
        kast_bridge::TOKEN_SORT_SLASH_ID,
        kast_bridge::TOKEN_SORT_SET_VAR_ID,
        kast_bridge::TOKEN_SORT_STRING,
    ] {
        let expected_sort = kore_token_sort(token_sort).expect("token sort mapped");
        let found = frozen_def.modules.iter().any(|m| {
            m.sentences.iter().any(|s| {
                matches!(
                    s,
                    Sentence::SortDecl { name, .. } if name.as_str() == expected_sort
                )
            })
        });
        assert!(found, "frozen definition missing token sort `{expected_sort}`");
    }

    println!(
        "FROZEN_DEF bytes={} modules={} parse_ms={parse_ms:.2} validate_ms={val_ms:.2} digest_ms={digest_ms:.2} print_ms={print_ms:.2} bridge_ms={bridge_ms:.2} decode_ms={decode_ms:.2} kore_syntax_symbols={}",
        frozen_src.len(),
        frozen_def.modules.len(),
        sigs.len()
    );
    sigs
}

fn benchmark_hot_controls(
    def_sources: &[(PathBuf, String)],
    pat_sources: &[(PathBuf, String)],
) -> (usize, usize, f64) {
    let t_hot = Instant::now();
    let mut hot_defs_bridged = 0_usize;
    let mut hot_pats_bridged = 0_usize;
    for (_, src) in def_sources {
        if let Ok(def) = parse_definition(src) {
            let _ = validate_definition(&def);
            if definition_to_kast(&def).is_ok() {
                hot_defs_bridged += 1;
            }
        }
    }
    for (_, src) in pat_sources {
        if let Ok(pat) = parse_pattern(src) {
            let _ = validate_pattern(&pat);
            if pattern_to_kast(&pat).is_ok() {
                hot_pats_bridged += 1;
            }
        }
    }
    (hot_defs_bridged, hot_pats_bridged, t_hot.elapsed().as_secs_f64() * 1000.0)
}

#[test]
#[ignore = "full 4,150-file controls corpus and 28.8 MB frozen definition benchmark"]
fn full_corpus_4150_controls_and_frozen_definition() {
    let frozen_path = frozen_definition_path();
    let controls_dir = controls_dir_path();
    assert!(frozen_path.exists(), "frozen definition.kore must exist");
    assert!(controls_dir.exists(), "controls directory must exist");

    let sigs = verify_frozen_definition(&frozen_path);

    let (def_files, pat_files) = collect_all_control_files(&controls_dir);
    let def_sources: Vec<(PathBuf, String)> = def_files
        .into_iter()
        .map(|p| {
            let s = fs::read_to_string(&p).expect("readable definition");
            (p, s)
        })
        .collect();
    let pat_sources: Vec<(PathBuf, String)> = pat_files
        .into_iter()
        .map(|p| {
            let s = fs::read_to_string(&p).expect("readable pattern");
            (p, s)
        })
        .collect();

    let total_bytes: usize = def_sources.iter().map(|(_, s)| s.len()).sum::<usize>()
        + pat_sources.iter().map(|(_, s)| s.len()).sum::<usize>();

    let mut def_ok = 0_usize;
    let mut def_validated = 0_usize;
    let mut def_val_errors: Vec<(String, String)> = Vec::new();
    let mut def_fallbacks: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut pat_ok = 0_usize;
    let mut pat_validated = 0_usize;
    let mut pat_val_errors: Vec<(String, String)> = Vec::new();
    let mut pat_fallbacks: BTreeMap<String, Vec<String>> = BTreeMap::new();

    let t_full = Instant::now();
    for (path, src) in &def_sources {
        let (val_err, fallback) = verify_definition_file(path, src, Some(&sigs))
            .unwrap_or_else(|err| panic!("{err}"));
        if let Some(reason) = fallback {
            def_fallbacks.entry(reason).or_default().push(file_label(path));
        } else {
            def_ok += 1;
            if let Some(err) = val_err {
                def_val_errors.push((file_label(path), err));
            } else {
                def_validated += 1;
            }
        }
    }
    for (path, src) in &pat_sources {
        let (val_err, fallback) = verify_pattern_file(path, src, Some(&sigs))
            .unwrap_or_else(|err| panic!("{err}"));
        if let Some(reason) = fallback {
            pat_fallbacks
                .entry(reason)
                .or_default()
                .push(parent_label(path));
        } else {
            pat_ok += 1;
            if let Some(err) = val_err {
                pat_val_errors.push((parent_label(path), err));
            } else {
                pat_validated += 1;
            }
        }
    }
    let full_roundtrip_ms = t_full.elapsed().as_secs_f64() * 1000.0;

    let (hot_defs_bridged, hot_pats_bridged, hot_ms) =
        benchmark_hot_controls(&def_sources, &pat_sources);

    let def_fb_count: usize = def_fallbacks.values().map(Vec::len).sum();
    let pat_fb_count: usize = pat_fallbacks.values().map(Vec::len).sum();
    println!(
        "CONTROLS total_files={} total_bytes={} def_ok={} def_validated={} def_fallback={} pat_ok={} pat_validated={} pat_fallback={} full_roundtrip_ms={full_roundtrip_ms:.2} hot_parse_val_bridge_ms={hot_ms:.2} hot_bridged={}",
        def_sources.len() + pat_sources.len(),
        total_bytes,
        def_ok,
        def_validated,
        def_fb_count,
        pat_ok,
        pat_validated,
        pat_fb_count,
        hot_defs_bridged + hot_pats_bridged,
    );
    for (reason, files) in &def_fallbacks {
        println!("DEF_FALLBACK ({}): {} -> {:?}", files.len(), reason, files);
    }
    for (reason, files) in &pat_fallbacks {
        println!("PAT_FALLBACK ({}): {} -> {:?}", files.len(), reason, files);
    }
    for (file, err) in &def_val_errors {
        println!("DEF_VAL_ERR: {file} -> {err}");
    }
    for (file, err) in &pat_val_errors {
        println!("PAT_VAL_ERR: {file} -> {err}");
    }

    assert_eq!(def_ok, hot_defs_bridged);
    assert_eq!(pat_ok, hot_pats_bridged);
    assert_eq!(def_sources.len() + pat_sources.len(), 4150);
    assert_eq!(def_fb_count, 1);
    assert_eq!(pat_fb_count, 2);

    assert!(matches!(
        parse_definition_to_kast("[]"),
        Err(KastBridgeError::RequiresFallbackParser(KoreError::Syntax { .. }))
    ));
}
