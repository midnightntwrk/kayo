#![forbid(unsafe_code)]
//! Corpus property: for every `kayo-lang` corpus spec that elaborates and lowers,
//! `parse(print(def)) == def` and `digest(parse(print(def))) == digest(def)`.

use kayo_kore::{digest_definition, parse_definition};
use kayo_lang_core::lang::load_and_elaborate_with_overrides;
use kayo_lang_kore::{KoreProfile, emit_validated_kore, emit_validated_kore_definition};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

const MIN_LOWERED_SPECS: usize = 50;

fn corpus_specs() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/corpus");
    let mut specs: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("read {}: {err}", dir.display()))
        .map(|entry| entry.expect("corpus dir entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "kayo"))
        .collect();
    specs.sort();
    specs
}

#[test]
fn corpus_kore_definitions_survive_print_parse_with_identical_digest() {
    let overrides = BTreeMap::new();
    let mut lowered = 0_usize;
    let mut failures = Vec::new();
    for spec in corpus_specs() {
        let Ok((_, core)) = load_and_elaborate_with_overrides(&spec, &overrides) else {
            continue;
        };
        for profile in [KoreProfile::Default, KoreProfile::StrictExpression] {
            let Ok(def) = emit_validated_kore_definition(&core, profile) else {
                continue;
            };
            lowered += 1;
            let label = format!("{} ({profile:?})", spec.display());
            let printed = def.to_kore_string();
            match parse_definition(&printed) {
                Ok(reparsed) => {
                    if reparsed != def {
                        failures.push(format!("{label}: parse(print(def)) != def"));
                    }
                    if digest_definition(&reparsed) != digest_definition(&def) {
                        failures.push(format!("{label}: digest(parse(print(def))) != digest(def)"));
                    }
                }
                Err(err) => failures.push(format!("{label}: printed KORE does not parse: {err}")),
            }
            match emit_validated_kore(&core, profile).map(|text| parse_definition(&text)) {
                Ok(Ok(from_text)) if from_text == def => {}
                Ok(Ok(_)) => failures.push(format!("{label}: emitted text parses to another definition")),
                Ok(Err(err)) => failures.push(format!("{label}: emitted text does not parse: {err}")),
                Err(err) => failures.push(format!("{label}: text emission failed: {err}")),
            }
        }
    }
    assert!(
        lowered >= MIN_LOWERED_SPECS,
        "vacuous corpus scan: only {lowered} spec/profile pairs lowered"
    );
    assert!(failures.is_empty(), "round-trip failures:\n{}", failures.join("\n"));
}
