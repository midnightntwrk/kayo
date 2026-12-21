#![forbid(unsafe_code)]
//! KORE-in-K corpus compilation and parity integration tests.

use std::path::PathBuf;

use kayo_k_frontend::{CompileOptions, CompiledWorkspace, load_sources_from_disk, lower_modules_parallel};
use kayo_kore::validate_definition;
use kayo_telemetry::NullTelemetrySink;

fn report_kore_parity(def: &kayo_kore::Definition, ref_path: &std::path::Path) {
    use kayo_kore::Sentence;
    use rustc_hash::FxHashSet;

    let Ok(ref_text) = std::fs::read_to_string(ref_path) else {
        return;
    };
    let mut our_sorts: FxHashSet<String> = FxHashSet::default();
    let mut our_hooked_sorts: FxHashSet<String> = FxHashSet::default();
    let mut our_plain_syms: FxHashSet<String> = FxHashSet::default();
    let mut our_hooked_syms: FxHashSet<String> = FxHashSet::default();
    for m in &def.modules {
        for s in &m.sentences {
            match s {
                Sentence::SortDecl { name, .. } => {
                    our_sorts.insert(name.as_str().to_owned());
                }
                Sentence::HookedSortDecl { name, .. } => {
                    our_hooked_sorts.insert(name.as_str().to_owned());
                }
                Sentence::SymbolDecl { symbol, .. } => {
                    our_plain_syms.insert(symbol.as_str().to_owned());
                }
                Sentence::HookedSymbolDecl { symbol, .. } => {
                    our_hooked_syms.insert(symbol.as_str().to_owned());
                }
                _ => {}
            }
        }
    }

    let mut ref_sorts: FxHashSet<String> = FxHashSet::default();
    let mut ref_hooked_sorts: FxHashSet<String> = FxHashSet::default();
    let mut ref_plain_syms: FxHashSet<String> = FxHashSet::default();
    let mut ref_hooked_syms: FxHashSet<String> = FxHashSet::default();
    for line in ref_text.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("sort ")
            && let Some((name, _)) = rest.split_once('{')
        {
            ref_sorts.insert(name.trim().to_owned());
        } else if let Some(rest) = trimmed.strip_prefix("hooked-sort ")
            && let Some((name, _)) = rest.split_once('{')
        {
            ref_hooked_sorts.insert(name.trim().to_owned());
        } else if let Some(rest) = trimmed.strip_prefix("symbol ")
            && let Some((name, _)) = rest.split_once('{')
        {
            ref_plain_syms.insert(name.trim().to_owned());
        } else if let Some(rest) = trimmed.strip_prefix("hooked-symbol ")
            && let Some((name, _)) = rest.split_once('{')
        {
            ref_hooked_syms.insert(name.trim().to_owned());
        }
    }

    let missing_sorts = ref_sorts.difference(&our_sorts).count();
    let missing_hooked_sorts = ref_hooked_sorts.difference(&our_hooked_sorts).count();
    let missing_hooked_syms = ref_hooked_syms.difference(&our_hooked_syms).count();
    let extra_hooked_syms = our_hooked_syms.difference(&ref_hooked_syms).count();
    let missing_plain = ref_plain_syms.difference(&our_plain_syms).count();
    let extra_plain = our_plain_syms.difference(&ref_plain_syms).count();

    eprintln!("=== Parity vs frozen kore-native-definition.kore ===");
    eprintln!(
        "  sorts:        ours={}, ref={}, missing={missing_sorts}",
        our_sorts.len(),
        ref_sorts.len()
    );
    eprintln!(
        "  hooked-sorts: ours={}, ref={}, missing={missing_hooked_sorts}",
        our_hooked_sorts.len(),
        ref_hooked_sorts.len()
    );
    eprintln!(
        "  hooked-syms:  ours={}, ref={}, missing={missing_hooked_syms}, extra={extra_hooked_syms}",
        our_hooked_syms.len(),
        ref_hooked_syms.len()
    );
    eprintln!(
        "  plain syms:   ours={}, ref={}, missing={missing_plain}, extra={extra_plain}",
        our_plain_syms.len(),
        ref_plain_syms.len()
    );
    assert_eq!(missing_hooked_sorts, 0, "all hooked sorts must match reference");
    assert_eq!(missing_hooked_syms, 0, "all hooked symbols must match reference");
}

struct BenchTelemetry(std::sync::Mutex<Vec<(kayo_telemetry::TelemetryEvent, u64, u64)>>);

impl kayo_telemetry::TelemetrySink for BenchTelemetry {
    fn record(&self, event: kayo_telemetry::TelemetryEvent) {
        let (mut rss_kb, mut hwm_kb) = (0_u64, 0_u64);
        if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
            for line in status.lines() {
                if let Some(rest) = line.strip_prefix("VmRSS:") {
                    rss_kb = rest
                        .split_whitespace()
                        .next()
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(0);
                } else if let Some(rest) = line.strip_prefix("VmHWM:") {
                    hwm_kb = rest
                        .split_whitespace()
                        .next()
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(0);
                }
            }
        }
        self.0
            .lock()
            .expect("telemetry mutex unpoisoned")
            .push((event, rss_kb, hwm_kb));
    }
}

fn print_emitted_kore_stats(def: &kayo_kore::Definition, used_hooks: usize) {
    use kayo_kore::Sentence;
    let (mut sorts, mut hooked_sorts, mut symbols, mut hooked_symbols, mut aliases, mut axioms, mut claims) =
        (0_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize);
    for m in &def.modules {
        for s in &m.sentences {
            match s {
                Sentence::SortDecl { .. } => sorts += 1,
                Sentence::HookedSortDecl { .. } => hooked_sorts += 1,
                Sentence::SymbolDecl { .. } => symbols += 1,
                Sentence::HookedSymbolDecl { .. } => hooked_symbols += 1,
                Sentence::AliasDecl { .. } => aliases += 1,
                Sentence::Axiom { .. } => axioms += 1,
                Sentence::Claim { .. } => claims += 1,
                Sentence::Import { .. } => {}
            }
        }
    }
    eprintln!(
        "Emitted KORE stats: sorts={sorts}, hooked_sorts={hooked_sorts}, symbols={symbols}, hooked_symbols={hooked_symbols}, aliases={aliases}, axioms={axioms}, claims={claims}, used_hooks={used_hooks}",
    );
}

#[test]
#[ignore = "full kore.k corpus benchmark and parity diagnostic"]
fn compiles_kore_native_corpus_with_validation_and_parity() {
    use std::sync::Mutex;
    use std::time::Instant;

    
    let include_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
    let main_file = include_dir.join("kore.k");
    let options = CompileOptions {
        main_file,
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
        include_dirs: vec![include_dir],
        emit_standard_kore: true,
    };

    let telemetry = BenchTelemetry(Mutex::new(Vec::new()));
    let t_total = Instant::now();
    let workspace = CompiledWorkspace::compile_from_disk(&options, &telemetry)
        .expect("compile_from_disk succeeds on kore.k");
    let compile_elapsed = t_total.elapsed();

    eprintln!("=== End-to-End Parallel Compilation of kore.k ===");
    eprintln!("Total wall time: {compile_elapsed:?}");
    for (event, rss_kb, hwm_kb) in telemetry
        .0
        .lock()
        .expect("telemetry mutex unpoisoned")
        .iter()
    {
        eprintln!(
            "  stage {:30} {:5}.{:02} ms (count={:?}, rss={} MiB, hwm={} MiB)",
            event.stage,
            event.duration_micros / 1_000,
            (event.duration_micros % 1_000) / 10,
            event.count,
            rss_kb / 1024,
            hwm_kb / 1024,
        );
    }

    let def = workspace.definition();
    let t_val = Instant::now();
    let val_res = validate_definition(def);
    let val_elapsed = t_val.elapsed();
    eprintln!(
        "validate_definition: {val_elapsed:?} -> {:?}",
        val_res.as_ref().map(|()| "OK")
    );

    print_emitted_kore_stats(def, workspace.bundle().manifest.used_hooks.len());
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if line.starts_with("VmHWM:") || line.starts_with("VmRSS:") {
                eprintln!("Memory {line}");
            }
        }
    }

    if let Some(home) = std::env::var_os("HOME") {
        let ref_path = PathBuf::from(home).join(".cache/kayo/frozen/kore-native-definition.kore");
        report_kore_parity(def, &ref_path);
    }
    val_res.expect("emitted kore.k definition must pass KORE validation");
}


#[test]
fn hash_fun_length_bound_mutant_on_kore_hooks_compiles_and_validates() {
    let kore_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
    let main_file = kore_dir.join("kore.k");
    let options = CompileOptions {
        main_file,
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
        include_dirs: vec![kore_dir],
        emit_standard_kore: true,
    };

    let mut sources = load_sources_from_disk(&options).expect("load kore.k sources");
    let hooks = sources
        .iter_mut()
        .find(|s| s.path.file_name().is_some_and(|n| n == "kore-hooks.k"))
        .expect("kore-hooks.k in sources");

    let find_1 = "( L:KoreString ))\n    => dvAppMatch(unnamedSym(facts(Fu, Di, In, At, Sy), G), oneValueWhy(facts(Fu, Di, In, At, Sy), G), facts(Fu, Di, In, At, Sy), `kore'App`(G, Gs, Ps), litOf(At, S, L))";
    let replace_1 = "( L:KoreString ))\n    => #if symString(G) ==String \"LblInt2BytesNoLen\" andBool fnAttr(At, G) andBool hookOf(At, G) ==String \"\"\n           andBool domainSort(At, resultAt(Sy, G), \"BYTES.Bytes\") andBool oneValueWhy(facts(Fu, Di, In, At, Sy), G) ==K noWhy\n           andBool #fun(hargs(ListItem(hInt(I:Int)) ListItem(hEnum(E:String)) ListItem(hEnum(U:String)))\n                        => I <Int 0 andBool isEndian(E) andBool U ==String \"unsignedBytes\"\n                           andBool #fun(dvLitBytes(T:String) => lengthString(T) <Int (log2Int(0 -Int I) +Int 8) /Int 8)(litOf(At, S, L)))(argsOf(At, Sy, Ps))\n       #then apart\n       #else dvAppMatch(unnamedSym(facts(Fu, Di, In, At, Sy), G), oneValueWhy(facts(Fu, Di, In, At, Sy), G), facts(Fu, Di, In, At, Sy), `kore'App`(G, Gs, Ps), litOf(At, S, L)) #fi";
    assert!(hooks.contents.contains(find_1), "find_1 must match kore-hooks.k");
    hooks.contents = hooks.contents.replacen(find_1, replace_1, 1);

    let find_2 = "Ps:KorePatterns))\n    => dvAppMatch(unnamedSym(facts(Fu, Di, In, At, Sy), G), oneValueWhy(facts(Fu, Di, In, At, Sy), G), facts(Fu, Di, In, At, Sy), `kore'App`(G, Gs, Ps), litOf(At, S, L))";
    let replace_2 = "Ps:KorePatterns))\n    => #if symString(G) ==String \"LblInt2BytesNoLen\" andBool fnAttr(At, G) andBool hookOf(At, G) ==String \"\"\n           andBool domainSort(At, resultAt(Sy, G), \"BYTES.Bytes\") andBool oneValueWhy(facts(Fu, Di, In, At, Sy), G) ==K noWhy\n           andBool #fun(hargs(ListItem(hInt(I:Int)) ListItem(hEnum(E:String)) ListItem(hEnum(U:String)))\n                        => I <Int 0 andBool isEndian(E) andBool U ==String \"unsignedBytes\"\n                           andBool #fun(dvLitBytes(T:String) => lengthString(T) <Int (log2Int(0 -Int I) +Int 8) /Int 8)(litOf(At, S, L)))(argsOf(At, Sy, Ps))\n       #then apart\n       #else dvAppMatch(unnamedSym(facts(Fu, Di, In, At, Sy), G), oneValueWhy(facts(Fu, Di, In, At, Sy), G), facts(Fu, Di, In, At, Sy), `kore'App`(G, Gs, Ps), litOf(At, S, L)) #fi";
    assert!(hooks.contents.contains(find_2), "find_2 must match kore-hooks.k");
    hooks.contents = hooks.contents.replacen(find_2, replace_2, 1);

    let lowered = lower_modules_parallel(&sources, &options, &NullTelemetrySink)
        .expect("mutated kore.k with nested #fun must compile cleanly");
    validate_definition(&lowered.bundle.payload.definition)
        .expect("mutated kore.k with nested #fun must pass KORE validation");
}


#[test]
fn kore_native_config_with_bool_and_negative_int_cells_compiles_and_validates() {
    let kore_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
    let main_file = kore_dir.join("kore.k");
    let options = CompileOptions {
        main_file,
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
        include_dirs: vec![kore_dir],
        emit_standard_kore: true,
    };

    let mut sources = load_sources_from_disk(&options).expect("load kore.k sources");
    let decls = sources
        .iter_mut()
        .find(|s| s.path.file_name().is_some_and(|n| n == "kore-decls.k"))
        .expect("kore-decls.k in sources");

    let anchor = "<namesNoDatum> noFinalsRun </namesNoDatum>";
    assert!(decls.contents.contains(anchor), "anchor cell must exist in kore-decls.k");
    decls.contents = decls.contents.replacen(
        anchor,
        "<namesNoDatum> noFinalsRun </namesNoDatum>\n      <testFlag> false </testFlag>\n      <testNeg> -1 </testNeg>",
        1,
    );

    let lowered = lower_modules_parallel(&sources, &options, &NullTelemetrySink)
        .expect("kore.k with <testFlag> false </testFlag> and <testNeg> -1 </testNeg> must compile");
    let def = &lowered.bundle.payload.definition;
    validate_definition(def).expect("emitted kore.k with test cells must pass validation");

    let mut printed = String::new();
    kayo_kore::print_definition(def, &mut printed).expect("print succeeds");
    assert!(
        printed.contains("symbol Lbl'-LT-'testFlag'-GT-'{}(SortBool{}) : SortTestFlagCell{}"),
        "expected SortBool for <testFlag> false </testFlag> in kore.k"
    );
    assert!(
        printed.contains("symbol Lbl'-LT-'testNeg'-GT-'{}(SortInt{}) : SortTestNegCell{}"),
        "expected SortInt for <testNeg> -1 </testNeg> in kore.k"
    );
    assert!(
        printed.contains(r#"Lbl'-LT-'testFlag'-GT-'{}(\dv{SortBool{}}("false"))"#),
        "expected \\dv{{SortBool{{}}}}(\"false\") in initTestFlagCell"
    );
    assert!(
        printed.contains(r#"Lbl'-LT-'testNeg'-GT-'{}(\dv{SortInt{}}("-1"))"#),
        "expected \\dv{{SortInt{{}}}}(\"-1\") in initTestNegCell"
    );
}


#[test]
fn kore_native_reintroduced_mistyped_declarations_fail_compile_naming_rule() {
    let kore_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
    let main_file = kore_dir.join("kore.k");
    let options = CompileOptions {
        main_file,
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
        include_dirs: vec![kore_dir],
        emit_standard_kore: false,
    };

    let base_sources = load_sources_from_disk(&options).expect("load kore.k sources");

    // Unmodified kore.k on main must compile cleanly.
    let clean = lower_modules_parallel(&base_sources, &options, &NullTelemetrySink)
        .expect("unmodified kore.k must compile cleanly");
    validate_definition(&clean.bundle.payload.definition)
        .expect("unmodified kore.k must pass KORE validation");

    // Slip 1: `syntax Bool ::= writtenOrderFree()` inserted inside the EvRes block before
    // `| writtenBy(...)` and `| ctorStandBy(...)`.
    let mut slip1_sources = base_sources.clone();
    let decls1 = slip1_sources
        .iter_mut()
        .find(|s| s.path.file_name().is_some_and(|n| n == "kore-decls.k"))
        .expect("kore-decls.k present");
    let find_slip1 = concat!(
        "                 | writtenBy(EqJd, Ctx, Map, List, KoreSymbolId, KorePatterns, EqAx, List) [function, total, symbol(writtenBy)]\n",
        "                 | ctorStandBy(Bool, EvRes, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorStandBy)]   // whether the verdict's reason is no model, the reason, ..\n",
        "  syntax EvRes ::= ctorPremBy(Bool, EvRes, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorPremBy)]\n",
        "  syntax Bool ::= writtenOrderFree()                                                     [function, total, symbol(writtenOrderFree)]",
    );
    let replace_slip1 = concat!(
        "  syntax Bool ::= writtenOrderFree()                                                     [function, total, symbol(writtenOrderFree)]\n",
        "                 | writtenBy(EqJd, Ctx, Map, List, KoreSymbolId, KorePatterns, EqAx, List) [function, total, symbol(writtenBy)]\n",
        "                 | ctorStandBy(Bool, EvRes, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorStandBy)]   // whether the verdict's reason is no model, the reason, ..\n",
        "  syntax EvRes ::= ctorPremBy(Bool, EvRes, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorPremBy)]",
    );
    assert!(decls1.contents.contains(find_slip1), "slip1 anchor must exist in kore-decls.k");
    decls1.contents = decls1.contents.replacen(find_slip1, replace_slip1, 1);

    let err1 = lower_modules_parallel(&slip1_sources, &options, &NullTelemetrySink)
        .expect_err("reintroduced EvRes->Bool slip must fail kore.k compile")
        .to_string();
    assert!(
        err1.contains("kore-eval.k:")
            && err1.contains("`EvRes`")
            && err1.contains("`Bool`")
            && (err1.contains("writtenVal") || err1.contains("writtenBy") || err1.contains("ctorStandBy")),
        "slip1 compile error must name the mistyped rule and sorts: {err1}"
    );

    // Slip 2: `syntax Int ::= lowBit(Int)` inserted inside the HVal block before
    // `| fAboveRange(Bool, Int, Int)`.
    let mut slip2_sources = base_sources;
    let decls2 = slip2_sources
        .iter_mut()
        .find(|s| s.path.file_name().is_some_and(|n| n == "kore-decls.k"))
        .expect("kore-decls.k present");
    let find_slip2 = concat!(
        "                | fAboveRange(Bool, Int, Int)       [function, total, symbol(fAboveRange)]   // negative, the format\n",
        "  syntax Int ::= lowBit(Int) [function, total, symbol(lowBit)]   // the index of X's least set bit; 0 at X = 0",
    );
    let replace_slip2 = concat!(
        "  syntax Int ::= lowBit(Int) [function, total, symbol(lowBit)]   // the index of X's least set bit; 0 at X = 0\n",
        "                | fAboveRange(Bool, Int, Int)       [function, total, symbol(fAboveRange)]   // negative, the format",
    );
    assert!(decls2.contents.contains(find_slip2), "slip2 anchor must exist in kore-decls.k");
    decls2.contents = decls2.contents.replacen(find_slip2, replace_slip2, 1);

    let err2 = lower_modules_parallel(&slip2_sources, &options, &NullTelemetrySink)
        .expect_err("reintroduced HVal->Int slip must fail kore.k compile")
        .to_string();
    assert!(
        err2.contains("kore-float.k:")
            && err2.contains("`HVal`")
            && err2.contains("`Int`")
            && (err2.contains("fAboveRange") || err2.contains("fR2fAt")),
        "slip2 compile error must name the mistyped rule and sorts: {err2}"
    );
}
