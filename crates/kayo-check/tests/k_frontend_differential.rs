#![forbid(unsafe_code)]
//! Differential gate between [`RustKFrontend`] and the self-hosted k-in-kayo syntax lowering
//! (`semantics/k-in-kayo/k-syntax-to-kore.kayo`).
//!
//! The outer K parse of every `semantics/kore/cases/*/def.k` definition is handed to k-in-kayo
//! as structured productions.
//! k-in-kayo derives each symbol's label, KORE name, signature, and symbol attributes,
//! and every declaration it emits must equal the declaration the Rust frontend lowers.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use kayo_check::{KCompileRequest, KFrontend, KSourceSet, RustKFrontend};
use kayo_k_frontend::{
    OuterAttribute, OuterModule, OuterSentence, SyntaxBody, SyntaxItem, SyntaxProduction,
    parse_outer_file,
};
use kayo_kore::{Definition, Pattern, Sentence, Sort, parse_definition};
use kayo_lang_eval::lang::core_eval::{EvalOutcome, Val, eval_program_all_tests};
use kayo_lang_eval::lang::elaborate_spec;
use kayo_telemetry::NullTelemetrySink;
use rayon::prelude::*;

const PROJECTED_ATTRIBUTES: [&str; 7] = [
    "constructor",
    "functional",
    "injective",
    "function",
    "total",
    "hook",
    "symbol'Kywd'",
];

const IN_SCOPE_ATTRIBUTES: [&str; 18] = [
    "function",
    "total",
    "functional",
    "hook",
    "klabel",
    "symbol",
    "prec",
    "left",
    "right",
    "non-assoc",
    "format",
    "color",
    "colors",
    "avoid",
    "prefer",
    "group",
    "private",
    "public",
];

const ANCHOR_CASE: &str = "c01-fn-prio";
const ANCHOR_SYMBOL: &str =
    "Lblout'LParUndsCommUndsCommUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Int'Unds'Int'Unds'Int";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_kayo(relative: &str) -> String {
    let path = repo_root().join(relative);
    fs::read_to_string(&path).unwrap_or_else(|err| panic!("read {}: {err}", path.display()))
}

fn eval_to_string(program: &str) -> String {
    let core = elaborate_spec(program).expect("k-in-kayo program elaborates");
    let results = eval_program_all_tests(&core);
    let (_, outcome) = results
        .last()
        .expect("k-in-kayo program contains an appended test");
    let EvalOutcome::Finished(Val::Str(text)) = outcome else {
        panic!("k-in-kayo program did not finish with a string: {outcome:?}");
    };
    String::clone(text)
}

#[derive(Debug, PartialEq, Eq)]
struct SymbolShape {
    hooked: bool,
    arg_sorts: Vec<String>,
    result_sort: String,
    attributes: Vec<String>,
}

fn render_sort(sort: &Sort) -> String {
    match sort {
        Sort::Variable(name) => name.as_str().to_owned(),
        Sort::Actual { name, args } => {
            let args: Vec<String> = args.iter().map(render_sort).collect();
            format!("{}{{{}}}", name.as_str(), args.join(","))
        }
    }
}

fn render_attribute(attr: &Pattern) -> Option<String> {
    let Pattern::Application { symbol, args, .. } = attr else {
        return None;
    };
    let key = symbol.as_str();
    if !PROJECTED_ATTRIBUTES.contains(&key) {
        return None;
    }
    Some(match &**args {
        [] => key.to_owned(),
        [Pattern::StringLiteral(value)] => format!("{key}({value})"),
        other => format!("{key}({other:?})"),
    })
}

fn symbol_shape(sentence: &Sentence) -> Option<(String, SymbolShape)> {
    let (symbol, sort_vars, arg_sorts, result_sort, attributes, hooked) = match sentence {
        Sentence::SymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => (symbol, sort_vars, arg_sorts, result_sort, attributes, false),
        Sentence::HookedSymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => (symbol, sort_vars, arg_sorts, result_sort, attributes, true),
        _ => return None,
    };
    if !sort_vars.is_empty() {
        return None;
    }
    let mut attributes: Vec<String> = attributes.iter().filter_map(render_attribute).collect();
    attributes.sort();
    Some((
        symbol.as_str().to_owned(),
        SymbolShape {
            hooked,
            arg_sorts: arg_sorts.iter().map(render_sort).collect(),
            result_sort: render_sort(result_sort),
            attributes,
        },
    ))
}

fn rust_symbol_shapes(def: &Definition) -> BTreeMap<String, SymbolShape> {
    let mut shapes = BTreeMap::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            if let Some((name, shape)) = symbol_shape(sentence) {
                shapes.entry(name).or_insert(shape);
            }
        }
    }
    shapes
}

fn is_plain_text(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .all(|b| (0x20..0x7f).contains(&b) && b != b'"' && b != b'\\')
}

fn in_scope(prod: &SyntaxProduction) -> bool {
    let items_ok = prod.items.iter().all(|item| match item {
        SyntaxItem::Terminal(text) => is_plain_text(text),
        SyntaxItem::NonTerminal { sort, .. } => {
            sort.params.is_empty() && is_plain_text(&sort.name) && !sort.name.starts_with('#')
        }
        SyntaxItem::Regex(_) | SyntaxItem::UserList { .. } => false,
    });
    let attrs_ok = prod.attributes.iter().all(|attr| {
        IN_SCOPE_ATTRIBUTES.contains(&attr.key.as_str())
            && attr.value.as_deref().is_none_or(is_plain_text)
    });
    !prod.items.is_empty() && items_ok && attrs_ok
}

fn kayo_item(item: &SyntaxItem) -> String {
    match item {
        SyntaxItem::Terminal(text) => format!("KItem::Terminal(\"{text}\")"),
        SyntaxItem::NonTerminal { sort, .. } => format!("KItem::NonTerminal(\"{}\")", sort.name),
        SyntaxItem::Regex(_) | SyntaxItem::UserList { .. } => {
            unreachable!("regex and list items are filtered by in_scope")
        }
    }
}

fn kayo_attr(attr: &OuterAttribute) -> String {
    let value = attr
        .value
        .as_deref()
        .map_or_else(|| "Option::None".to_owned(), |v| format!("Option::Some(\"{v}\")"));
    format!("new KAttr {{ key: \"{}\", value: {value} }}", attr.key)
}

fn kayo_production(module: &str, sort: &str, prod: &SyntaxProduction) -> String {
    let items: Vec<String> = prod.items.iter().map(kayo_item).collect();
    let attrs: Vec<String> = prod.attributes.iter().map(kayo_attr).collect();
    format!(
        "new KProduction {{ module_name: \"{module}\", sort: \"{sort}\", items: [{}], attrs: [{}] }}",
        items.join(", "),
        attrs.join(", ")
    )
}

fn module_productions(module: &OuterModule, out: &mut Vec<String>) {
    if !is_plain_text(&module.name) {
        return;
    }
    for sentence in &module.sentences {
        let OuterSentence::Syntax(decl) = sentence else {
            continue;
        };
        let SyntaxBody::Productions(blocks) = &decl.body else {
            continue;
        };
        if !decl.params.is_empty()
            || !decl.sort.params.is_empty()
            || !is_plain_text(&decl.sort.name)
            || decl.sort.name.starts_with('#')
        {
            continue;
        }
        for prod in blocks.iter().flat_map(|block| &block.productions) {
            if in_scope(prod) {
                out.push(kayo_production(&module.name, &decl.sort.name, prod));
            }
        }
    }
}

struct Case {
    name: String,
    dir: PathBuf,
    main_module: String,
    productions: Vec<String>,
}

fn load_cases() -> Vec<Case> {
    let cases_dir = repo_root().join("semantics/kore/cases");
    let mut dirs: Vec<PathBuf> = fs::read_dir(&cases_dir)
        .unwrap_or_else(|err| panic!("read {}: {err}", cases_dir.display()))
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.join("def.k").is_file())
        .collect();
    dirs.sort();
    dirs.into_iter()
        .map(|dir| {
            let text = fs::read_to_string(dir.join("def.k")).expect("read def.k");
            let outer = parse_outer_file(&text)
                .unwrap_or_else(|err| panic!("outer parse of {}: {err}", dir.display()));
            let main_module = outer
                .modules
                .last()
                .map(|module| module.name.clone())
                .expect("def.k declares a module");
            let mut productions = Vec::new();
            for module in &outer.modules {
                module_productions(module, &mut productions);
            }
            Case {
                name: dir
                    .file_name()
                    .and_then(|name| name.to_str())
                    .expect("UTF-8 case directory")
                    .to_owned(),
                dir,
                main_module,
                productions,
            }
        })
        .collect()
}

fn compile_case(case: &Case) -> Option<BTreeMap<String, SymbolShape>> {
    let request = KCompileRequest {
        sources: KSourceSet::Disk,
        main_file: case.dir.join("def.k"),
        main_module: case.main_module.clone(),
        syntax_module: None,
        include_dirs: vec![case.dir.clone()],
        emit_standard_kore: false,
    };
    let workspace = RustKFrontend.compile(&request, &NullTelemetrySink).ok()?;
    Some(rust_symbol_shapes(workspace.definition()))
}

fn kin_kayo_program(cases: &[Case]) -> String {
    let mut program = read_kayo("semantics/k-in-kayo/k-syntax-to-kore.kayo");
    program.push_str("\ntest k_frontend_differential_cases {\n");
    let mut modules = vec!["\"[]\\n\"".to_owned()];
    for (idx, case) in cases.iter().enumerate() {
        writeln!(
            program,
            "    let case{idx}: List<KProduction> = [{}];",
            case.productions.join(", ")
        )
        .expect("write to String");
        modules.push(format!("emit_kore_module(\"KINKAYO{idx}\", case{idx})"));
    }
    writeln!(program, "    {}\n}}", modules.join(" ++ ")).expect("write to String");
    program
}

fn kin_kayo_symbol_shapes(kore: &str) -> Vec<BTreeMap<String, Vec<SymbolShape>>> {
    let def = parse_definition(kore)
        .unwrap_or_else(|err| panic!("k-in-kayo emitted unparsable KORE: {err}\n{kore}"));
    def.modules
        .iter()
        .map(|module| {
            let mut shapes: BTreeMap<String, Vec<SymbolShape>> = BTreeMap::new();
            for sentence in &module.sentences {
                if let Some((name, shape)) = symbol_shape(sentence) {
                    shapes.entry(name).or_default().push(shape);
                }
            }
            shapes
        })
        .collect()
}

#[derive(Default)]
struct Tally {
    compiled_cases: usize,
    compared_symbols: usize,
    anchor_seen: bool,
    mismatches: Vec<String>,
}

fn compare_case(
    case: &Case,
    rust: &BTreeMap<String, SymbolShape>,
    kin: &BTreeMap<String, Vec<SymbolShape>>,
    tally: &mut Tally,
) {
    tally.compiled_cases += 1;
    for (name, shapes) in kin {
        let [shape] = shapes.as_slice() else {
            continue;
        };
        match rust.get(name) {
            None => tally.mismatches.push(format!(
                "{}: k-in-kayo emits `{name}`, the Rust frontend declares no such symbol",
                case.name
            )),
            Some(expected) if expected != shape => tally.mismatches.push(format!(
                "{}: `{name}` differs\n  rust:      {expected:?}\n  k-in-kayo: {shape:?}",
                case.name
            )),
            Some(_) => {
                tally.compared_symbols += 1;
                tally.anchor_seen |= case.name == ANCHOR_CASE && name == ANCHOR_SYMBOL;
            }
        }
    }
}

#[test]
fn k_in_kayo_syntax_lowering_matches_rust_frontend_on_case_definitions() {
    let cases = load_cases();
    assert!(
        cases.len() >= 50,
        "expected the semantics/kore case definitions, found {}",
        cases.len()
    );
    let rust_shapes: Vec<Option<BTreeMap<String, SymbolShape>>> =
        cases.par_iter().map(compile_case).collect();
    let kore = eval_to_string(&kin_kayo_program(&cases));
    let kin_shapes = kin_kayo_symbol_shapes(&kore);
    assert_eq!(
        kin_shapes.len(),
        cases.len(),
        "k-in-kayo must emit one KORE module per case"
    );

    let mut tally = Tally::default();
    for ((case, rust), kin) in cases.iter().zip(&rust_shapes).zip(&kin_shapes) {
        if let Some(rust) = rust {
            compare_case(case, rust, kin, &mut tally);
        }
    }

    assert!(
        tally.mismatches.is_empty(),
        "k-in-kayo vs Rust frontend symbol declaration mismatches ({}):\n{}",
        tally.mismatches.len(),
        tally.mismatches.join("\n")
    );
    assert!(
        tally.compiled_cases >= 10,
        "expected >= 10 case definitions compiled by the Rust frontend, got {}",
        tally.compiled_cases
    );
    assert!(
        tally.compared_symbols >= 30,
        "expected >= 30 symbol declarations compared, got {}",
        tally.compared_symbols
    );
    assert!(
        tally.anchor_seen,
        "`{ANCHOR_SYMBOL}` of `{ANCHOR_CASE}` must be compared"
    );
}

#[test]
fn k_in_kayo_emits_multi_digit_integer_literals() {
    let mut program = read_kayo("semantics/k-in-kayo/k-in-kayo.kayo");
    program.push_str(
        "\ntest multi_digit_literal {\n    emit_kore_term(KAst::Add(KAst::Lit(1234), KAst::Lit(56)))\n}\n",
    );
    assert_eq!(
        eval_to_string(&program),
        r#"Lbl'_Plus_'{}(\dv{SortInt{}}("1234"), \dv{SortInt{}}("56"))"#
    );
}
