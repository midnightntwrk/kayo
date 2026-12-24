//! KORE differential oracles: `kayo-kore` against the `kore-in-kayo` specification.
//!
//! The specification supplies a second parser (the declared grammar `Kore`) and the rulings.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use kayo_dsl::lang::{
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage},
    core_ir::CoreProgram,
    project::load_project,
};
use kayo_dsl::lang::val::CtorVal;
use kayo_hooks::{HookError, mint::MAX_MINT_WIDTH, mint::MIntValue};
use kayo_kore::{
    Attributes, Definition, Identifier, KoreError, Module, Pattern, Sentence, Sort, Variable,
    digest_definition, digest_pattern, digest_pattern_alpha_invariant, parse_definition,
    parse_pattern, string::unquote_strict, validate_definition,
};

#[path = "../../../kayo-kore-corpus/src/transforms.rs"]
#[expect(
    dead_code,
    reason = "the oracle uses part of the transform API, and a core crate must not depend on the corpus crate"
)]
mod transforms;

use transforms::{
    KoreRuling, KoreTransform, PairRuling, TransformViolation, all_kore_transforms,
    apply_kore_transform_pair_text, check_pair_digests, check_pair_rulings,
    digest_sentence_modulo_variable_names,
};

const MODULE: &str = "M";

fn spec_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore-in-kayo")
}

fn call(program: &CoreProgram, function: &str, source: &str) -> Val {
    let args = vec![Val::str(source)];
    match eval_fn_with_coverage(program, function, args, &BTreeMap::new()).0 {
        EvalOutcome::Finished(value) => value,
        other => panic!("{function}: {other:?} on\n{source}"),
    }
}

fn evaluator() -> &'static CoreProgram {
    static SPEC: OnceLock<CoreProgram> = OnceLock::new();
    SPEC.get_or_init(|| {
        load_project(&spec_dir().join("spec/kayo.toml"))
            .expect("load kore-in-kayo")
            .core
    })
}

fn rule(definition: &str, start: &str) -> Result<KoreRuling, KoreError> {
    let request = format!("#run {MODULE} #default () {{\n{start}\n}}\n{definition}");
    match call(evaluator(), "eval_kore_source", &request) {
        Val::Ok(end) => KoreRuling::from_end(Ok(text(&end))),
        Val::Err(code) => KoreRuling::from_end(Err(text(&code))),
        other => panic!("eval_kore_source returned {other:?}"),
    }
}

fn finals(patterns: &[&str]) -> KoreRuling {
    KoreRuling::Finals(
        patterns
            .iter()
            .map(|p| parse_pattern(p).expect("final pattern"))
            .collect(),
    )
}

fn refused(ticket: &str, name: &str) -> KoreRuling {
    KoreRuling::Refused(format!("kk:{ticket}-{name}"))
}

fn assert_rules(definition: &str, start: &str, expected: &KoreRuling) {
    let actual = rule(definition, start).expect("ruling");
    assert!(
        actual.agrees_with(expected),
        "expected {expected:?}, got {actual:?} on {start} in\n{definition}"
    );
}

fn text(value: &Val) -> &str {
    match value {
        Val::Str(text) => text,
        other => panic!("expected Str, got {other:?}"),
    }
}

fn list(value: &Val) -> &[Val] {
    match value {
        Val::List(items) => items,
        other => panic!("expected List, got {other:?}"),
    }
}

fn node(value: &Val) -> (&str, &[Val]) {
    match value {
        Val::Ctor(cv) => {
            let CtorVal { variant, args, .. } = &**cv;
            (variant, args)
        }
        other => panic!("expected an enum value, got {other:?}"),
    }
}

fn literal(value: &Val) -> Result<String, KoreError> {
    unquote_strict(text(value), 0)
}

fn names(value: &Val) -> Box<[Identifier]> {
    list(value).iter().map(|n| Identifier::new(text(n))).collect()
}

fn sort(value: &Val) -> Sort {
    match node(value) {
        ("Var", [name]) => Sort::variable(text(name)),
        ("App", [name, args]) => Sort::actual(text(name), sorts(args)),
        other => panic!("unknown sort {other:?}"),
    }
}

fn sorts(value: &Val) -> Box<[Sort]> {
    list(value).iter().map(sort).collect()
}

fn variable(value: &Val) -> Variable {
    match node(value) {
        ("ElemVar", [name, s]) => Variable::element(text(name), sort(s)),
        ("SetVar", [name, s]) => Variable::set(text(name), sort(s)),
        other => panic!("unknown variable {other:?}"),
    }
}

fn patterns(value: &Val) -> Result<Box<[Pattern]>, KoreError> {
    list(value).iter().map(pattern).collect()
}

struct Application {
    symbol: Identifier,
    sort_args: Box<[Sort]>,
    args: Box<[Pattern]>,
}

fn application(value: &Val) -> Result<Application, KoreError> {
    let ("App", [symbol, sort_args, args]) = node(value) else {
        panic!("unknown application {value:?}");
    };
    Ok(Application {
        symbol: Identifier::new(text(symbol)),
        sort_args: sorts(sort_args),
        args: patterns(args)?,
    })
}

fn application_pattern(value: &Val) -> Result<Pattern, KoreError> {
    let Application {
        symbol,
        sort_args,
        args,
    } = application(value)?;
    Ok(Pattern::Application {
        symbol,
        sort_args,
        args,
    })
}

#[expect(clippy::too_many_lines, reason = "one arm per KORE pattern constructor")]
fn pattern(value: &Val) -> Result<Pattern, KoreError> {
    let boxed = |v: &Val| pattern(v).map(Box::new);
    Ok(match node(value) {
        ("ElemVar", [x]) => {
            let Variable { name, sort, .. } = variable(x);
            Pattern::ElementVariable { name, sort }
        }
        ("SetVar", [x]) => {
            let Variable { name, sort, .. } = variable(x);
            Pattern::SetVariable { name, sort }
        }
        ("App", [app]) => application_pattern(app)?,
        ("StrLit", [raw]) => Pattern::StringLiteral(literal(raw)?),
        ("Dv", [s, raw]) => Pattern::DomainValue {
            sort: sort(s),
            value: literal(raw)?,
        },
        ("Top", [s]) => Pattern::Top { sort: sort(s) },
        ("Bottom", [s]) => Pattern::Bottom { sort: sort(s) },
        ("Not", [s, p]) => Pattern::Not {
            sort: sort(s),
            arg: boxed(p)?,
        },
        ("Next", [s, p]) => Pattern::Next {
            sort: sort(s),
            arg: boxed(p)?,
        },
        ("And", [s, ps]) => Pattern::And {
            sort: sort(s),
            args: patterns(ps)?,
        },
        ("Or", [s, ps]) => Pattern::Or {
            sort: sort(s),
            args: patterns(ps)?,
        },
        ("Implies", [s, p, q]) => Pattern::Implies {
            sort: sort(s),
            left: boxed(p)?,
            right: boxed(q)?,
        },
        ("Iff", [s, p, q]) => Pattern::Iff {
            sort: sort(s),
            left: boxed(p)?,
            right: boxed(q)?,
        },
        ("Rewrites", [s, p, q]) => Pattern::Rewrites {
            sort: sort(s),
            left: boxed(p)?,
            right: boxed(q)?,
        },
        ("Exists", [s, x, p]) => Pattern::Exists {
            sort: sort(s),
            variable: Box::new(variable(x)),
            body: boxed(p)?,
        },
        ("Forall", [s, x, p]) => Pattern::Forall {
            sort: sort(s),
            variable: Box::new(variable(x)),
            body: boxed(p)?,
        },
        ("Mu", [x, p]) => Pattern::Mu {
            variable: Box::new(variable(x)),
            body: boxed(p)?,
        },
        ("Nu", [x, p]) => Pattern::Nu {
            variable: Box::new(variable(x)),
            body: boxed(p)?,
        },
        ("Ceil", [a, r, p]) => Pattern::Ceil {
            operand_sort: Box::new(sort(a)),
            result_sort: sort(r),
            arg: boxed(p)?,
        },
        ("Floor", [a, r, p]) => Pattern::Floor {
            operand_sort: Box::new(sort(a)),
            result_sort: sort(r),
            arg: boxed(p)?,
        },
        ("Equals", [a, r, p, q]) => Pattern::Equals {
            operand_sort: Box::new(sort(a)),
            result_sort: sort(r),
            left: boxed(p)?,
            right: boxed(q)?,
        },
        ("In", [a, r, p, q]) => Pattern::In {
            operand_sort: Box::new(sort(a)),
            result_sort: sort(r),
            left: boxed(p)?,
            right: boxed(q)?,
        },
        ("LeftAssoc", [app]) => {
            let Application {
                symbol,
                sort_args,
                args,
            } = application(app)?;
            Pattern::LeftAssoc {
                symbol,
                sort_args,
                args,
            }
        }
        ("RightAssoc", [app]) => {
            let Application {
                symbol,
                sort_args,
                args,
            } = application(app)?;
            Pattern::RightAssoc {
                symbol,
                sort_args,
                args,
            }
        }
        other => panic!("unknown pattern {other:?}"),
    })
}

fn attributes(value: &Val) -> Result<Attributes, KoreError> {
    list(value)
        .iter()
        .map(application_pattern)
        .collect::<Result<_, _>>()
        .map(Attributes)
}

fn head(value: &Val) -> (Identifier, Box<[Identifier]>) {
    match node(value) {
        ("Head", [name, vars]) => (Identifier::new(text(name)), names(vars)),
        other => panic!("unknown head {other:?}"),
    }
}

fn sentence(value: &Val) -> Result<Sentence, KoreError> {
    Ok(match node(value) {
        ("Import", [module, attrs]) => Sentence::Import {
            module: Identifier::new(text(module)),
            attributes: attributes(attrs)?,
        },
        ("SortDecl", [name, vars, attrs]) => Sentence::SortDecl {
            name: Identifier::new(text(name)),
            sort_vars: names(vars),
            attributes: attributes(attrs)?,
        },
        ("HookedSortDecl", [name, vars, attrs]) => Sentence::HookedSortDecl {
            name: Identifier::new(text(name)),
            sort_vars: names(vars),
            attributes: attributes(attrs)?,
        },
        (kind @ ("SymbolDecl" | "HookedSymbolDecl"), [h, args, result, attrs]) => {
            let (symbol, sort_vars) = head(h);
            let (arg_sorts, result_sort) = (sorts(args), sort(result));
            let attributes = attributes(attrs)?;
            if kind == "SymbolDecl" {
                Sentence::SymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    attributes,
                }
            } else {
                Sentence::HookedSymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    attributes,
                }
            }
        }
        ("AliasDecl", [h, args, result, left, right, attrs]) => {
            let (alias, sort_vars) = head(h);
            Sentence::AliasDecl {
                alias,
                sort_vars,
                arg_sorts: sorts(args),
                result_sort: sort(result),
                left: Box::new(application_pattern(left)?),
                right: Box::new(pattern(right)?),
                attributes: attributes(attrs)?,
            }
        }
        ("Axiom", [vars, p, attrs]) => Sentence::Axiom {
            sort_vars: names(vars),
            pattern: Box::new(pattern(p)?),
            attributes: attributes(attrs)?,
        },
        ("Claim", [vars, p, attrs]) => Sentence::Claim {
            sort_vars: names(vars),
            pattern: Box::new(pattern(p)?),
            attributes: attributes(attrs)?,
        },
        other => panic!("unknown sentence {other:?}"),
    })
}

fn definition(attrs: &Val, modules: &Val) -> Result<Definition, KoreError> {
    let modules = list(modules)
        .iter()
        .map(|module| {
            let ("Module", [name, sentences, attrs]) = node(module) else {
                panic!("unknown module {module:?}");
            };
            Ok(Module {
                name: Identifier::new(text(name)),
                sentences: list(sentences)
                    .iter()
                    .map(sentence)
                    .collect::<Result<_, _>>()?,
                attributes: attributes(attrs)?,
            })
        })
        .collect::<Result<_, KoreError>>()?;
    Ok(Definition {
        attributes: attributes(attrs)?,
        modules,
    })
}

/// The grammar `Kore` alone, without the evaluator of the specification.
fn grammar() -> &'static CoreProgram {
    static GRAMMAR: OnceLock<CoreProgram> = OnceLock::new();
    GRAMMAR.get_or_init(|| {
        let temp = tempfile::tempdir().expect("tempdir");
        for file in ["ast.kayo", "syntax.kayo"] {
            fs::copy(spec_dir().join("spec").join(file), temp.path().join(file))
                .expect("copy grammar");
        }
        fs::write(
            temp.path().join("kayo.toml"),
            "[package]\nname = \"kore-grammar\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
        )
        .expect("write manifest");
        fs::write(
            temp.path().join("main.kayo"),
            "import syntax::{Kore};\nimport ast::{KoreDoc};\n\npub fn parse_doc(src: Str) -> Option<KoreDoc> {\n    Kore_parse_str(src)\n}\n",
        )
        .expect("write entry");
        load_project(&temp.path().join("kayo.toml"))
            .expect("load grammar")
            .core
    })
}

fn grammar_document(source: &str) -> Option<Val> {
    match call(grammar(), "parse_doc", source) {
        Val::Some(doc) => Some(*doc),
        Val::None => None,
        other => panic!("parse_doc returned {other:?}"),
    }
}

/// Parses a definition with the grammar.
/// The inner error is a literal that the grammar admits and strict decoding refuses.
fn grammar_definition(source: &str) -> Option<Result<Definition, KoreError>> {
    let doc = grammar_document(source)?;
    match node(&doc) {
        ("Def", [attrs, modules]) => Some(definition(attrs, modules)),
        _ => None,
    }
}

fn grammar_pattern(source: &str) -> Option<Result<Pattern, KoreError>> {
    let doc = grammar_document(&format!(
        "#run {MODULE} #default () {{\n{source}\n}}\n[] module {MODULE} endmodule []"
    ))?;
    match node(&doc) {
        ("Request", [_, _, _, start, _, _]) => Some(pattern(start)),
        other => panic!("expected a request, got {other:?}"),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Parity {
    BothAccept,
    BothReject,
    /// The grammar admits a raw character that `kayo-kore` leaves to the fallback parser.
    RawLiteral,
}

fn parity<T: PartialEq + std::fmt::Debug>(
    source: &str,
    fast: Result<T, KoreError>,
    general: Option<Result<T, KoreError>>,
) -> Result<Parity, String> {
    let has_raw = source
        .bytes()
        .any(|b| !(0x20..=0x7E).contains(&b) && !b.is_ascii_whitespace() && b != 0x0B)
        || source.contains('\t');
    match (fast, general) {
        (Ok(fast), Some(Ok(general))) if fast == general => Ok(Parity::BothAccept),
        (Err(_), None) => Ok(Parity::BothReject),
        (Err(_), Some(Err(_))) if has_raw => Ok(Parity::RawLiteral),
        (fast, general) => Err(format!(
            "parsers disagree on\n{source}\nfast path: {fast:?}\ngrammar: {general:?}"
        )),
    }
}

fn definition_parity(source: &str) -> Result<Parity, String> {
    parity(source, parse_definition(source), grammar_definition(source))
}

fn pattern_parity(source: &str) -> Result<Parity, String> {
    parity(source, parse_pattern(source), grammar_pattern(source))
}

const REWRITES: &str = r#"[]
module M
  sort S{} []
  symbol a{}() : S{} [constructor{}(), functional{}()]
  symbol b{}() : S{} [constructor{}(), functional{}()]
  symbol c{}() : S{} [constructor{}(), functional{}()]
  axiom{} \rewrites{S{}}(a{}(), b{}()) [priority{}("40")]
  axiom{} \rewrites{S{}}(a{}(), c{}()) [priority{}("40")]
  axiom{R} \exists{R}(V:S{}, \equals{S{}, R}(V:S{}, a{}())) [functional{}()]
  axiom{} \or{S{}}(a{}(), b{}(), c{}(), \bottom{S{}}()) [constructor{}()]
endmodule []
"#;

const EQUATIONS: &str = r"[]
module M
  sort S{} []
  symbol a{}() : S{} [constructor{}(), functional{}()]
  symbol s{}(S{}) : S{} [constructor{}(), functional{}()]
  symbol d{}(S{}) : S{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(d{}(s{}(X:S{})), \and{S{}}(d{}(X:S{}), \top{S{}}()))) []
  axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(d{}(a{}()), \and{S{}}(a{}(), \top{S{}}()))) []
endmodule []
";

const ILL_SORTED: &str = r"[]
module M
  sort S{} []
  sort T{} []
  symbol a{}() : S{} []
  symbol f{}(T{}) : S{} []
  axiom{} \equals{S{}, S{}}(f{}(a{}()), a{}()) []
endmodule []
";

const SHIFT: &str = r#"[]
module M
  hooked-sort W{N} [hook{}("MINT.MInt")]
  sort Sort8{} []
  hooked-symbol shl{}(W{Sort8{}}, W{Sort8{}}) : W{Sort8{}} [function{}(), hook{}("MINT.shl")]
endmodule []
"#;

/// Definition, start pattern and expected ruling of theories with distinct kinds of ends.
fn theories() -> Vec<(&'static str, &'static str, KoreRuling)> {
    vec![
        (REWRITES, "a{}()", finals(&["b{}()", "c{}()"])),
        (REWRITES, "b{}()", finals(&["b{}()"])),
        (EQUATIONS, "d{}(s{}(s{}(a{}())))", finals(&["a{}()"])),
        (
            SHIFT,
            r#"shl{}(\dv{W{Sort8{}}}("1p8"), \dv{W{Sort8{}}}("3p8"))"#,
            finals(&[r#"\dv{W{Sort8{}}}("8p8")"#]),
        ),
        (
            ILL_SORTED,
            "a{}()",
            refused("t412", "ill-sorted-application"),
        ),
    ]
}

/// Inserts `sentences` before the first `endmodule`, as text.
fn append_to_module(definition: &str, sentences: &str) -> String {
    let end = definition.find("endmodule").expect("endmodule");
    format!("{}{sentences}{}", &definition[..end], &definition[end..])
}

fn sentence_digests(definition: &str) -> Vec<kayo_kore::ContentDigest> {
    parse_definition(definition)
        .expect("parse")
        .modules
        .iter()
        .flat_map(|m| &m.sentences)
        .map(digest_sentence_modulo_variable_names)
        .collect()
}

#[test]
fn inert_sentences_preserve_rulings_and_sentence_digests() {
    let sort = "  sort SortZzrev{} []\n";
    let rewrite = "  sort SortZzrev{} []\n  symbol LblzzP{}() : SortZzrev{} []\n  symbol LblzzQ{}() : SortZzrev{} []\n  axiom{} \\rewrites{SortZzrev{}} (LblzzP{}(), LblzzQ{}()) []\n";
    for (source, start, expected) in theories() {
        assert_rules(source, start, &expected);
        let base = sentence_digests(source);
        for (inserted, count) in [(sort, 1), (rewrite, 4)] {
            let perturbed = append_to_module(source, inserted);
            assert_rules(&perturbed, start, &expected);
            let digests = sentence_digests(&perturbed);
            assert_eq!(digests.len(), base.len() + count);
            assert_eq!(digests[..base.len()], base);
        }
    }
}

#[test]
fn inert_attributes_preserve_rulings() {
    for (source, start, expected) in theories() {
        let perturbed = source
            .replacen("sort S{} []", "sort S{} [inert{}(\"x\")]", 1)
            .replace("endmodule []", "endmodule [inert{}()]");
        assert_ne!(perturbed, source);
        assert_rules(&perturbed, start, &expected);
        assert_ne!(
            digest_definition(&parse_definition(source).expect("parse")),
            digest_definition(&parse_definition(&perturbed).expect("parse")),
        );
    }
}

#[test]
fn whitespace_and_comments_preserve_rulings_and_definition_digests() {
    for (source, start, expected) in theories() {
        let base = digest_definition(&parse_definition(source).expect("parse"));
        for perturbed in [
            source.replace('\n', "\r\n\t\u{b}\u{c} "),
            source.replace('\n', " // sort S{} []\n"),
            source.replace("  ", " /* endmodule * / **/ "),
            source.replace(", ", ","),
        ] {
            let parsed = parse_definition(&perturbed).expect("parse");
            assert_eq!(digest_definition(&parsed), base, "{perturbed}");
            assert_eq!(definition_parity(&perturbed), Ok(Parity::BothAccept));
            assert_rules(&perturbed, start, &expected);
        }
    }
}

/// Checks every transform on one theory and returns the transforms with a compared ruling.
fn compared_transforms(source: &str, start: &str, expected: &KoreRuling) -> Vec<KoreTransform> {
    let mut compared = Vec::new();
    for &transform in all_kore_transforms() {
        for seed in [1, 2] {
            let Some(pair) = apply_kore_transform_pair_text(source, Some(start), transform, seed)
                .expect("transform input parses")
            else {
                continue;
            };
            if !matches!(expected, KoreRuling::Refused(_)) {
                check_pair_digests(source, &pair).unwrap_or_else(|e| panic!("{e}\n{pair:?}"));
            }
            let outcome = check_pair_rulings(source, start, &pair, rule)
                .unwrap_or_else(|e| panic!("{e}\n{}", pair.transformed_kore_text));
            match outcome {
                PairRuling::Same(ruling) => {
                    if pair.reference_kore_text.is_none() {
                        assert!(ruling.agrees_with(expected), "{transform}: {ruling:?}");
                    }
                    compared.push(transform);
                }
                PairRuling::Undecided { transformed, .. } => assert!(
                    source == EQUATIONS,
                    "`{transform}` leaves the evaluator undecided: {transformed:?}\n{}",
                    pair.transformed_kore_text
                ),
            }
        }
    }
    compared
}

#[test]
fn every_transform_preserves_rulings_in_the_specification() {
    let compared = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for (source, start, expected) in theories() {
            let compared = &compared;
            scope.spawn(move || {
                let transforms = compared_transforms(source, start, &expected);
                compared.lock().expect("lock").extend(transforms);
            });
        }
    });
    let compared = compared.into_inner().expect("lock");
    for transform in all_kore_transforms() {
        assert!(compared.contains(transform), "`{transform}` is never compared");
    }
}

#[test]
fn semantic_edit_is_reported_as_a_ruling_violation() {
    let mut pair =
        apply_kore_transform_pair_text(REWRITES, Some("a{}()"), KoreTransform::Reprint, 0)
            .expect("parse")
            .expect("source is not canonical");
    pair.transformed_kore_text = pair
        .transformed_kore_text
        .replacen(r#"priority{}("40")"#, r#"priority{}("41")"#, 1);
    assert!(matches!(
        check_pair_digests(REWRITES, &pair),
        Err(TransformViolation::Digest { .. })
    ));
    let Err(TransformViolation::Ruling { transformed, .. }) =
        check_pair_rulings(REWRITES, "a{}()", &pair, rule)
    else {
        panic!("a priority change must change the finals");
    };
    assert!(transformed.agrees_with(&finals(&["c{}()"])), "{transformed:?}");
}

/// Widths beyond `u32`, `u64` and `u128`.
const HUGE_WIDTHS: [&str; 5] = [
    "4294967296",
    "18446744073709551616",
    "999999999999999999999",
    "340282366920938463463374607431768211456",
    "00000000000000000000000000000999999999999999999999",
];

#[test]
fn machine_integer_literals_accept_or_refuse_boundary_widths() {
    for (literal, canonical) in [
        ("0p1", "0p1"),
        ("1p1", "1p1"),
        ("2p1", "0p1"),
        ("-1p1", "1p1"),
        ("1p64", "1p64"),
        ("18446744073709551616p64", "0p64"),
        ("-1p64", "18446744073709551615p64"),
        ("1p256", "1p256"),
        ("340282366920938463463374607431768211456p128", "0p128"),
        ("1p008", "1p8"),
    ] {
        let value = MIntValue::parse_literal(literal).unwrap_or_else(|e| panic!("{literal}: {e}"));
        assert_eq!(value.format_canonical(), canonical, "{literal}");
        assert!(value.width() <= MAX_MINT_WIDTH);
    }
    for literal in ["0p0", "1p0", "0p", "p8", "p", "", "1", "1p-1", "1p 8", "1p8p"] {
        assert!(
            matches!(MIntValue::parse_literal(literal), Err(HookError::DomainError(_))),
            "{literal}: {:?}",
            MIntValue::parse_literal(literal)
        );
    }
    for width in HUGE_WIDTHS {
        for value in ["0", "1", "-1", "999999999999999999999999999999999999999999"] {
            let literal = format!("{value}p{width}");
            assert!(MIntValue::parse_literal(&literal).is_err(), "{literal}");
        }
    }
    assert!(matches!(
        MIntValue::parse_literal(&format!("1p{}", MAX_MINT_WIDTH + 1)),
        Err(HookError::ResultTooLarge { .. })
    ));
}

fn shift_at_width(width: &str) -> (String, String) {
    let source = SHIFT.replace("Sort8", &format!("Sort{width}"));
    let word = |value: u8| format!("\\dv{{W{{Sort{width}{{}}}}}}(\"{value}p{width}\")");
    (source, format!("shl{{}}({}, {})", word(1), word(0)))
}

#[test]
fn machine_integer_widths_parse_as_text_and_rule_without_a_panic() {
    for width in ["1", "8", "64", "256"] {
        let (source, start) = shift_at_width(width);
        let word = format!("\\dv{{W{{Sort{width}{{}}}}}}(\"1p{width}\")");
        assert_eq!(definition_parity(&source), Ok(Parity::BothAccept));
        assert_eq!(pattern_parity(&start), Ok(Parity::BothAccept));
        assert_rules(&source, &start, &finals(&[&word]));
    }
    for width in ["0"].into_iter().chain(HUGE_WIDTHS) {
        let (source, start) = shift_at_width(width);
        let parsed = parse_definition(&source).expect("width is a name");
        validate_definition(&parsed).expect("width is a name");
        assert_eq!(definition_parity(&source), Ok(Parity::BothAccept));
        assert_eq!(pattern_parity(&start), Ok(Parity::BothAccept));
        let printed = parse_pattern(&start).expect("parse").to_kore_string();
        assert!(printed.contains(&format!("\"1p{width}\"")), "{printed}");
        let expected = if width == "0" {
            KoreRuling::Unsupported("mint-width".to_owned())
        } else {
            finals(&[&start])
        };
        assert_rules(&source, &start, &expected);
    }
}

/// Splits a `#run` document of the smoke corpus into its start pattern and definition.
fn split_request(source: &str) -> Option<(&str, &str)> {
    let (_, rest) = source.split_once(" {\n")?;
    rest.split_once("\n}\n")
}

#[test]
fn fast_path_and_grammar_agree_on_the_smoke_corpus() {
    let mut files: Vec<PathBuf> = fs::read_dir(spec_dir().join("corpus/smoke"))
        .expect("read corpus")
        .map(|entry| entry.expect("entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "kore"))
        .collect();
    files.sort();

    let mut counts = [0_usize; 3];
    let mut failures = Vec::new();
    let mut record = |path: &Path, result: Result<Parity, String>| match result {
        Ok(parity) => counts[parity as usize] += 1,
        Err(e) => failures.push(format!("{}: {e}", path.display())),
    };
    for path in &files {
        let source = fs::read_to_string(path).expect("read case");
        if source.starts_with("#run") {
            if let Some((start, definition)) = split_request(&source) {
                record(path, pattern_parity(start));
                record(path, definition_parity(definition));
            }
        } else {
            record(path, definition_parity(&source));
        }
    }
    assert!(
        failures.is_empty(),
        "{} disagreements:\n{}",
        failures.len(),
        failures.join("\n")
    );
    let [accepted, rejected, raw] = counts;
    assert!(accepted >= 800, "{accepted}");
    assert!(rejected >= 50, "{rejected}");
    assert!(raw >= 5, "{raw}");
}

#[test]
fn fast_path_and_grammar_agree_on_pattern_edges() {
    for source in [
        r"\and{S{}}()",
        r"\or{S{}}(a{}())",
        r"\left-assoc{}(f{}())",
        r"\right-assoc{}(\f{S}(X:S, @Y:S{}))",
        r"\mu{}(@X:S{}, @X:S{})",
        r#""\x41\u00e9\U0001f600\n""#,
        r#"\dv{S{}}("")"#,
        "f-'9{}()",
    ] {
        assert_eq!(pattern_parity(source), Ok(Parity::BothAccept), "{source}");
    }
    for source in [
        "",
        "a",
        "a{}",
        "a{}(,)",
        "a{}(b{}(),)",
        "9a{}()",
        "@a{}()",
        r"\left-assoc{}(X:S{})",
        r"\top{}()",
        r"\top{S{}}(a{}())",
        r"\not{S{}}()",
        r"\implies{S{}}(a{}())",
        r"\exists{S{}}(@X:S{}, a{}())",
        r"\mu{}(X:S{}, a{}())",
        r"\mu{S{}}(@X:S{}, @X:S{})",
        r"\dv{S{}}(a{}())",
        r#""\ud800""#,
        r#""\U00110000""#,
        r#""\q""#,
        r#""\x4""#,
        "a{}() b{}()",
    ] {
        assert_eq!(pattern_parity(source), Ok(Parity::BothReject), "{source}");
    }
    for source in ["\"\u{e9}\"", "\"\t\"", "\\dv{S{}}(\"\u{1f600}\")"] {
        assert_eq!(pattern_parity(source), Ok(Parity::RawLiteral), "{source}");
    }
}

/// The grammar reads a reserved name as a symbol where only an application may occur.
/// The specification refuses it one phase later, because no declaration can introduce the name.
#[test]
fn reserved_names_under_an_associative_chain_are_refused_on_both_paths() {
    for source in [
        r"\left-assoc{}(\or{S{}}(a{}()))",
        r"\right-assoc{}(\and{S{}}(a{}(), b{}()))",
        r"\left-assoc{}(\left-assoc{}(f{}(a{}())))",
    ] {
        assert!(parse_pattern(source).is_err(), "{source}");
        assert!(matches!(grammar_pattern(source), Some(Ok(_))), "{source}");
        let theory = append_to_module(REWRITES, &format!("  axiom{{}} {source} []\n"));
        assert_rules(&theory, "a{}()", &refused("t417", "undeclared-use"));
    }
}

#[test]
fn parity_reports_acceptance_and_structure_differences() {
    let parse = || parse_pattern("a{}()");
    let other = || parse_pattern("b{}()");
    let reject = || parse_pattern("a{}(");
    assert!(parity("", parse(), None).is_err());
    assert!(parity("", reject(), Some(parse())).is_err());
    assert!(parity("", parse(), Some(other())).is_err());
    assert!(parity("", reject(), Some(reject())).is_err());
    assert_eq!(parity("", parse(), Some(parse())), Ok(Parity::BothAccept));
}

#[test]
fn definition_digest_changes_on_every_semantic_edit() {
    let source = r#"[top{}()]
module A
  sort S{} []
endmodule []
module M
  import A []
  sort T{P} []
  hooked-sort I{} [hook{}("INT.Int")]
  symbol f{}(S{}, S{}) : S{} [function{}()]
  symbol a{}() : S{} []
  alias k{}(S{}) : S{} where k{}(X:S{}) := f{}(X:S{}, a{}()) []
  axiom{R} \forall{R}(X:S{}, \equals{S{}, R}(f{}(X:S{}, Y:S{}), \dv{S{}}("1"))) [priority{}("50")]
  claim{} \rewrites{S{}}(a{}(), \and{S{}}(a{}(), \top{S{}}())) []
endmodule []
"#;
    let edits = [
        ("[top{}()]", "[]"),
        ("module M", "module N"),
        ("import A []", "import A [x{}()]"),
        ("sort T{P}", "sort T2{P}"),
        ("sort T{P}", "sort T{}"),
        ("hooked-sort I{}", "sort I{}"),
        ("INT.Int", "INT.int"),
        ("symbol f{}(S{}, S{}) : S{}", "symbol f{}(S{}, S{}) : I{}"),
        ("symbol f{}(S{}, S{})", "symbol f{}(S{})"),
        ("symbol f{}(S{}, S{})", "symbol f{}(I{}, S{})"),
        ("[function{}()]", "[functional{}()]"),
        ("[function{}()]", "[function{}(), total{}()]"),
        (":= f{}(X:S{}, a{}())", ":= f{}(a{}(), X:S{})"),
        ("axiom{R}", "axiom{R, Q}"),
        (r"\forall{R}", r"\exists{R}"),
        (r"\forall{R}(X:S{}", r"\forall{R}(X:I{}"),
        (r"\forall{R}(X:S{}", r"\forall{R}(Y:S{}"),
        ("f{}(X:S{}, Y:S{})", "f{}(Y:S{}, X:S{})"),
        ("f{}(X:S{}, Y:S{})", "f{}(X:S{}, X:S{})"),
        (r#"\dv{S{}}("1")"#, r#"\dv{S{}}("01")"#),
        (r#"\dv{S{}}("1")"#, r#"\dv{I{}}("1")"#),
        (r#"priority{}("50")"#, r#"priority{}("51")"#),
        ("claim{}", "axiom{}"),
        (r"\rewrites{S{}}", r"\implies{S{}}"),
        (r"\and{S{}}(a{}(), \top{S{}}())", r"\and{S{}}(\top{S{}}(), a{}())"),
        (r"\and{S{}}(a{}(), \top{S{}}())", r"\or{S{}}(a{}(), \top{S{}}())"),
        (r"\top{S{}}()", r"\bottom{S{}}()"),
    ];
    let base = parse_definition(source).expect("parse");
    let mut seen = BTreeMap::from([(digest_definition(&base), "unedited")]);
    for (from, to) in edits {
        let edited = source.replacen(from, to, 1);
        assert_ne!(edited, source, "{from}");
        let parsed = parse_definition(&edited).expect("parse edit");
        let previous = seen.insert(digest_definition(&parsed), to);
        assert_eq!(previous, None, "`{from}` -> `{to}` keeps a digest");
    }
}

#[test]
fn alpha_digest_ignores_bound_names_only() {
    let alpha = |p: &str| digest_pattern_alpha_invariant(&parse_pattern(p).expect("parse"));
    let exact = |p: &str| digest_pattern(&parse_pattern(p).expect("parse"));
    let base = r"\exists{S{}}(X:S{}, \forall{S{}}(Y:S{}, f{}(X:S{}, Y:S{}, Z:S{})))";
    let renamed = r"\exists{S{}}(Y:S{}, \forall{S{}}(X:S{}, f{}(Y:S{}, X:S{}, Z:S{})))";
    assert_eq!(alpha(base), alpha(renamed));
    assert_ne!(exact(base), exact(renamed));
    assert_eq!(alpha(r"\mu{}(@A:S{}, @A:S{})"), alpha(r"\mu{}(@B:S{}, @B:S{})"));

    for different in [
        r"\exists{S{}}(X:S{}, \forall{S{}}(Y:S{}, f{}(Y:S{}, X:S{}, Z:S{})))",
        r"\exists{S{}}(X:S{}, \forall{S{}}(Y:S{}, f{}(X:S{}, Y:S{}, W:S{})))",
        r"\exists{S{}}(X:S{}, \forall{S{}}(X:S{}, f{}(X:S{}, X:S{}, Z:S{})))",
        r"\exists{S{}}(Z:S{}, \forall{S{}}(Y:S{}, f{}(Z:S{}, Y:S{}, Z:S{})))",
        r"\exists{S{}}(X:T{}, \forall{S{}}(Y:S{}, f{}(X:T{}, Y:S{}, Z:S{})))",
        r"\exists{S{}}(X:T{}, \forall{S{}}(Y:S{}, f{}(X:S{}, Y:S{}, Z:S{})))",
        r"\forall{S{}}(X:S{}, \exists{S{}}(Y:S{}, f{}(X:S{}, Y:S{}, Z:S{})))",
        r"\exists{S{}}(X:S{}, \forall{S{}}(Y:S{}, g{}(X:S{}, Y:S{}, Z:S{})))",
    ] {
        assert_ne!(alpha(base), alpha(different), "{different}");
    }
    assert_ne!(alpha(r"\mu{}(@A:S{}, @A:S{})"), alpha(r"\nu{}(@A:S{}, @A:S{})"));
}
