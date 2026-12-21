//! F4/F5: trailing-separator grammar repeats and the decoded-but-unhandled variant check.
//!
//! * `trailing_sep_parse_acceptance` drives `{X ","?}*` / `{X ","?}+` through `CoreEval`,
//!   Native and Symbolic (and Lean when a toolchain is present): `[1,2,]` and `[]` parse,
//!   `[,]` and `[1,,]` do not, and a trailing separator never shows up in the list value.
//! * `trailing_sep_matches_hand_rolled_helper` checks that the language equals the old
//!   hand-written left-recursive helper on a fixed set of inputs.
//! * `trailing_sep_slr_and_lalr_agree` checks the Rust `SLR(1)` oracle on the new helpers.
//! * `stuck_optout` checks `check_variant_cover` plus the `unhandled-variant` /
//!   `stale-stuck-optout` refusals.

use std::path::PathBuf;

use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{CompareLeg, compare_cases, lean_toolchain_available};
use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_program};
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::grammar_lr::{build_lalr1_table, build_slr1_table};
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::variant_cover::check_variant_cover;

const GRAMMARS: &str = r#"
tokens ListToks {
    #[skip]
    Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}

enum Elem {
    N(Int),
}

enum Arr {
    A(List<Elem>),
}

grammar Trail0 : ListToks <-> Arr {
    Arr {
        "[" xs:{Elem ","?}* "]" <-> Arr::A(xs);
    }

    Elem {
        Num(n) <-> Elem::N(n);
    }
}

grammar Trail1 : ListToks <-> Arr {
    Arr {
        "[" xs:{Elem ","?}+ "]" <-> Arr::A(xs);
    }

    Elem {
        Num(n) <-> Elem::N(n);
    }
}

enum HSeq {
    One(Elem),
    More(HSeq, Elem),
}

enum HArr {
    Empty,
    Items(HSeq),
}

grammar Hand0 : ListToks <-> HArr {
    HArr {
        "[" "]" <-> HArr::Empty;
        "[" s:HSeq "]" <-> HArr::Items(s);
        "[" s:HSeq "," "]" <-> HArr::Items(s);
    }

    HSeq {
        e:Elem <-> HSeq::One(e);
        s:HSeq "," e:Elem <-> HSeq::More(s, e);
    }

    Elem {
        Num(n) <-> Elem::N(n);
    }
}

fn len0(src: Str) -> Option<U64> {
    match Trail0_parse_str(src) {
        Option::Some(Arr::A(xs)) => Option::Some(List::len(xs)),
        Option::None => Option::None,
    }
}

fn len1(src: Str) -> Option<U64> {
    match Trail1_parse_str(src) {
        Option::Some(Arr::A(xs)) => Option::Some(List::len(xs)),
        Option::None => Option::None,
    }
}

fn ok0(src: Str) -> Bool {
    match Trail0_parse_str(src) {
        Option::Some(_) => true,
        Option::None => false,
    }
}

fn hand(src: Str) -> Bool {
    match Hand0_parse_str(src) {
        Option::Some(_) => true,
        Option::None => false,
    }
}
"#;

fn elaborate(src: &str) -> CoreProgram {
    let prog = parse_program(src).unwrap_or_else(|e| panic!("parse: {e}"));
    check_and_elaborate(&prog).unwrap_or_else(|e| panic!("check: {e}"))
}

fn legs() -> Vec<CompareLeg> {
    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    legs.extend(lean_toolchain_available().then_some(CompareLeg::Lean));
    legs
}

fn case(name: &str, src: String) -> (String, PathBuf, String) {
    (name.to_owned(), PathBuf::from(format!("{name}.kayo")), src)
}

fn assert_all_legs_agree(cases: &[(String, PathBuf, String)]) {
    let report = compare_cases(cases, &legs());
    assert!(report.is_consistent(), "{}", report.render_text());
    for leg in ["core-eval", "native", "symbolic"] {
        let counts = &report.summaries[leg];
        assert_eq!(counts.runtime_agree, cases.len(), "leg {leg}: {}", report.render_text());
        assert_eq!(
            (counts.incomplete, counts.disagree, counts.error),
            (0, 0, 0),
            "leg {leg}: {}",
            report.render_text()
        );
    }
    if let Some(lean) = report.summaries.get("lean") {
        assert_eq!(lean.disagree, 0, "{}", report.render_text());
    }
}

/// `(input, Trail0 length, Trail1 length)`; `-1` = rejected.
const ACCEPT_ROWS: &[(&str, i64, i64)] = &[
    ("[]", 0, -1),
    ("[1]", 1, 1),
    ("[1,]", 1, 1),
    ("[1,2]", 2, 2),
    ("[1,2,]", 2, 2),
    ("[ 1 , 2 , 3 , ]", 3, 3),
    ("[,]", -1, -1),
    ("[1,,]", -1, -1),
    ("[1 2]", -1, -1),
    ("[,1]", -1, -1),
];

fn expect_len(n: i64) -> String {
    if n < 0 {
        "Option::None".to_owned()
    } else {
        format!("Option::Some({n})")
    }
}

#[test]
fn trailing_sep_parse_acceptance() {
    let mut cases = Vec::new();
    for (i, &(input, l0, l1)) in ACCEPT_ROWS.iter().enumerate() {
        let src = format!(
            "{GRAMMARS}\ntest row {{\n    (len0({input:?}) == {l0}) && (len1({input:?}) == {l1})\n}}\n",
            l0 = expect_len(l0),
            l1 = expect_len(l1),
        );
        assert_eq!(
            eval_program(&elaborate(&src)),
            EvalOutcome::Finished(Val::Bool(true)),
            "core-eval row {input:?}: expected Trail0={l0} Trail1={l1}"
        );
        cases.push(case(&format!("trailing_sep_{i}"), src));
    }
    assert_all_legs_agree(&cases);
}

#[test]
fn trailing_sep_matches_hand_rolled_helper() {
    let inputs = [
        "[]", "[1]", "[1,]", "[1,2]", "[1,2,]", "[1,2,3]", "[,]", "[1,,]", "[,1]", "[1 2]", "[",
        "]", "[1,2,,]", "[ 7 , ]",
    ];
    let checks: Vec<String> = inputs
        .iter()
        .map(|s| format!("(ok0({s:?}) == hand({s:?}))"))
        .collect();
    let src = format!("{GRAMMARS}\ntest equiv {{\n    {}\n}}\n", checks.join(" && "));
    assert_eq!(
        eval_program(&elaborate(&src)),
        EvalOutcome::Finished(Val::Bool(true)),
        "`{{Elem \",\"?}}*` must accept exactly the hand-rolled helper's language"
    );
    assert_all_legs_agree(&[case("trailing_sep_equiv", src)]);
}

#[test]
fn trailing_sep_slr_and_lalr_agree() {
    let core = elaborate(GRAMMARS);
    assert!(!core.grammars.is_empty(), "grammars must lower");
    for g in &core.grammars {
        let lalr = build_lalr1_table(g);
        let slr = build_slr1_table(g);
        assert!(
            lalr.conflicts.is_empty(),
            "{}: LALR conflicts {:?}",
            g.name,
            lalr.conflicts
        );
        assert_eq!(slr.state_count, lalr.state_count, "{}: same LR(0) core", g.name);
        assert!(slr.is_slr1(), "{}: SLR conflicts {:?}", g.name, slr.conflicts);
    }
}

const VM: &str = r"
enum Op { Inc, Dec, Nop, Halt }

fn decode(b: Int) -> Op {
    if b == 0 { Op::Inc } else { if b == 1 { Op::Dec } else { if b == 2 { Op::Nop } else { Op::Halt } } }
}

fn apply(op: Op, n: Int) -> Option<Int> {
    match op {
        Op::Inc => Option::Some(n + 1),
        Op::Dec => Option::Some(n - 1),
        _ => Option::None,
    }
}
";

const VM_MACHINE: &str = r"
machine Vm {
    tapes { prog: List<Op>, acc: Int }
    rule step {
        prog: [op, rest @ ..] => rest,
        acc: n => m,
    } where {
        let m = apply(op, n)?;
    }
}
";

fn check_err(src: &str) -> String {
    let prog = parse_program(src).unwrap_or_else(|e| panic!("parse: {e}"));
    match check_and_elaborate(&prog) {
        Ok(_) => panic!("expected a refusal for:\n{src}"),
        Err(e) => e.to_string(),
    }
}

#[test]
fn stuck_optout() {
    // Without any `#[stuck]` the pass only reports: Nop and Halt are decoded but stuck.
    let src = format!("{VM}{VM_MACHINE}");
    let prog = parse_program(&src).expect("parse");
    let core = check_and_elaborate(&prog).expect("no opt-out => advisory only");
    let mut unhandled: Vec<String> = check_variant_cover(&prog, &core)
        .into_iter()
        .filter(|f| f.code == "unhandled-variant")
        .map(|f| {
            assert_eq!(f.machine, "Vm");
            assert_eq!(f.enum_name, "Op");
            f.variant
        })
        .collect();
    unhandled.sort();
    assert_eq!(unhandled, ["Halt", "Nop"]);

    // Opting out of every stuck variant is accepted and leaves no finding.
    let both = format!(
        "{VM}#[stuck(Op::Halt, reason = \"halt\")]\n#[stuck(Op::Nop, reason = \"nop traps\")]\n{VM_MACHINE}"
    );
    let prog = parse_program(&both).expect("parse");
    let core = check_and_elaborate(&prog).expect("full opt-out elaborates");
    let findings = check_variant_cover(&prog, &core);
    assert!(findings.is_empty(), "{findings:?}");

    // Opting into the check but leaving Nop uncovered refuses.
    let partial = format!("{VM}#[stuck(Op::Halt, reason = \"halt\")]\n{VM_MACHINE}");
    let err = check_err(&partial);
    assert!(err.contains("unhandled-variant"), "{err}");
    assert!(err.contains("Nop"), "{err}");

    // Opting out of a variant the rule actually handles is stale.
    let stale = format!(
        "{VM}#[stuck(Op::Halt, reason = \"halt\")]\n#[stuck(Op::Nop, reason = \"nop\")]\n\
         #[stuck(Op::Inc, reason = \"wrong\")]\n{VM_MACHINE}"
    );
    let err = check_err(&stale);
    assert!(err.contains("stale-stuck-optout"), "{err}");
    assert!(err.contains("Inc"), "{err}");

    // The machine still runs: Inc, Dec, then stuck on Halt.
    let run = format!(
        "{both}\ntest run {{\n    let tr = Vm::run({{ prog: [decode(0), decode(0), decode(1), decode(3)], acc: 0 }});\n    \
         tr.last.tapes.acc == 1\n}}\n"
    );
    assert_eq!(
        eval_program(&elaborate(&run)),
        EvalOutcome::Finished(Val::Bool(true))
    );
}

#[test]
fn stuck_optout_counts_grammar_decoders() {
    // Only the grammar production decodes `Op::Halt`; its opt-out suppresses a real finding.
    let src = r#"
enum Op { Inc, Halt }
grammar OpG : Str <-> Op { "inc" <-> Op::Inc; "halt" <-> Op::Halt; }
#[stuck(Op::Halt, reason = "halt")]
machine Vm {
    tapes { prog: List<Op>, acc: Int }
    rule step {
        prog: [Op::Inc, rest @ ..] => rest,
        acc: n => n + 1,
    }
}
"#;
    let prog = parse_program(src).expect("parse");
    let core = check_and_elaborate(&prog)
        .unwrap_or_else(|e| panic!("grammar-decoded opt-out must not be stale: {e}"));
    let findings = check_variant_cover(&prog, &core);
    assert!(findings.is_empty(), "{findings:?}");
}

#[test]
fn variant_handled_at_another_position_is_not_unhandled() {
    let src = r"
enum Op { A, B }
enum Wrapper { First(Op), Second(Op) }
fn op(b: Bool) -> Op { if b { Op::A } else { Op::B } }
fn wrap(b: Bool, o: Op) -> Wrapper { if b { Wrapper::First(o) } else { Wrapper::Second(o) } }
machine Seq {
    tapes { prog: List<Op>, acc: Int }
    rule one { prog: [Op::A], acc: n => n + 1, }
    rule two { prog: [_, Op::B], acc: n => n + 2, }
}
machine Wrap {
    tapes { w: Wrapper, acc: Int }
    rule first { w: Wrapper::First(Op::A), acc: n => n + 1, }
    rule second { w: Wrapper::Second(Op::B), acc: n => n + 2, }
}
";
    let prog = parse_program(src).expect("parse");
    let core = check_and_elaborate(&prog).unwrap_or_else(|e| panic!("check: {e}"));
    let unhandled: Vec<_> = check_variant_cover(&prog, &core)
        .into_iter()
        .filter(|f| f.code == "unhandled-variant")
        .collect();
    assert!(unhandled.is_empty(), "{unhandled:?}");
}
