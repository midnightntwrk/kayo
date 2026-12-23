//! EF-10: rule-local `requires C else name? { … }` and `let p = e? else name? { … }`.
//!
//! * `else_truth_table` drives every §1.6 row (guard holds / guard fails / outer `None` / outer
//!   `Err` / refutable mismatch / nested-`?` `PropNone` stuck in both / `Refused`) through
//!   `CoreEval`, Native, Symbolic (and Lean when a toolchain is present).
//! * `else_twins_are_named_ordered_and_tagged` checks the lowered `[R, twin_0, …]` layout.
//! * `else_twins_belong_to_their_own_machine_under_a_shared_abi` checks that else twins stay with
//!   the machine that declares them: a second machine implementing the same `abi` without an else
//!   clause gets no twin, and spec-only rules (with their twins) never leak into it.
//! * `else_refusals` has one negative case per §1.4 refusal code.

use std::path::PathBuf;

use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{CompareLeg, compare_cases, lean_toolchain_available};
use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_program};
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::parser::parse_program;

const MACHINES: &str = r#"
fn half(x: Int) -> Option<Int> { if x % 2 == 0 { Option::Some(x / 2) } else { Option::None } }
fn parse(x: Int) -> Result<Int, Str> { if x >= 0 { Result::Ok(x) } else { Result::Err("neg") } }
fn split(x: Int) -> (Int, Int) { (x / 3, x % 3) }

machine Req {
    tapes { x: Int, tag: Int, done: Bool }
    rule step {
        x: v,
        tag: _ => 1,
        done: false => true,
    } where {
        requires half(v)? >= 0 else { tag => 2; done => true; };
    }
}

machine LetOpt {
    tapes { x: Int, tag: Int, done: Bool }
    rule take {
        x: v,
        tag: _ => h,
        done: false => true,
    } where {
        let h = half(half(v)?)? else { tag => 0 - 100; done => true; };
    }
}

machine LetRes {
    tapes { x: Int, tag: Int, done: Bool }
    rule take {
        x: v,
        tag: _ => r + 1,
        done: false => true,
    } where {
        let r = parse(v)? else { tag => 0 - 100; done => true; };
    }
}

machine LetLit {
    tapes { x: Int, tag: Int, done: Bool }
    rule take {
        x: v,
        tag: _ => 7,
        done: false => true,
    } where {
        let 3 = half(v)? else { tag => 0 - 100; done => true; };
    }
}

machine LetPat {
    tapes { x: Int, tag: Int, done: Bool }
    rule take {
        x: v,
        tag: _ => q,
        done: false => true,
    } where {
        let (q, 0) = split(v) else { tag => 0 - 100; done => true; };
    }
}

machine Two {
    tapes { x: Int, tag: Int, done: Bool }
    rule step {
        x: v,
        tag: _ => 1,
        done: false => true,
    } where {
        requires v > 0 else neg { tag => 2; done => true; };
        let w = v * 2;
        requires w < 20 else big { tag => 3 + w; done => true; };
    }
}

machine Div {
    tapes { x: Int, tag: Int, done: Bool }
    rule step {
        x: v,
        tag: _ => 1,
        done: false => true,
    } where {
        requires 10 / v > 0 else { tag => 2; done => true; };
    }
}

machine Gate {
    tapes { n: Int }
    states { Open, terminal Shut, terminal Broken }
    rule tick : Open -> Shut {
        n: x => x + 1,
    } where {
        requires x >= 0 else broke { n => 0 - 1; -> Broken; };
    }
}
"#;

/// One §1.6 row: name, machine, initial `x`, and the expected final `(tag, done)`.
/// `(0, false)` means no rule fired (`R` and all its twins were stuck).
const ROWS: &[(&str, &str, i64, i64, bool)] = &[
    // requires C else: C = Ok(true) -> R; Ok(false) -> twin; nested `?` PropNone -> both stuck.
    ("req_true", "Req", 4, 1, true),
    ("req_false", "Req", -4, 2, true),
    ("req_nested_none_stuck", "Req", 3, 0, false),
    // let p = e? else (Option): Some(v) -> R binds v; outer None -> twin; nested None -> stuck.
    ("let_opt_some", "LetOpt", 4, 1, true),
    ("let_opt_negative_some", "LetOpt", -4, -1, true),
    ("let_opt_outer_none", "LetOpt", 2, -100, true),
    ("let_opt_nested_none_stuck", "LetOpt", 3, 0, false),
    // let p = e? else (Result): Ok(v) -> R; Err(_) -> twin.
    ("let_res_ok", "LetRes", 5, 6, true),
    ("let_res_err", "LetRes", -3, -100, true),
    // Some(v) with v not matching a refutable p -> twin; None -> twin.
    ("let_lit_match", "LetLit", 6, 7, true),
    ("let_lit_mismatch", "LetLit", 8, -100, true),
    ("let_lit_none", "LetLit", 1, -100, true),
    // let p = e else with a refutable pattern and no `?`.
    ("let_pat_match", "LetPat", 9, 3, true),
    ("let_pat_mismatch", "LetPat", 10, -100, true),
    // Siblings: twin_1 shares the prefix (including `requires v > 0` and `let w`).
    ("two_r", "Two", 5, 1, true),
    ("two_neg", "Two", -1, 2, true),
    ("two_big", "Two", 20, 43, true),
];

fn lit(n: i64) -> String {
    if n < 0 {
        format!("0 - {}", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

fn row_src(machine: &str, x: i64, tag: i64, done: bool) -> String {
    format!(
        "{MACHINES}\ntest row {{\n    let tr = {machine}::run({{ x: {x}, tag: 0, done: false }});\n    \
         (tr.last.tapes.tag == {tag}) && (tr.last.tapes.done == {done})\n}}\n",
        x = lit(x),
        tag = lit(tag),
    )
}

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

#[test]
fn else_truth_table() {
    let mut cases = Vec::new();
    for &(name, machine, x, tag, done) in ROWS {
        let src = row_src(machine, x, tag, done);
        assert_eq!(
            eval_program(&elaborate(&src)),
            EvalOutcome::Finished(Val::Bool(true)),
            "core-eval row `{name}` ({machine} x={x}) expected tag={tag} done={done}"
        );
        cases.push(case(name, src));
    }
    // The typestate twin goes to its own (terminal) target.
    let gate = |n: i64, want: i64| {
        format!(
            "{MACHINES}\ntest row {{ let tr = Gate::run({{ n: {} }}); tr.last.tapes.n == {} }}\n",
            lit(n),
            lit(want)
        )
    };
    for (name, src) in [("gate_r", gate(3, 4)), ("gate_twin", gate(-5, -1))] {
        assert_eq!(
            eval_program(&elaborate(&src)),
            EvalOutcome::Finished(Val::Bool(true)),
            "core-eval row `{name}`"
        );
        cases.push(case(name, src));
    }
    assert_all_legs_agree(&cases);

    // Refused in C propagates out of the run; the twin is never reached.
    let refused = format!(
        "{MACHINES}\ntest row {{ let tr = Div::run({{ x: 0, tag: 0, done: false }}); tr.last.tapes.tag }}\n"
    );
    let outcome = eval_program(&elaborate(&refused));
    assert!(
        matches!(outcome, EvalOutcome::Refused(_)),
        "division by zero inside an else condition must refuse, got {outcome:?}"
    );
    let report = compare_cases(&[case("div_refused", refused)], &legs());
    assert!(report.is_consistent(), "{}", report.render_text());
}

#[test]
fn else_twins_are_named_ordered_and_tagged() {
    let core = elaborate(&format!("{MACHINES}\ntest t {{ 0 }}\n"));
    let rules = |m: &str| -> Vec<(String, Option<(String, u32)>)> {
        core.machines
            .iter()
            .find(|x| x.name == m)
            .unwrap_or_else(|| panic!("machine {m}"))
            .rules
            .iter()
            .map(|r| {
                (
                    r.name.clone(),
                    r.else_of.as_ref().map(|o| (o.rule.clone(), o.index)),
                )
            })
            .collect()
    };
    let own = |n: &str| (n.to_owned(), None);
    let twin = |n: &str, of: &str, k: u32| (n.to_owned(), Some((of.to_owned(), k)));
    assert_eq!(rules("Req"), vec![own("step"), twin("step__else0", "step", 0)]);
    assert_eq!(
        rules("Two"),
        vec![own("step"), twin("neg", "step", 0), twin("big", "step", 2)]
    );
    assert_eq!(rules("Gate"), vec![own("tick"), twin("broke", "tick", 0)]);
}

const SHARED_ABI_SRC: &str = r"
pub abi StepAbi {
}

machine Base : StepAbi {
    tapes { x: Int, tag: Int, done: Bool }
    rule step {
        x: v,
        tag: _ => 1,
        done: false => true,
    } where {
        requires v > 0 else { tag => 2; done => true; };
    }
    rule other {
        x: v,
        tag: _ => 5,
        done: false => true,
    } where {
        requires v > 100 else other_fail { tag => 6; done => true; };
    }
}

machine Plain : StepAbi {
    tapes { x: Int, tag: Int, done: Bool }
    rule step {
        x: v,
        tag: _ => 1,
        done: false => true,
    } where {
        requires v > 0;
    }
}

refinement PlainRefinesBase : Plain => Base {
}
";

#[test]
fn else_twins_belong_to_their_own_machine_under_a_shared_abi() {
    let src = format!(
        "{SHARED_ABI_SRC}\ntest t {{\n    let a = Base::run({{ x: 0 - 1, tag: 0, done: false }});\n    \
         let b = Plain::run({{ x: 0 - 1, tag: 0, done: false }});\n    \
         (a.last.tapes.tag == 2) && (b.last.tapes.tag == 0) && (b.last.tapes.done == false)\n}}\n"
    );
    let core = elaborate(&src);
    let names = |m: &str| -> Vec<String> {
        core.machines
            .iter()
            .find(|x| x.name == m)
            .unwrap_or_else(|| panic!("machine {m}"))
            .rules
            .iter()
            .map(|r| r.name.clone())
            .collect()
    };
    assert_eq!(names("Base"), vec!["step", "step__else0", "other", "other_fail"]);
    // Implementing the same `abi` shares no rules: `Plain::step` has no else clause, so it gets
    // no `step__else0` twin, and `Base`'s spec-only `other` / `other_fail` never reach `Plain`.
    assert_eq!(names("Plain"), vec!["step"]);
    // Base at x = -1: `step` is stuck and its twin (first enabled in order) fires with tag 2;
    // Plain has no twins, so x = -1 is stuck.
    assert_eq!(eval_program(&core), EvalOutcome::Finished(Val::Bool(true)));
    assert_all_legs_agree(&[case("shared-abi", src)]);
    // An `abi` rule is implemented by a callable rule, which never reaches an else twin.
    let callable = SHARED_ABI_SRC
        .replace("pub abi StepAbi {\n}", "pub abi StepAbi {\n    rule step();\n}")
        .replace("rule step {", "rule step() {");
    assert_eq!(
        refusal_code(&callable).as_deref(),
        Some("else-on-input-rule")
    );
    assert_eq!(
        refusal_code(&callable.replace(" else { tag => 2; done => true; }", "")),
        None
    );
}

fn refusal_code(src: &str) -> Option<String> {
    let err = match parse_program(src) {
        Err(e) => e,
        Ok(prog) => match check_and_elaborate(&prog) {
            Err(e) => e,
            Ok(_) => return None,
        },
    };
    err.refusal_code().map(str::to_owned)
}

/// Stateless machine `M` with tapes `n`, `fuel` and one autonomous rule `tick` whose `where`
/// block is `body`.
fn machine(body: &str) -> String {
    format!(
        "machine M {{\n    tapes {{ n: Int, fuel: Int }}\n    rule tick {{\n        n: x => x + 1,\n        \
         fuel: f => f - 1,\n    }} where {{\n        {body}\n    }}\n}}\n"
    )
}

fn with_oracle(body: &str) -> String {
    with_oracle_fns("", body)
}

/// [`with_oracle`] with the top-level `fns` declared after the `Oracle` effect.
fn with_oracle_fns(fns: &str, body: &str) -> String {
    format!(
        "effect Oracle {{ fn coin(n: Int) -> Bool; }}\n{fns}\n{}",
        machine(body).replace("machine M {", "machine M [Oracle] {")
    )
}

const HALF: &str =
    "fn half(x: Int) -> Option<Int> { if x % 2 == 0 { Option::Some(x / 2) } else { Option::None } }\n";

/// Stateful machine `G` (states `Open`, `Closed`, `Broken(Int)`) with one rule
/// `tick : Open -> Closed` whose `where` block is `body`.
fn gate(body: &str) -> String {
    format!(
        "machine G {{\n    tapes {{ n: Int }}\n    \
         states {{ Open, terminal Closed, terminal Broken(Int) }}\n    \
         rule tick : Open -> Closed {{\n        n: x => x - 1,\n    }} where {{\n        {body}\n    }}\n}}\n"
    )
}

const TOKEN: &str = "linear struct Token { id: U64, }\n";

#[test]
fn else_linearity_refusals() {
    let cases: Vec<(&str, String)> = vec![
        // A linear payload of the source state is silently dropped by the twin.
        (
            "linear-unconsumed",
            format!(
                "{TOKEN}machine M {{\n    tapes {{ n: Int }}\n    \
                 states {{ Holding(Token), terminal Done(Token), terminal Lost }}\n    \
                 rule tick : Holding(t) -> Done(t) {{\n        n: x => x + 1,\n    }} where {{\n        \
                 requires x > 0 else {{ n => 0; -> Lost; }};\n    }}\n}}\n"
            ),
        ),
        // The twin leaves tape `a` holding `x` and also moves `x` into tape `b`.
        (
            "linear-already-consumed",
            format!(
                "{TOKEN}machine M {{\n    tapes {{ a: Option<Token>, b: Option<Token>, n: Int }}\n    \
                 rule tick {{\n        a: x => Option::None,\n        b: Option::None => x,\n        \
                 n: k => k + 1,\n    }} where {{\n        requires k > 0 else {{ b => x; }};\n    }}\n}}\n"
            ),
        ),
        // The twin overwrites tape `a`, which the rule itself leaves unchanged, dropping `x`.
        (
            "linear-unconsumed",
            format!(
                "{TOKEN}machine M {{\n    tapes {{ a: Option<Token>, n: Int }}\n    \
                 rule tick {{\n        a: x,\n        n: k => k + 1,\n    }} where {{\n        \
                 requires k > 0 else {{ a => Option::None; }};\n    }}\n}}\n"
            ),
        ),
        // The twin fires on `Err(token)` and drops the token.
        (
            "linear-cannot-discard",
            format!(
                "{TOKEN}machine M {{\n    tapes {{ a: Result<Int, Token>, n: Int }}\n    \
                 rule tick {{\n        a: x => Result::Ok(v + 1),\n        n: k => k + 1,\n    }} \
                 where {{\n        let v = x? else {{ a => Result::Ok(0); }};\n    }}\n}}\n"
            ),
        ),
    ];
    let mut failures = Vec::new();
    for (want, src) in &cases {
        let got = refusal_code(src);
        if got.as_deref() != Some(*want) {
            failures.push(format!("expected `{want}`, got {got:?} for:\n{src}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));

    // The twin of `let Option::Some(t) = x else` fires only on `None`, which holds no token.
    let ok = format!(
        "{TOKEN}machine M {{\n    tapes {{ a: Option<Token>, b: Option<Token>, n: Int }}\n    \
         rule tick {{\n        a: x => Option::None,\n        b: Option::None => Option::Some(t),\n        \
         n: k => k + 1,\n    }} where {{\n        let Option::Some(t) = x else {{ a => Option::None; }};\n    }}\n}}\n"
    );
    assert_eq!(refusal_code(&ok), None, "{ok}");
}

const SUB: &str = r#"
fn parse(x: Int) -> Result<Int, Str> { if x >= 0 { Result::Ok(x) } else { Result::Err("neg") } }

machine Gate2 {
    tapes { n: Int }
    states { Open, terminal Shut, terminal Broken }
    rule step : Open -> Shut {
        n: x => x + 1,
    } where {
        requires x >= 0 else { n => 0 - 1; -> Broken; };
    }
}

machine Parse2 {
    tapes { x: Int, tag: Int }
    states { Ready, terminal Done, terminal Failed }
    rule step : Ready -> Done {
        x: v,
        tag: _ => r + 1,
    } where {
        let r = parse(v)? else { tag => 0 - 100; -> Failed; };
    }
}

machine Owner {
    tapes { g: Gate2, p: Parse2 }
    states { Start, terminal Finished }
    rule go : Start -> Finished {
        g: gg => g2,
        p: pp => p2,
    } where {
        let g2 = gg.step()?;
        let p2 = pp.step()?;
    }
}
"#;

#[test]
fn else_submachine_typestate_and_twins() {
    // `sub.step()` fires the twin of a failing `requires … else` / `let … else` (including a
    // top-level `Result` `?`) instead of leaving the parent stuck.
    for (n, x, want_n, want_tag) in [(3, 5, 4, 6), (-5, -3, -1, -100)] {
        let src = format!(
            "{SUB}\ntest sub {{\n    let tr = Owner::run({{ g: Gate2::init({{ n: {} }}), \
             p: Parse2::init({{ x: {}, tag: 0 }}) }});\n    \
             (tr.last.tapes.g.n == {}) && (tr.last.tapes.p.tag == {})\n}}\n",
            lit(n),
            lit(x),
            lit(want_n),
            lit(want_tag)
        );
        assert_eq!(
            eval_program(&elaborate(&src)),
            EvalOutcome::Finished(Val::Bool(true)),
            "g.n={n} p.x={x}: expected g.n={want_n} p.tag={want_tag}"
        );
    }

    // The twin of `first` leaves the door `Broken`, so `Mid` may hold `Shut` or `Broken` and
    // `reopen` (which requires `Shut`) is refused.
    let src = r"
machine Door {
    tapes { n: Int }
    states { Open, Shut, Broken }
    rule shut() : Open -> Shut { n: x => x + 1, }
    rule smash() : Open -> Broken { n: x => x, }
    rule reopen() : Shut -> Open { n: x => x, }
}
machine Host {
    tapes { d: Door, k: Int }
    states { Start, Mid, terminal End }
    rule first : Start -> Mid {
        d: dd => dd.shut(),
        k: x => x + 1,
    } where {
        requires x >= 0 else { d => dd.smash(); -> Mid; };
    }
    rule second : Mid -> End {
        d: dd => dd.reopen(),
        k: x => x,
    }
}
";
    assert_eq!(
        refusal_code(src).as_deref(),
        Some("wrong-submachine-state"),
        "{src}"
    );
}

fn assert_refusal_cases(cases: &[(&str, String)]) {
    let mut failures = Vec::new();
    for (want, src) in cases {
        let got = refusal_code(src);
        if got.as_deref() != Some(*want) {
            failures.push(format!("expected `{want}`, got {got:?} for:\n{src}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

#[test]
fn else_refusals() {
    let cases: Vec<(&str, String)> = vec![
        (
            "nested-else",
            machine("requires f > 0 else { requires x > 1 else { n => 0; }; };"),
        ),
        (
            "nested-else",
            machine("requires f > 0 else { let y = Option::Some(x) else { n => 0; }; };"),
        ),
        (
            "else-arm-not-total",
            machine("requires f > 0 else { requires x > 1; n => 0; };"),
        ),
        (
            "else-arm-not-total",
            machine("requires f > 0 else { let Option::Some(y) = Option::Some(x); n => y; };"),
        ),
        (
            "else-on-input-rule",
            "machine M {\n    tapes { n: Int }\n    rule bump() {\n        n: x => x + 1,\n    } \
             where {\n        requires x < 10 else { n => 0; };\n    }\n}\n"
                .to_owned(),
        ),
        (
            "else-condition-not-functional",
            with_oracle("requires Oracle::coin(x) else { n => 0; };"),
        ),
        (
            "else-condition-not-functional",
            with_oracle("requires Oracle::coin(x); requires f > 0 else { n => 0; };"),
        ),
        (
            "else-arm-unknown-tape",
            machine("requires f > 0 else { missing => 0; };"),
        ),
        (
            "else-arm-duplicate-update",
            machine("requires f > 0 else { n => 0; n => 1; };"),
        ),
        (
            "else-arm-missing-state-target",
            "machine G {\n    tapes { n: Int }\n    states { Open, terminal Closed }\n    \
             rule tick : Open -> Open {\n        n: x => x - 1,\n    } where {\n        \
             requires x > 0 else { n => 0; };\n    }\n}\n"
                .to_owned(),
        ),
        (
            "else-on-irrefutable-let",
            machine("let y = x + 1 else { fuel => 0; };"),
        ),
        (
            "else-on-irrefutable-let",
            machine("let (a, b) = (x, f) else { fuel => 0; };"),
        ),
        (
            "reserved-rule-suffix",
            machine("requires f > 0;").replace("rule tick {", "rule tick__else0 {"),
        ),
        (
            "duplicate-rule",
            machine("requires f > 0 else tick { n => 0; };"),
        ),
        (
            "duplicate-rule",
            "machine M {\n    tapes { n: Int, fuel: Int }\n    \
             rule tick {\n        n: x => x + 1,\n        fuel: f => f - 1,\n    } where {\n        \
             requires f > 0 else reset { n => 0; };\n    }\n    \
             rule reset {\n        n: x => x + 2,\n        fuel: f => f,\n    } where {\n        \
             requires f < 0;\n    }\n}\n"
                .to_owned(),
        ),
        (
            "duplicate-rule",
            "machine M {\n    tapes { n: Int, fuel: Int }\n    \
             rule a {\n        n: x => x + 1,\n        fuel: f => f - 1,\n    } where {\n        \
             requires f > 0 else same { n => 0; };\n    }\n    \
             rule b {\n        n: x => x + 2,\n        fuel: f => f - 1,\n    } where {\n        \
             requires f > 10 else same { n => 1; };\n    }\n}\n"
                .to_owned(),
        ),
        // Only the outermost `?` of a `let … else` operand may unwrap a `Result` in a rule.
        (
            "result-try-in-rule",
            format!(
                "fn p(x: Int) -> Result<Int, Str> {{ Result::Ok(x) }}\n{}",
                machine("let y = p(p(x)?)? else { n => 0; };")
            ),
        ),
    ];
    assert_refusal_cases(&cases);
}

#[test]
fn else_nested_try_and_transitive_refusals() {
    let cases: Vec<(&str, String)> = vec![
        // A `fn` that (transitively) performs a non-functional effect is not functional.
        (
            "else-condition-not-functional",
            with_oracle_fns(
                "fn sneak() -> Bool { Oracle::coin(0) }",
                "requires sneak() else { n => 0; };",
            ),
        ),
        (
            "else-condition-not-functional",
            with_oracle_fns(
                "fn sneak() -> Bool { Oracle::coin(0) }\nfn sneakier() -> Bool { sneak() }",
                "requires sneakier() else { n => 0; };",
            ),
        ),
        // A nested `?` anywhere in an else arm makes it partial.
        (
            "else-arm-not-total",
            format!(
                "{HALF}{}",
                machine("requires f > 0 else { n => half(x)? + 1; };")
            ),
        ),
        (
            "else-arm-not-total",
            format!(
                "{HALF}{}",
                machine("requires f > 0 else { let y = half(x)? + 1; n => y; };")
            ),
        ),
        (
            "else-arm-not-total",
            format!(
                "{HALF}{}",
                gate("requires x > 0 else { -> Broken(half(x)?); };")
            ),
        ),
        (
            "else-arm-not-total",
            gate("requires x > 0 else { -> Closed; -> Broken(0); };"),
        ),
    ];
    assert_refusal_cases(&cases);
}
