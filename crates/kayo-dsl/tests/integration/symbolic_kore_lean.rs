//! Strict-expression `KAYO-SPEC` parity: core-eval vs `kayo-symbolic` vs `kore-lean`.

use crate::support::TIER_BC_CASES;
use kayo_dsl::lang::backend::symbolic::{KoreProfile, emit_kore, emit_validated_kore};
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, KORE_LEAN_READINGS, LegVerdict, RefusalPhase, evaluate_core_leg,
    evaluate_leg, judge_leg, judge_scoreboard_leg, lean_toolchain_available, load_kayo_cases,
    resolve_kore_lean_binary,
};
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::project::load_project_with_overrides;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf()
}

fn verdict_tag(v: &LegVerdict) -> String {
    match v {
        LegVerdict::Agree => "agree".to_owned(),
        LegVerdict::StaticRefusalAgree => "static".to_owned(),
        LegVerdict::GapAgree => "gap".to_owned(),
        LegVerdict::Disagree { expected, actual } => {
            format!("DISAGREE expected={expected:?} actual={actual:?}")
        }
        LegVerdict::Incomplete { reason } => format!("incomplete:{reason}"),
        LegVerdict::Error { message } => format!("error:{message}"),
        LegVerdict::SoundnessFault { reason } => format!("soundness-fault:{reason}"),
        LegVerdict::NotRun { reason } => format!("not-run:{reason}"),
        LegVerdict::NotApplicable => "n/a".to_owned(),
    }
}

fn par_map<T: Sync, R: Send>(items: &[T], workers: usize, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let out: Mutex<Vec<Option<R>>> = Mutex::new((0..items.len()).map(|_| None).collect());
    std::thread::scope(|s| {
        for _ in 0..workers.max(1) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= items.len() {
                        break;
                    }
                    let r = f(&items[i]);
                    out.lock().expect("lock")[i] = Some(r);
                }
            });
        }
    });
    out.into_inner()
        .expect("lock")
        .into_iter()
        .map(|r| r.expect("filled"))
        .collect()
}

/// Cases that exceed a normative limit, so that every executing leg stops before a result.
const LIMIT_CASES: [&str; 1] = ["276-call-depth-limit"];

fn assert_executing_leg<'a>(
    leg: &str,
    verdicts: impl Iterator<Item = (&'a String, &'a LegVerdict)> + Clone,
    runtime: usize,
) {
    let ids = |want: fn(&LegVerdict) -> bool| -> Vec<_> {
        verdicts.clone().filter(|(_, v)| want(v)).map(|(id, _)| id.as_str()).collect()
    };
    let not_applicable = ids(|v| matches!(v, LegVerdict::NotApplicable));
    assert_eq!(not_applicable, TIER_BC_CASES, "{leg}");
    let incomplete = ids(|v| matches!(v, LegVerdict::Incomplete { .. }));
    assert_eq!(incomplete, LIMIT_CASES, "{leg}");
    let agree = ids(|v| matches!(v, LegVerdict::Agree)).len();
    assert_eq!(agree + incomplete.len() + not_applicable.len(), runtime, "{leg}");
}

#[test]
fn kore_lean_scoreboard_on_flow_corpus() {
    let flow = repo_root().join("semantics/kayo-lang/hillclimb.toml");
    let mut cases = load_kayo_cases(&flow).expect("load hillclimb.toml cases");
    if let Ok(f) = std::env::var("KAYO_W0_FILTER") {
        let keep: Vec<&str> = f.split(',').collect();
        cases.retain(|(id, _, _)| keep.iter().any(|k| id.contains(k)));
    }
    let have_kl = resolve_kore_lean_binary().is_some() && lean_toolchain_available();
    let workers = std::env::var("KAYO_W0_JOBS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(8);
    let rows = par_map(&cases, workers, |(id, _, src)| {
        let reference = evaluate_leg(CompareLeg::CoreEval, src);
        let sym = evaluate_leg(CompareLeg::Symbolic, src);
        let kl = evaluate_leg(CompareLeg::KoreLean, src);
        if !have_kl {
            assert!(matches!(kl, CanonicalOutcome::NotRun { .. }));
        }
        (
            id.clone(),
            reference.clone(),
            judge_scoreboard_leg(CompareLeg::Symbolic, &reference, &sym),
            judge_scoreboard_leg(CompareLeg::KoreLean, &reference, &kl),
        )
    });
    let mut counts: BTreeMap<(&str, String), usize> = BTreeMap::new();
    let (mut finished, mut refused, mut incomplete, mut static_refused) = (0, 0, 0, 0);
    for (id, reference, s, k) in &rows {
        match reference {
            CanonicalOutcome::Finished { .. } => finished += 1,
            CanonicalOutcome::Refused {
                phase: RefusalPhase::Runtime,
                ..
            } => refused += 1,
            CanonicalOutcome::Incomplete { .. } => incomplete += 1,
            CanonicalOutcome::Refused {
                phase: RefusalPhase::Static,
                ..
            } => static_refused += 1,
            other => panic!("{id}: invalid reference outcome {other:?}"),
        }
        if !matches!(s, LegVerdict::StaticRefusalAgree)
            || (have_kl && !matches!(k, LegVerdict::StaticRefusalAgree))
        {
            eprintln!(
                "{id}\n   sym: {}\n   kl:  {}",
                verdict_tag(s),
                verdict_tag(k)
            );
        }
        for (leg, v) in [("symbolic", s), ("kore-lean", k)] {
            let key = match v {
                LegVerdict::Disagree { .. } => "disagree".to_owned(),
                LegVerdict::Error { message } if message.contains("unreduced-residual") => {
                    "residual".to_owned()
                }
                LegVerdict::Error { .. } => "error".to_owned(),
                LegVerdict::Incomplete { .. } => "incomplete".to_owned(),
                LegVerdict::Agree => "agree".to_owned(),
                other => verdict_tag(other),
            };
            *counts.entry((leg, key)).or_default() += 1;
        }
    }
    eprintln!("SCOREBOARD {counts:?}");
    if std::env::var_os("KAYO_W0_FILTER").is_some() {
        return;
    }
    let runtime = finished + refused + incomplete;
    eprintln!(
        "REFERENCE finished={finished} runtime-refused={refused} incomplete={incomplete} static-refused={static_refused}"
    );
    let get = |leg: &str, k: &str| counts.get(&(leg, k.to_owned())).copied().unwrap_or(0);
    let manifest = kayo_dsl::lang::flow::KayoFlowManifest::load(&flow).expect("manifest");
    let singles: Vec<_> = manifest.cases.iter().filter(|p| !p.modules()).collect();
    assert_eq!(runtime + static_refused, singles.len());
    assert_eq!(
        finished,
        singles
            .iter()
            .filter(|p| p.expect.as_ref().is_some_and(|v| v.starts_with("ok:")))
            .count()
    );
    assert_executing_leg(
        "symbolic",
        rows.iter().map(|(id, _, s, _)| (id, s)),
        runtime,
    );
    assert_eq!(get("symbolic", "static"), static_refused, "{counts:?}");
    if have_kl {
        assert_executing_leg(
            "kore-lean",
            rows.iter().map(|(id, _, _, k)| (id, k)),
            runtime,
        );
        assert_eq!(get("kore-lean", "static"), static_refused, "{counts:?}");
    } else {
        eprintln!("kore-lean or pinned Lean toolchain unavailable");
    }
}

fn assert_parity(name: &str, src: &str) -> CanonicalOutcome {
    let reference = evaluate_leg(CompareLeg::CoreEval, src);
    assert!(
        matches!(
            reference,
            CanonicalOutcome::Finished { .. }
                | CanonicalOutcome::Refused {
                    phase: RefusalPhase::Runtime,
                    ..
                }
        ),
        "{name}: program must run: {reference:?}"
    );
    eprintln!("{name}: {reference:?}");
    let mut legs = vec![CompareLeg::Symbolic];
    if resolve_kore_lean_binary().is_some() && lean_toolchain_available() {
        legs.push(CompareLeg::KoreLean);
    }
    for leg in legs {
        let actual = evaluate_leg(leg, src);
        let verdict = judge_leg(leg, &reference, &actual);
        assert!(
            matches!(verdict, LegVerdict::Agree),
            "{name}: {} {}\nreference: {reference:?}\nactual: {actual:?}",
            leg.as_str(),
            verdict_tag(&verdict)
        );
    }
    reference
}

#[test]
fn small_strict_definition_replays_without_padding() {
    let src = format!(
        "test last {{ List::fold([{}42], 0, |acc, x| x) }}",
        "1, ".repeat(32)
    );
    let program = parse_program(&src).expect("parse");
    let core = check_and_elaborate(&program).expect("elaborate");
    let text = emit_validated_kore(&core, KoreProfile::StrictExpression).expect("valid KORE");
    assert!(!text.contains("GroundPad"));
    let functions = text.matches("function{}()").count();
    assert!((1..10).contains(&functions), "{functions} functions");
    if resolve_kore_lean_binary().is_some() && lean_toolchain_available() {
        assert_eq!(
            evaluate_core_leg(CompareLeg::KoreLean, &core),
            CanonicalOutcome::Finished {
                value: "int(42)".to_owned(),
            }
        );
    }
}

const ARITH: &str = r#"
tokens CommonLex {
    #[skip]  Ws    = "[ \t\r\n]+",
             Num   : Int = "[0-9]+",
             Ident : Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

enum Arith {
    Lit(Int),
    Var(Str),
    Neg(Arith),
    Add(Arith, Arith),
    Sub(Arith, Arith),
    Mul(Arith, Arith),
}

grammar MiniArith : CommonLex <-> Arith {
    "(" a ")" <-> a;
    Num(n)    <-> Arith::Lit(n);
    Ident(x)  <-> Arith::Var(x);
    "-" a     <-> Arith::Neg(a);
    a "*" b   <-> Arith::Mul(a, b);
    a "+" b   <-> Arith::Add(a, b);
    a "-" b   <-> Arith::Sub(a, b);

    precedence {
        Arith::Neg;
        left Arith::Mul;
        left Arith::Add, Arith::Sub;
    }
}
"#;

const MINI_LANG: &str = r#"
tokens MiniToks {
    #[skip]
    Ws = "[ \t\r\n]+",
    #[highlight(number)]
    Num: Int = "[0-9]+",
    #[highlight(ident)]
    Id: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

enum MiniExpr {
    Lit(Int),
    Var(Str),
    Call(Str, List<MiniExpr>),
    Add(MiniExpr, MiniExpr),
    Mul(MiniExpr, MiniExpr),
}

enum MiniStmt {
    Let(Str, Option<MiniExpr>, MiniExpr),
}

enum MiniProg {
    Single(MiniStmt),
}

grammar MiniLang : MiniToks <-> MiniProg {
    MiniProg {
        s:MiniStmt <-> MiniProg::Single(s);
    }

    MiniStmt {
        "let" Id(name) ty:MiniExpr? "=" val:MiniExpr ";" <-> MiniStmt::Let(name, ty, val);
    }

    MiniExpr {
        Num(n) <-> MiniExpr::Lit(n);
        Id(x) <-> MiniExpr::Var(x);
        Id(f) "(" args:{MiniExpr ","}* ")" <-> MiniExpr::Call(f, args);
        "(" e ")" <-> e;
        a "*" b <-> MiniExpr::Mul(a, b);
        a "+" b <-> MiniExpr::Add(a, b);

        precedence {
            left MiniExpr::Mul;
            left MiniExpr::Add;
        }
    }
}
"#;

#[test]
fn grammar_lex_matches_core_eval() {
    let src = format!(
        "{ARITH}\ntest lex {{\n    (MiniArith_lex(\"x1 + 2_0*(y - 3) // tail\\n - 4 /* c */ ? \\\"s\\\\\\\"q\\\" 0x1F_a 0X2 9zz\"), MiniArith_lex(\"  \"))\n}}\n"
    );
    assert_parity("grammar-lex", &src);
}

#[test]
fn grammar_single_nonterminal_parse_str_matches_core_eval() {
    let src = format!(
        "{ARITH}\ntest parse_str {{\n    ((MiniArith_parse_str(\"10 - 3 - 2\"), MiniArith_parse_str(\"-(a + 1) * b\")), ((MiniArith_parse_str(\"1 +\"), MiniArith_parse([\"1\", \"+\"])), (MiniArith_parse_str(\"(1)(2)\"), MiniArith_highlight([\"(\", \"q\", \"7\", \"?\"]))))\n}}\n"
    );
    assert_parity("grammar-parse-str", &src);
}

#[test]
fn grammar_multi_nonterminal_lalr_matches_core_eval() {
    let src = format!(
        "{MINI_LANG}\ntest lalr {{\n    let a = MiniLang_parse([\"let\", \"x1\", \"=\", \"f\", \"(\", \"1\", \",\", \"2\", \")\", \"+\", \"3\", \";\"]);\n    let b = MiniLang_parse_str(\"let y 5 = (1 + 2) * g();\");\n    let c = MiniLang_parse_str(\"let = 1;\");\n    (a, (b, (c, MiniLang_lex(\"let z=h(4,x);\"))))\n}}\n"
    );
    assert_parity("grammar-lalr", &src);
}

const COUNTER: &str = r"
enum Ev { Tick { n: U64 } }

machine Counter emits Ev {
    tapes { xs: List<U64>, total: U64 }

    rule step {
        xs: [x, rest @ ..] => rest,
        total: t => t + y,
    } where {
        let y = x * 2;
        emit Ev::Tick { n: y };
    }
}

query ticks(trace: Trace<Counter>) -> U64 {
    List::fold(trace, 0, |acc, s| match (s.event) {
        Option::Some(Ev::Tick { n }) => acc + n,
        _ => acc,
    })
}
";

#[test]
fn large_machine_selects_first_enabled_rule() {
    use std::fmt::Write as _;

    let mut src = String::from("machine Wide { tapes { x: U64 }\n");
    for i in 0..200 {
        let value = if i == 199 { 198 } else { i };
        writeln!(src, "rule r{i} {{ x: {value} => {}, }}", i + 200).expect("write rule");
    }
    src.push_str("} test t { Wide::run({ x: 198 }).last.tapes.x }");
    assert_eq!(
        assert_parity("large-machine", &src),
        CanonicalOutcome::Finished {
            value: "int(398)".to_owned(),
        }
    );
}

#[test]
fn machine_where_and_emit_match_core_eval() {
    let src = format!(
        "{COUNTER}\ntest where_emit {{\n    let t = Counter::run({{ xs: [1, 2, 3], total: 0 }});\n    (t.last.tapes.total, (ticks(t), List::len(t)))\n}}\n"
    );
    assert_parity("machine-where-emit", &src);
}

const COROUTINE: &str = r"
enum Reg { A, B }
enum Op { ReadJoy(Reg), IncA, Halt }

machine Sm83Coroutine {
    tapes {
        ops: List<Op>,
        a: U8,
        b: U8,
    }

    states {
        Running,
        WaitingJoypad { dst_reg: Reg },
        Halted,
    }

    rule req_joypad: Running -> WaitingJoypad { dst_reg: r } {
        ops: [Op::ReadJoy(r), rest @ ..] => rest,
    }

    rule recv_joypad(buttons: U8): WaitingJoypad { dst_reg } -> Running {
        a: av => if (dst_reg == Reg::A) { buttons } else { av },
        b: bv => if (dst_reg == Reg::B) { buttons } else { bv },
    }

    rule inc_a: Running -> Running {
        ops: [Op::IncA, rest @ ..] => rest,
        a: av => U8::wrapping_add(av, 1),
    }

    rule halt_cpu: Running -> Halted {
        ops: [Op::Halt, rest @ ..] => rest,
    }
}
";

#[test]
fn machine_handle_matches_core_eval() {
    let src = format!(
        "{COROUTINE}\ntest handled {{\n    let t = Sm83Coroutine::run({{ ops: [Op::ReadJoy(Reg::B), Op::IncA, Op::IncA, Op::ReadJoy(Reg::A), Op::Halt], a: 250, b: 0 }}) handle {{\n        WaitingJoypad {{ dst_reg }} => recv_joypad(if (dst_reg == Reg::A) {{ 7 }} else {{ 255 }}),\n    }};\n    (t.last.state is Sm83Coroutine::Halted, ((t.last.tapes.a, t.last.tapes.b), List::len(t)))\n}}\n"
    );
    assert_parity("machine-handle", &src);
}

#[test]
fn kayo_machine_rewrite_steps_to_halt() {
    let src = format!("{COROUTINE}\ntest t {{ 0 }}\n");
    let program = parse_program(&src).expect("parse");
    let core = check_and_elaborate(&program).expect("elaborate");
    let text = emit_validated_kore(&core, KoreProfile::StrictExpression).expect("valid KORE");
    let machine = text
        .split("module KAYO-MACHINE")
        .nth(1)
        .expect("KAYO-MACHINE module");
    assert_eq!(machine.matches("\\rewrites{").count(), core.machines.len());
    let Some(bin) = resolve_kore_lean_binary() else {
        eprintln!("kore-lean binary not found; skipping KAYO-MACHINE execution");
        return;
    };
    let dir = std::env::temp_dir().join(format!("kayo-w0-machine-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("mkdir");
    let def = dir.join("definition.kore");
    let start = dir.join("start.kore");
    std::fs::write(&def, &text).expect("write definition");
    let s = |v: &str| format!("\\dv{{SortString{{}}}}(\"{v}\")");
    let op = |v: &str| format!("LblVCtor{{}}({}, {}, LblLNil{{}}())", s("Op"), s(v));
    let ops = format!(
        "LblVList{{}}(LblLCons{{}}({}, LblLCons{{}}({}, LblLCons{{}}({}, LblLNil{{}}()))))",
        op("IncA"),
        op("IncA"),
        op("Halt")
    );
    let u8v =
        |n: u8| format!("LblVInt{{}}(\\dv{{SortInt{{}}}}(\"0\"), \\dv{{SortInt{{}}}}(\"{n}\"))");
    let tapes = format!(
        "LblFCons{{}}({}, {}, LblFCons{{}}({}, {}, LblFCons{{}}({}, {ops}, LblFNil{{}}())))",
        s("a"),
        u8v(254),
        s("b"),
        u8v(0),
        s("ops")
    );
    let state = format!(
        "LblVCtor{{}}({}, {}, LblLNil{{}}())",
        s("Sm83Coroutine"),
        s("Running")
    );
    std::fs::write(
        &start,
        format!(
            "LblMCfg{{}}({}, {tapes}, {state}, LblHNil{{}}())",
            s("Sm83Coroutine")
        ),
    )
    .expect("write start");
    let out = kayo_process::run(
        &kayo_process::ProcessSpec::new(bin)
            .arg(&def)
            .arg("KAYO-MACHINE")
            .arg(&start)
            .arg("--eval-mode=cbv")
            .arg("--json")
            .arg("--budget=1000")
            .args(KORE_LEAN_READINGS),
    )
    .expect("run kore-lean");
    let _ = std::fs::remove_dir_all(&dir);
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("kore-lean JSON");
    let stdout = json["finals"][0].as_str().unwrap_or_default().to_owned();
    let halted = format!(
        "LblMHalt{{}}({},LblFCons{{}}({},LblVInt{{}}(\\dv{{SortInt{{}}}}(\"0\"),\\dv{{SortInt{{}}}}(\"0\"))",
        s("Sm83Coroutine"),
        s("a")
    );
    assert!(
        stdout.contains(&halted),
        "unexpected KAYO-MACHINE result: {stdout}"
    );
    assert!(
        stdout.contains(&s("Halted")),
        "unexpected KAYO-MACHINE result: {stdout}"
    );
}

#[test]
fn symbolic_emits_valid_kore_for_self_hosted_spec() {
    let spec_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj =
        load_project_with_overrides(&spec_toml, &BTreeMap::new()).expect("load spec/kayo.toml");
    let core = check_and_elaborate(&proj.program).expect("elaborate self-hosted spec");
    for profile in [KoreProfile::Default, KoreProfile::StrictExpression] {
        let text = emit_validated_kore(&core, profile).expect("valid KORE");
        let spec = text.split("module KAYO-MACHINE").next().unwrap_or_default();
        if profile == KoreProfile::StrictExpression {
            assert!(!spec.contains("\\rewrites"));
            assert!(!spec.contains("hook{}(\"KAYO."));
            assert!(!spec.contains("simplification{}()"));
        }
        assert!(text.contains("module KAYO-MACHINE"));
    }
}

#[test]
fn strict_profile_emits_valid_kore_for_every_runtime_case() {
    let flow = repo_root().join("semantics/kayo-lang/hillclimb.toml");
    let cases = load_kayo_cases(&flow).expect("load hillclimb.toml cases");
    for (id, _, src) in &cases {
        let Ok(program) = parse_program(src) else {
            continue;
        };
        let Ok(core) = check_and_elaborate(&program) else {
            continue;
        };
        let text = match emit_kore(&core, KoreProfile::StrictExpression) {
            Ok(text) => text,
            Err(e) if e.contains("Tier B/C runtime support unsupported") => continue,
            Err(e) => panic!("{id}: {e}"),
        };
        assert!(!text.contains("GroundPad"), "{id}: unexpected padding");
        let def = kayo_kore::parse_definition(&text).unwrap_or_else(|e| panic!("{id}: {e}"));
        kayo_kore::validate_definition(&def).unwrap_or_else(|e| panic!("{id}: {e}"));
        let spec = text.split("module KAYO-MACHINE").next().unwrap_or_default();
        assert!(!spec.contains("\\rewrites"), "{id}: rewrites in KAYO-SPEC");
        assert!(
            !spec.contains("hook{}(\"KAYO."),
            "{id}: KAYO hook in KAYO-SPEC"
        );
        assert!(
            !spec.contains("simplification{}()"),
            "{id}: simplification in KAYO-SPEC"
        );
    }
}

#[test]
#[ignore = "writes strict KORE per corpus case to $KAYO_DUMP_DIR for manual kore-lean runs"]
fn dump_strict_kore() {
    let out = PathBuf::from(std::env::var("KAYO_DUMP_DIR").expect("KAYO_DUMP_DIR"));
    let flow = repo_root().join("semantics/kayo-lang/hillclimb.toml");
    let cases = load_kayo_cases(&flow).expect("load hillclimb.toml cases");
    for (id, _, src) in &cases {
        let Ok(program) = parse_program(src) else {
            continue;
        };
        let Ok(core) = check_and_elaborate(&program) else {
            continue;
        };
        let Ok(text) = emit_kore(&core, KoreProfile::StrictExpression) else {
            continue;
        };
        let dir = out.join(id);
        std::fs::create_dir_all(&dir).expect("mkdir");
        std::fs::write(dir.join("definition.kore"), text).expect("write");
        std::fs::write(dir.join("start.kore"), "LblTestMain{}()").expect("write");
    }
}

#[test]
fn cbv_resumes_long_calls_from_a_nullary_entry() {
    if resolve_kore_lean_binary().is_none() || !lean_toolchain_available() {
        return;
    }
    // Each recursive call expands into several equations. The initial term
    // alone gives no indication of the depth needed to normalize its value.
    let function = "#[decreases(n)]
        fn down(n: Int) -> Int { if n <= 0 { 7 } else { down(n - 1) } }";
    for (depth, expected) in [
        (
            255,
            CanonicalOutcome::Finished {
                value: "int(7)".into(),
            },
        ),
        (
            384,
            CanonicalOutcome::Finished {
                value: "int(7)".into(),
            },
        ),
    ] {
        let src = format!("{function} test t {{ down({depth}) }}");
        for leg in [
            CompareLeg::CoreEval,
            CompareLeg::Symbolic,
            CompareLeg::KoreLean,
        ] {
            assert_eq!(evaluate_leg(leg, &src), expected, "{leg:?} at {depth}");
        }
    }
}

#[test]
fn p0_1_symbolic_van_wyk_dfa_scanner_and_p1_5_bad_parse_purity() {
    // P0-1: Symbolic `_parse_str` uses Van Wyk context-aware DFA scanner (matching CoreEval,
    // Native, and Lean):
    // 1. `//` as a division operator alongside `#` comments via `#[skip]`,
    // 2. floats (`1.5`), kebab-case (`foo-bar`), signed ints (`-42`),
    // 3. unterminated `/*` block comment rejected cleanly as `none`.
    let van_wyk_src = r##"
enum Expr {
    Num(Int),
    Flt(Str),
    Id(Str),
    FDiv(Expr, Expr),
}
tokens VanWykLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] HashComment = "#[^\n]*",
    FloatLit: Str = "[0-9]+\\.[0-9]+",
    SignedInt: Int = "-?[0-9]+",
    Kebab: Str = "[a-z]+-[a-z]+",
}
grammar VanWykG : VanWykLex <-> Expr {
    Expr {
        FloatLit(f) <-> Expr::Flt(f);
        SignedInt(n) <-> Expr::Num(n);
        Kebab(k) <-> Expr::Id(k);
        a:Expr "//" b:Expr <-> Expr::FDiv(a, b);
        precedence {
            left Expr::FDiv;
        }
    }
}
tokens BlockLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] BlockComment = "/\\*([^*]|\\*+[^*/])*\\*+/",
    Num: Int = "[0-9]+",
}
grammar BlockG : BlockLex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
    }
}
test main {
    let a = VanWykG_parse_str("-42 // 1.5 # trailing comment\n");
    let b = VanWykG_parse_str("foo-bar // -7");
    let c = BlockG_parse_str("1 /* ok */");
    let d = BlockG_parse_str("1 /* unterminated");
    (a, b, c, d)
}
"##;
    let core_out = evaluate_leg(CompareLeg::CoreEval, van_wyk_src);
    let sym_out = evaluate_leg(CompareLeg::Symbolic, van_wyk_src);
    let nat_out = evaluate_leg(CompareLeg::Native, van_wyk_src);
    assert_eq!(sym_out, core_out, "P0-1: Symbolic Van Wyk _parse_str diverged from CoreEval");
    assert_eq!(nat_out, core_out, "P0-1: Native Van Wyk _parse_str diverged from CoreEval");
    if lean_toolchain_available() {
        let lean_out = evaluate_leg(CompareLeg::Lean, van_wyk_src);
        assert_eq!(lean_out, core_out, "P0-1: Lean Van Wyk _parse_str diverged from CoreEval");
    }
    if let CanonicalOutcome::Finished { ref value } = core_out {
        assert!(
            value.contains("FDiv")
                && value.contains("foo-bar")
                && value.contains("int(-42)")
                && value.ends_with(", none)))"),
            "unexpected Van Wyk result: {value}"
        );
    } else {
        panic!("expected Finished outcome, got {core_out:?}");
    }

    // P1-5: A user function named `bad_parse` with checked division (`1 / x`) MUST NOT be
    // misclassified as pure by Lean's `walk_core_purity` (`CalleeTarget` dispatch).
    let bad_parse_src = r"
fn bad_parse(x: Int) -> Int {
    1 / x
}
fn caller(x: Int) -> Int {
    bad_parse(x) + 1
}
test main {
    caller(0)
}
";
    let core_bp = evaluate_leg(CompareLeg::CoreEval, bad_parse_src);
    let nat_bp = evaluate_leg(CompareLeg::Native, bad_parse_src);
    assert!(
        matches!(core_bp, CanonicalOutcome::Refused { phase: RefusalPhase::Runtime, .. }),
        "bad_parse(0) must refuse at runtime: {core_bp:?}"
    );
    assert_eq!(nat_bp, core_bp);
    if lean_toolchain_available() {
        let lean_bp = evaluate_leg(CompareLeg::Lean, bad_parse_src);
        assert_eq!(
            lean_bp, core_bp,
            "P1-5: Lean must emit monadic bad_parse and agree with CoreEval on refusal"
        );
    }
}
