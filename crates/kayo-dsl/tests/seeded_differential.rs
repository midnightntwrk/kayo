//! Reproducible small programs with shared declarations and independent World-2 tests.
#![forbid(unsafe_code)]

use kayo_dsl::lang::{
    compare::{CanonicalOutcome, CompareLeg, RefusalPhase, compare_core_all_tests, evaluate_leg},
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage},
    core_ir::CoreProgram,
    elaborate_spec,
    project::load_project,
    prove::{LawProofStatus, prove_core_laws_with_z3},
};
use std::{collections::BTreeMap, fmt::Write as _, path::Path};

const SEED: u64 = 0x5eed_0005_0002;
const PRELUDE: &str = "fn ident<T>(x: T) -> T { x }\n";
const COUNT: usize = 320;

fn expression(index: usize, seed: u64) -> String {
    let a = seed % 251;
    let b = (seed >> 16) % 239 + 1;
    let n = if (seed >> 48) & 1 == 0 {
        format!("(-{a})")
    } else {
        a.to_string()
    };
    let d = if (seed >> 48) & 2 == 0 {
        format!("(-{b})")
    } else {
        b.to_string()
    };
    match index % 16 {
        0 => format!("(340282366920938463463374607431768211456 + {a}) * {n}"),
        1 => format!("let x: U8 = {a}; U8::wrapping_add(x,{b})"),
        2 => format!("let x: U64 = {a}; U8::to_int(U64::to_u8(x)) + {n}"),
        3 => format!("({n} / {d}, {n} % {d})"),
        4 => format!("let x: I64 = {n}; (I64::checked_div(x,{d}), I64::checked_rem(x,{d}))"),
        5 => format!("let x = {a}; let x = x + {b}; ident(x)"),
        6 => format!("match Option::Some({n}) {{ Option::Some(x) => x + {b}, Option::None => 0 }}"),
        7 => format!("let x: U32 = {a}; U32::to_int(ident(x))"),
        8 => format!("let k: U8 = {a}; let m = Map::insert(Map::empty(),k,{b}); Map::get(m,k)"),
        9 => format!("let k: U64 = {a}; Set::contains(Set::insert(Set::empty(),k),{b})"),
        10 => format!("let a: U8 = {a}; U8::checked_mul(a,{b})"),
        11 => format!("let a: U256 = {a}; U256::to_int(a + {b})"),
        12 => format!("let x: U16 = {b}; U16::to_int(x) + {n}"),
        13 => format!("Int::checked_div({n},0)"),
        14 => format!("let x: U8 = {a}; x + 255"),
        _ => format!("({n} / {d}) * {d} + {n} % {d} == {n}"),
    }
}

fn hosted(spec: &CoreProgram, func: &str, src: &str) -> EvalOutcome {
    eval_fn_with_coverage(spec, func, vec![Val::Str(src.to_owned())], &BTreeMap::new()).0
}

fn check(spec: &CoreProgram, src: &str, valid: bool) {
    let expected = match elaborate_spec(src) {
        Ok(_) => {
            assert!(valid, "unexpected acceptance: {src}");
            Val::Ok(Box::new(Val::Str("ok".into())))
        }
        Err(e) => {
            assert!(!valid, "{src}: {e}");
            Val::Err(Box::new(Val::Str(
                e.refusal_code().expect("static refusal").into(),
            )))
        }
    };
    assert_eq!(
        hosted(spec, "check_kayo_source", src),
        EvalOutcome::Finished(expected),
        "{src}"
    );
}

fn oracle(spec: &CoreProgram, src: &str) -> CanonicalOutcome {
    match hosted(spec, "eval_kayo_source", src) {
        EvalOutcome::Finished(Val::Ok(v)) => {
            if let Val::Str(value) = *v {
                CanonicalOutcome::Finished { value }
            } else {
                panic!("{src}")
            }
        }
        EvalOutcome::Finished(Val::Err(v)) => {
            if let Val::Str(code) = *v {
                CanonicalOutcome::Refused {
                    phase: RefusalPhase::Runtime,
                    code,
                }
            } else {
                panic!("{src}")
            }
        }
        out => panic!("unexpected interpreter outcome {out:?}: {src}"),
    }
}

#[test]
fn seeded_backend_and_proof_parity() {
    let spec = load_project(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec/kayo.toml"),
    )
    .expect("spec")
    .core;
    let mut seed = SEED;
    let mut batch = PRELUDE.to_owned();
    let mut inputs = Vec::new();
    let mut laws = String::new();
    let negatives = [
        "let k: U8 = 1; Set::contains(Set::insert(Set::empty(), k), Int::to_u64(1))",
        "let k: U8 = 1; Map::get(Map::insert(Map::empty(), k, 1), Int::to_u64(1))",
        "let k: Int = 1; k & 1",
        "let k: U8 = 1; k + Int::to_u64(1)",
    ];
    for i in 0..COUNT {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let mut expr = expression(i, seed);
        if i % 32 == 31 {
            expr = format!("!({expr})");
        }
        let test = format!("test p{i} {{ {expr} }}\n");
        let src = format!("{PRELUDE}{test}");
        let bad = (i % 4 == (i / 16) % 4).then(|| {
            format!(
                "{PRELUDE}test p{i} {{ let _ = {{ {expr} }}; {} }}",
                negatives[(i / 4) % negatives.len()]
            )
        });
        if i % 16 == 15 {
            writeln!(laws, "law prop{i}: {expr};").expect("write law");
        }
        inputs.push((src, bad));
        batch.push_str(&test);
    }
    let core = elaborate_spec(&batch).expect("shared declarations");
    let legs = [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean];
    let (rows, expected) = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for chunk in inputs.chunks(COUNT / 8) {
            workers.push(scope.spawn(|| {
                chunk
                    .iter()
                    .map(|(src, mutation)| {
                        check(&spec, src, true);
                        if let Some(bad) = mutation {
                            check(&spec, bad, false);
                        }
                        let expected = oracle(&spec, src);
                        assert_eq!(
                            evaluate_leg(CompareLeg::Symbolic, src),
                            expected,
                            "seed {SEED} symbolic: {src}"
                        );
                        (src, expected)
                    })
                    .collect::<Vec<_>>()
            }));
        }
        let rows = compare_core_all_tests(&core, &legs);
        let expected: Vec<_> = workers
            .into_iter()
            .flat_map(|w| w.join().expect("self-hosted worker"))
            .collect();
        (rows, expected)
    });
    assert_eq!(rows.len(), COUNT);
    for ((name, outcomes), (src, value)) in rows.iter().zip(&expected) {
        for leg in legs {
            assert_eq!(outcomes[&leg], *value, "seed {SEED} {name} {leg:?}: {src}");
        }
    }
    let report =
        prove_core_laws_with_z3(&elaborate_spec(&laws).expect("generated laws")).expect("Z3");
    assert_eq!((report.proved, report.refuted), (COUNT / 32, COUNT / 32));
    for law in report.laws {
        if law.status == LawProofStatus::Proved {
            let i = law.name[4..].parse::<usize>().expect("case index");
            assert_eq!(
                rows[i].1[&CompareLeg::CoreEval],
                CanonicalOutcome::Finished {
                    value: "bool(true)".into()
                },
                "{}",
                expected[i].0
            );
        }
    }
}
