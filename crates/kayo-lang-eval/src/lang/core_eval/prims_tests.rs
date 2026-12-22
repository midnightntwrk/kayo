//! `CoreEval` routes partial integer primitives through `val::prims` without host panics.

use super::{EvalOutcome, eval_fn_with_coverage};
use crate::lang::core_ir::{BinOp, BuiltinOp, IntWidth};
use crate::lang::u256::KayoU256;
use crate::lang::val::prims::{self, PrimOp, codes};
use crate::lang::val::{CodeInterner, KayoOut, KayoRun, Val};
use kayo_native_rt::KayoInt;
use std::collections::BTreeMap;
use std::fmt::Write as _;

const WIDTHS: [(IntWidth, &str); 7] = [
    (IntWidth::U8, "U8"),
    (IntWidth::U16, "U16"),
    (IntWidth::U32, "U32"),
    (IntWidth::U64, "U64"),
    (IntWidth::I64, "I64"),
    (IntWidth::U256, "U256"),
    (IntWidth::Int, "Int"),
];

fn source() -> String {
    let mut src = String::new();
    for op in PrimOp::ALL {
        for (w, t) in WIDTHS {
            if !op.admits(w) {
                continue;
            }
            let body = op.symbol().map_or_else(
                || format!("{t}::{}(a, b)", op.name()),
                |s| format!("a {s} b"),
            );
            let _ = writeln!(
                src,
                "fn f_{}_{t}(a: {t}, b: {t}) -> {t} {{ {body} }}",
                op.name()
            );
        }
    }
    src
}

fn values(w: IntWidth) -> Vec<Val> {
    let small = [0i128, 1, 2, 7, 63, 64, 65, 255, 256, 300];
    match w {
        IntWidth::U256 => small
            .iter()
            .filter_map(|n| KayoU256::from_i128(*n))
            .chain([KayoU256::MAX])
            .map(Val::U256)
            .collect(),
        IntWidth::Int => small
            .iter()
            .chain(&[-1, i128::from(i64::MIN)])
            .map(|n| Val::Z(KayoInt::from_i128(*n)))
            .collect(),
        IntWidth::I64 => small
            .iter()
            .chain(&[-1, -64, i128::from(i64::MIN), i128::from(i64::MAX)])
            .map(|n| Val::Int(w, *n))
            .collect(),
        _ => {
            let max = crate::lang::val::mask_width(w, -1);
            small
                .iter()
                .chain(&[max])
                .filter(|n| **n <= max)
                .map(|n| Val::Int(w, *n))
                .collect()
        }
    }
}

fn builtin(op: PrimOp, w: IntWidth) -> Option<BuiltinOp> {
    Some(match op {
        PrimOp::WrappingAdd => BuiltinOp::IntWrappingAdd(w),
        PrimOp::WrappingSub => BuiltinOp::IntWrappingSub(w),
        PrimOp::WrappingMul => BuiltinOp::IntWrappingMul(w),
        PrimOp::TruncDiv => BuiltinOp::IntTruncDiv(w),
        PrimOp::TruncRem => BuiltinOp::IntTruncRem(w),
        _ => return None,
    })
}

#[test]
fn core_eval_matches_the_guarded_table_on_every_width_and_boundary() {
    let core = crate::lang::elaborate_spec(&source()).expect("primitive program");
    let hooks = BTreeMap::new();
    let mut interner = CodeInterner::new();
    let mut checked = 0usize;
    for op in PrimOp::ALL {
        for (w, t) in WIDTHS {
            if !op.admits(w) {
                continue;
            }
            let vals = values(w);
            for a in &vals {
                for b in &vals {
                    let expected = match (op.binop(), builtin(op, w)) {
                        (Some(bop), _) => prims::eval_binop(bop, a, b),
                        (None, Some(bi)) => prims::eval_builtin(bi, &[a.clone(), b.clone()]),
                        (None, None) => None,
                    }
                    .expect("table covers the admitted primitive");
                    let f = format!("f_{}_{t}", op.name());
                    let (out, _, _) =
                        eval_fn_with_coverage(&core, &f, vec![a.clone(), b.clone()], &hooks);
                    assert_eq!(
                        out.to_kayo_run(&mut interner),
                        KayoRun::Done(expected),
                        "{f}({a:?}, {b:?})"
                    );
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 1000, "{checked}");
}

#[test]
fn partial_primitives_refuse_instead_of_panicking() {
    let i64_min = Val::Int(IntWidth::I64, i128::from(i64::MIN));
    let neg1 = Val::Int(IntWidth::I64, -1);
    let cases = [
        (
            BinOp::Div,
            Val::Int(IntWidth::U8, 7),
            Val::Int(IntWidth::U8, 0),
            KayoOut::Fail(codes::DIV_ZERO),
        ),
        (
            BinOp::Rem,
            Val::Int(IntWidth::U64, 7),
            Val::Int(IntWidth::U64, 0),
            KayoOut::Fail(codes::MOD_ZERO),
        ),
        (
            BinOp::Div,
            i64_min.clone(),
            neg1.clone(),
            KayoOut::Fail(codes::I64_MIN_DIV_NEG1),
        ),
        (
            BinOp::Rem,
            i64_min.clone(),
            neg1.clone(),
            KayoOut::Ok(Val::Int(IntWidth::I64, 0)),
        ),
        (
            BinOp::Shl,
            Val::Int(IntWidth::U8, 1),
            Val::Int(IntWidth::U8, 8),
            KayoOut::Ok(Val::Int(IntWidth::U8, 0)),
        ),
        (
            BinOp::Shr,
            i64_min,
            Val::Int(IntWidth::I64, 200),
            KayoOut::Ok(Val::Int(IntWidth::I64, -1)),
        ),
        (
            BinOp::Shl,
            neg1,
            Val::Int(IntWidth::I64, -5),
            KayoOut::Ok(Val::Int(IntWidth::I64, -1)),
        ),
        (
            BinOp::Shl,
            Val::U256(KayoU256::ONE),
            Val::U256(KayoU256::MAX),
            KayoOut::Ok(Val::U256(KayoU256::ZERO)),
        ),
        (
            BinOp::Div,
            Val::Z(KayoInt::from_i128(-7)),
            Val::Z(KayoInt::from_i128(2)),
            KayoOut::Ok(Val::Z(KayoInt::from_i128(-4))),
        ),
    ];
    for (op, a, b, expected) in cases {
        assert_eq!(
            prims::eval_binop(op, &a, &b),
            Some(expected),
            "{op:?} {a:?} {b:?}"
        );
    }
}

#[test]
fn binary_operands_evaluate_strictly_left_to_right() {
    let core = crate::lang::elaborate_spec(
        "fn l(a: U8) -> U8 { (a / 0) + (255 + a) }\nfn r(a: U8) -> U8 { (255 + a) + (a / 0) }",
    )
    .expect("program");
    let hooks = BTreeMap::new();
    let run = |f: &str| eval_fn_with_coverage(&core, f, vec![Val::Int(IntWidth::U8, 1)], &hooks).0;
    assert_eq!(run("l"), EvalOutcome::Refused("div-by-zero".into()));
    assert_eq!(run("r"), EvalOutcome::Refused("int-overflow".into()));
}
