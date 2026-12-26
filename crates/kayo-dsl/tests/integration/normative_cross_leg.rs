//! Normative cross-leg semantics, certified LR(1)+TokenDfa grammar, CST node-ID `span_of`,
//! and parser nesting-depth cap regression tests.

use kayo_dsl::lang::backend::Backend as _;
use kayo_dsl::lang::backend::symbolic::SymbolicBackend;
use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, RefusalPhase, evaluate_leg};
use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_program};
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::fmt::parse_kayo_cst as parse_cst;
use kayo_dsl::lang::parser::parse_program;

#[test]
fn fuel_exhaustion_yields_incomplete_never_finished() {
    let src = r"
machine Spin {
    tapes { x: Int }
    rule tick { x: n => n + 1 }
}
test t { Spin::run({ x: 0 }) }
";
    let core = elaborate_spec(src).expect("elaborate Spin");
    assert!(
        matches!(eval_program(&core), EvalOutcome::Incomplete { .. }),
        "CoreEval must return Incomplete on fuel exhaustion, got {:?}",
        eval_program(&core)
    );
    let native_out = evaluate_leg(CompareLeg::Native, src);
    assert!(
        matches!(native_out, CanonicalOutcome::Incomplete { .. }),
        "Native must return Incomplete on fuel exhaustion, got {native_out:?}"
    );
    let sym_out = evaluate_leg(CompareLeg::Symbolic, src);
    assert!(
        matches!(sym_out, CanonicalOutcome::Incomplete { .. }),
        "Symbolic must return Incomplete on fuel exhaustion, got {sym_out:?}"
    );
}

#[test]
fn declaration_order_total_order_agrees_across_legs() {
    let src = r"
enum Key { Z, A }
struct Pair { second: Int, first: Int }

test t {
    let m1 = Map::insert(Map::insert(Map::empty(), Key::A, 2), Key::Z, 1);
    let m2 = Map::insert(
        Map::insert(Map::empty(), new Pair { second: 2, first: 0 }, 20),
        new Pair { second: 1, first: 99 },
        10,
    );
    (Map::entries(m1), Map::entries(m2))
}
";
    let core_out = evaluate_leg(CompareLeg::CoreEval, src);
    let native_out = evaluate_leg(CompareLeg::Native, src);
    let sym_out = evaluate_leg(CompareLeg::Symbolic, src);
    assert_eq!(core_out, native_out, "CoreEval vs Native decl-order");
    assert_eq!(core_out, sym_out, "CoreEval vs Symbolic decl-order");
    let CanonicalOutcome::Finished { value } = core_out else {
        panic!("expected Finished, got {core_out:?}");
    };
    assert!(
        value.contains("tuple(ctor(Key::Z), int(1)), tuple(ctor(Key::A), int(2))"),
        "expected Key::Z before Key::A in declaration order, got: {value}"
    );
    assert!(
        value.contains("first: int(99), second: int(1)}), int(10)"),
        "expected Pair(second=1) before Pair(second=2) in declaration order, got: {value}"
    );
}

#[test]
fn temporal_match_query_clauses_propagate_refusals() {
    let src = r"
machine M {
    tapes { x: Int }
    rule step { x: 0 => 1 }
}
query bad(tr: Trace<M>) -> Int {
    match (tr) {
        [.., s1, mid @ .., s2, ..] where {
            requires (1 / 0) == 0;
        } => 1,
        _ => 0,
    }
}
test t { bad(M::run({ x: 0 })) }
";
    let expected = CanonicalOutcome::Refused {
        code: "div-by-zero".to_owned(),
        phase: RefusalPhase::Runtime,
    };
    assert_eq!(evaluate_leg(CompareLeg::CoreEval, src), expected);
    assert_eq!(evaluate_leg(CompareLeg::Native, src), expected);
    assert_eq!(evaluate_leg(CompareLeg::Symbolic, src), expected);
}

#[test]
fn cst_node_id_span_of_distinguishes_identical_ast_children() {
    let src = r#"
enum CExpr { Num(Int), Add(CExpr, CExpr) }
tokens CalcLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar CalcG : CalcLex <-> CExpr {
    Num(n) <-> CExpr::Num(n);
    a "+" b <-> CExpr::Add(a, b);
    precedence {
        left CExpr::Add;
    }
}
test dup_children {
    match CalcG_parse_cst("10 + 10") {
        Option::Some(cst) => match cst.ast {
            CExpr::Add(a, b) => (span_of(a).start, span_of(a).end, span_of(b).start, span_of(b).end),
            _ => (0, 0, 0, 0),
        },
        Option::None => (0, 0, 0, 0),
    }
}
"#;
    let core = elaborate_spec(src).expect("elaborate CalcG");
    assert_eq!(
        eval_program(&core),
        EvalOutcome::Finished(Val::Tuple(
            Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 0)),
            Box::new(Val::Tuple(
                Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 2)),
                Box::new(Val::Tuple(
                    Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 5)),
                    Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 7)),
                )),
            )),
        ))
    );
}

#[test]
fn grammar_int_token_range_checks_agree_across_legs() {
    let src = r#"
enum ByteAst { Lit(U8) }
tokens ByteLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: U8 = "[0-9]+",
}
grammar ByteG : ByteLex <-> ByteAst {
    Num(n) <-> ByteAst::Lit(n);
}
test t { (ByteG_parse_str("255"), ByteG_parse_str("256")) }
"#;
    let core_out = evaluate_leg(CompareLeg::CoreEval, src);
    let native_out = evaluate_leg(CompareLeg::Native, src);
    let sym_out = evaluate_leg(CompareLeg::Symbolic, src);
    assert_eq!(
        core_out,
        CanonicalOutcome::Finished {
            value: "tuple(some(ctor(ByteAst::Lit(int(255)))), none)".to_owned()
        }
    );
    assert_eq!(core_out, native_out);
    assert_eq!(core_out, sym_out);
}

#[test]
fn parser_and_cst_enforce_nesting_depth_limit() {
    let deep = format!(
        "fn f() -> Int {{ {}1{} }}",
        "(".repeat(300),
        ")".repeat(300)
    );
    assert!(
        parse_program(&deep).is_err(),
        "deeply nested expression must fail cleanly with depth error"
    );
    let cst = parse_cst(&deep);
    assert_eq!(
        cst.arena.full_text(),
        deep,
        "CST builder must remain lossless under deep nesting without stack overflow"
    );
}

#[test]
fn symbolic_fails_closed_on_pattern_expansion_budget_overflow() {
    let src = r"
fn big_or(x: (Int, (Int, (Int, (Int, (Int, (Int, Int))))))) -> Int {
    match x {
        (1 | 2, (1 | 2, (1 | 2, (1 | 2, (1 | 2, (1 | 2, 1 | 2)))))) => 1,
        _ => 0,
    }
}
test t { big_or((1, (1, (1, (1, (1, (1, 1))))))) }
";
    let core = elaborate_spec(src).expect("elaborate big_or");
    let err = SymbolicBackend
        .emit(&core)
        .expect_err("128-alt pattern must fail closed in SymbolicBackend instead of truncating");
    assert!(
        err.to_string().contains("pattern-expansion-limit-exceeded"),
        "unexpected error: {err}"
    );
}
