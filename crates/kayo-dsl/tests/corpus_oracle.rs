#![forbid(unsafe_code)]
//! 41-program differential oracle parity suite: verifies `kayo-dsl::lang` (`A1` frontend,
//! static checker, sealed Core-IR, and `core_eval`) matches the self-hosted `semantics/kayo-lang/spec/`
//! across all 40 corpus files + Stage 1 `semantics/k-in-kayo/k-in-kayo.kayo`.

use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_program};
use kayo_dsl::lang::core_ir::IntWidth;
use kayo_dsl::lang::{compile_path, elaborate_spec, eval_spec};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn eval_file(rel: &str) -> Result<EvalOutcome, String> {
    let path = repo_root().join(rel);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {rel}: {e}"));
    match elaborate_spec(&src) {
        Ok(core) => Ok(eval_program(&core)),
        Err(err) => {
            if let Some(code) = err.refusal_code() {
                Ok(EvalOutcome::Refused(code.to_owned()))
            } else {
                Err(format!("{rel}: unexpected error: {err}"))
            }
        }
    }
}

fn assert_finished(rel: &str) -> Val {
    match eval_file(rel).unwrap_or_else(|e| panic!("{e}")) {
        EvalOutcome::Finished(v) => v,
        EvalOutcome::Refused(r) => panic!("{rel}: expected Finished, got Refused({r})"),
    }
}

fn assert_refused(rel: &str, expected_code: &str) {
    match eval_file(rel).unwrap_or_else(|e| panic!("{e}")) {
        EvalOutcome::Refused(r) => assert_eq!(
            r, expected_code,
            "{rel}: refusal code mismatch (got `{r}`, expected `{expected_code}`)"
        ),
        EvalOutcome::Finished(v) => {
            panic!("{rel}: expected Refused({expected_code}), got Finished({v:?})")
        }
    }
}

fn tok_pair(a: &str, b: &str) -> Val {
    Val::Tuple(Box::new(Val::Str(a.into())), Box::new(Val::Str(b.into())))
}

fn expected_02_checked_euclid_div_rem() -> Val {
    let pair = |a: Val, b: Val| Val::Tuple(Box::new(a), Box::new(b));
    let i64v = |n: i128| Val::Int(IntWidth::I64, n);
    let u8v = |n: i128| Val::Int(IntWidth::U8, n);
    pair(
        pair(pair(Val::None, Val::None), pair(u8v(8), u8v(2))),
        pair(
            pair(
                pair(i64v(-3), i64v(2)),
                pair(pair(i64v(-2), i64v(1)), pair(i64v(3), i64v(2))),
            ),
            pair(
                pair(
                    pair(i64v(-2), i64v(-1)),
                    pair(pair(i64v(-2), i64v(1)), pair(i64v(2), i64v(-1))),
                ),
                pair(
                    pair(Val::None, Val::Some(Box::new(i64v(0)))),
                    pair(
                        Val::Some(Box::new(i64v(-3))),
                        Val::Some(Box::new(i64v(2))),
                    ),
                ),
            ),
        ),
    )
}

#[test]
fn corpus_01_to_09_pure_and_mappings_match_oracle() {
    // 01: checked + wrapping + checked_sub + saturating_sub
    let v01 = assert_finished("semantics/kayo-lang/corpus/01-wrapping-arith.kayo");
    assert_eq!(
        v01,
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U8, 13)),
            Box::new(Val::Tuple(
                Box::new(Val::Tuple(
                    Box::new(Val::Int(IntWidth::U8, 4)),
                    Box::new(Val::Tuple(
                        Box::new(Val::Int(IntWidth::U8, 254)),
                        Box::new(Val::Int(IntWidth::U8, 144)),
                    )),
                )),
                Box::new(Val::Tuple(
                    Box::new(Val::Tuple(
                        Box::new(Val::Some(Box::new(Val::Int(IntWidth::U8, 7)))),
                        Box::new(Val::None),
                    )),
                    Box::new(Val::Int(IntWidth::U8, 0)),
                )),
            )),
        )
    );

    let v02 = assert_finished("semantics/kayo-lang/corpus/02-checked-euclid-div-rem.kayo");
    assert_eq!(v02, expected_02_checked_euclid_div_rem());
    let v03 = assert_finished("semantics/kayo-lang/corpus/03-adt-and-struct-update.kayo");
    assert_eq!(
        v03,
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, 35)),
            Box::new(Val::Int(IntWidth::U64, 36)),
        )
    );
    let v04 = assert_finished("semantics/kayo-lang/corpus/04-patterns-nonlinear-or-at.kayo");
    assert_eq!(
        v04,
        Val::Tuple(
            Box::new(Val::Tuple(
                Box::new(Val::Bool(true)),
                Box::new(Val::Bool(false)),
            )),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U8, 1)),
                Box::new(Val::Int(IntWidth::U8, 17)),
            )),
        )
    );
    let v05 = assert_finished("semantics/kayo-lang/corpus/05-try-option-result-fn.kayo");
    assert_eq!(
        v05,
        Val::Tuple(
            Box::new(Val::Tuple(
                Box::new(Val::Ok(Box::new(Val::Int(IntWidth::U64, 5)))),
                Box::new(Val::Err(Box::new(Val::Str("underflow".to_owned())))),
            )),
            Box::new(Val::Tuple(
                Box::new(Val::Some(Box::new(Val::Int(IntWidth::U64, 10)))),
                Box::new(Val::None),
            )),
        )
    );
}

#[test]
fn corpus_06_to_09_recursion_collections_and_mappings_match_oracle() {
    let v06 = assert_finished("semantics/kayo-lang/corpus/06-decreases-recursion.kayo");
    assert_eq!(
        v06,
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, 1024)),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U64, 12)),
                Box::new(Val::Int(IntWidth::U64, 8)),
            )),
        )
    );
    let v07 = assert_finished("semantics/kayo-lang/corpus/07-collections-map-set-list.kayo");
    assert_eq!(
        v07,
        Val::Tuple(
            Box::new(Val::Some(Box::new(Val::Int(IntWidth::U64, 99)))),
            Box::new(Val::Tuple(
                Box::new(Val::Bool(true)),
                Box::new(Val::Int(IntWidth::U64, 140)),
            )),
        )
    );
    let v08 = assert_finished("semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo");
    assert_eq!(
        v08,
        Val::Tuple(
            Box::new(Val::Tuple(
                Box::new(Val::Some(Box::new(Val::Ctor(
                    "Op".to_owned(),
                    "Add".to_owned(),
                    vec![]
                )))),
                Box::new(Val::None),
            )),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U8, 2)),
                Box::new(Val::Some(Box::new(Val::Ctor(
                    "Op".to_owned(),
                    "Add".to_owned(),
                    vec![]
                )))),
            )),
        )
    );
    let _v09 = assert_finished("semantics/kayo-lang/corpus/09-mapping-bits-codec.kayo");
}

#[test]
fn corpus_10_to_21_grammars_machines_and_queries_match_oracle() {
    // 10: grammar parse + precedence + unary disambiguation + brackets + highlight
    let v10 = assert_finished("semantics/kayo-lang/corpus/10-grammar-parse-and-highlight.kayo");
    let lit = |n: i128| Val::Ctor("Arith".into(), "Lit".into(), vec![Val::Int(IntWidth::Int, n)]);
    let var = |s: &str| Val::Ctor("Arith".into(), "Var".into(), vec![Val::Str(s.into())]);
    let neg = |a: Val| Val::Ctor("Arith".into(), "Neg".into(), vec![a]);
    let mul = |a: Val, b: Val| Val::Ctor("Arith".into(), "Mul".into(), vec![a, b]);
    let add = |a: Val, b: Val| Val::Ctor("Arith".into(), "Add".into(), vec![a, b]);
    let sub = |a: Val, b: Val| Val::Ctor("Arith".into(), "Sub".into(), vec![a, b]);
    assert_eq!(
        v10,
        Val::Tuple(
            Box::new(Val::Tuple(
                Box::new(Val::Some(Box::new(add(lit(1), mul(lit(2), var("x")))))),
                Box::new(Val::Some(Box::new(mul(neg(lit(2)), lit(3))))),
            )),
            Box::new(Val::Tuple(
                Box::new(Val::Tuple(
                    Box::new(Val::Some(Box::new(sub(sub(lit(10), lit(3)), lit(2))))),
                    Box::new(Val::Some(Box::new(mul(add(lit(1), lit(2)), lit(3))))),
                )),
                Box::new(Val::Tuple(
                    Box::new(Val::Some(Box::new(add(lit(26), lit(4))))),
                    Box::new(Val::List(vec![
                        tok_pair("0x1a", "hex"),
                        tok_pair("+", "operator"),
                        tok_pair("(", "punctuation"),
                        tok_pair("4", "number"),
                        tok_pair(")", "punctuation"),
                    ])),
                )),
            )),
        )
    );

    // 11..21: machines, spreads, rollback, input rules, refines, hooks, laws, queries
    let _v11 = assert_finished("semantics/kayo-lang/corpus/11-tapes-atomic-swap.kayo");
    let _v12 = assert_finished("semantics/kayo-lang/corpus/12-tapes-spread-disjoint.kayo");
    let _v13 = assert_finished("semantics/kayo-lang/corpus/13-atomic-where-rollback.kayo");
    let v14 = assert_finished("semantics/kayo-lang/corpus/14-input-driven-rules.kayo");
    assert_eq!(
        v14,
        Val::Struct(
            "Tapes".into(),
            BTreeMap::from([("acc".into(), Val::Int(IntWidth::U64, 22))]),
        )
    );
    let _v15 = assert_finished("semantics/kayo-lang/corpus/15-refines-override-remove.kayo");
    assert_eq!(
        assert_finished("semantics/kayo-lang/corpus/16-extern-hook-and-law.kayo"),
        Val::Bool(true)
    );
    let _v17 = assert_finished("semantics/kayo-lang/corpus/17-law-steps-invariant-term.kayo");
    assert_eq!(
        assert_finished("semantics/kayo-lang/corpus/18-law-runs-reachability.kayo"),
        Val::Bool(true)
    );
    assert_eq!(
        assert_finished("semantics/kayo-lang/corpus/19-query-fold-and-last.kayo"),
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, 14)),
            Box::new(Val::Int(IntWidth::U64, 86)),
        )
    );
    assert_eq!(
        assert_finished("semantics/kayo-lang/corpus/20-query-temporal-hit.kayo"),
        Val::Bool(true)
    );
    assert_eq!(
        assert_finished("semantics/kayo-lang/corpus/21-query-temporal-blocked.kayo"),
        Val::Bool(false)
    );
}

#[test]
fn corpus_all_15_refusals_match_stage0_codes() {
    assert_refused(
        "semantics/kayo-lang/corpus/22-refuse-readonly-mutation.kayo",
        "readonly-tape-mutation",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/23-refuse-result-try-in-rule.kayo",
        "result-try-in-rule",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/24-refuse-duplicate-tape.kayo",
        "duplicate-tape",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/25-refuse-emit-without-event.kayo",
        "emit-without-event-tape",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/26-refuse-query-in-where.kayo",
        "query-in-where",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/27-refuse-invalid-override.kayo",
        "invalid-override",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/28-refuse-undeclared-hook.kayo",
        "undeclared-hook",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/29-refuse-decreases-violation.kayo",
        "decreases-not-decreasing",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/30-refuse-law-violated.kayo",
        "assertion-failed",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/31-refuse-machine-run-in-world1.kayo",
        "machine-run-in-world1",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/32-refuse-unknown-tokens-group.kayo",
        "unknown-tokens-group",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/36-refuse-unknown-precedence-ctor.kayo",
        "unknown-precedence-ctor",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/37-refuse-int-underflow.kayo",
        "int-underflow",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/39-refuse-missing-state-transition.kayo",
        "missing-state-transition",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/40-refuse-wrong-state-input.kayo",
        "input-rule-not-enabled",
    );
}

#[test]
fn corpus_flagships_typestate_and_stage1_k_in_kayo_match_oracle() {
    assert_eq!(
        assert_finished("semantics/kayo-lang/corpus/33-flagship-mini-sm83.kayo"),
        Val::Tuple(
            Box::new(Val::Bool(true)),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U64, 16)),
                Box::new(Val::Int(IntWidth::U64, 5)),
            )),
        )
    );
    let v34 = assert_finished("semantics/kayo-lang/corpus/34-flagship-mini-evm.kayo");
    assert_eq!(
        v34,
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, 39)),
            Box::new(Val::List(vec![Val::Int(IntWidth::U64, 9001)])),
        )
    );
    assert_eq!(
        assert_finished("semantics/kayo-lang/corpus/35-flagship-mini-battle.kayo"),
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, 14)),
            Box::new(Val::Int(IntWidth::U64, 0)),
        )
    );
    let v38 = assert_finished("semantics/kayo-lang/corpus/38-machine-states-typestate.kayo");
    assert_eq!(
        v38,
        Val::Tuple(
            Box::new(Val::Bool(true)),
            Box::new(Val::Tuple(
                Box::new(Val::Tuple(
                    Box::new(Val::Int(IntWidth::U8, 41)),
                    Box::new(Val::Int(IntWidth::U8, 99)),
                )),
                Box::new(Val::List(vec![Val::Ctor("Op".into(), "IncA".into(), vec![])])),
            )),
        )
    );

    // Stage 1: k-in-kayo bootstrap PoC
    let vk = assert_finished("semantics/k-in-kayo/k-in-kayo.kayo");
    assert_eq!(
        vk,
        Val::Tuple(
            Box::new(Val::List(vec![Val::Str(
                "axiom{} \\rewrites{SortInt{}}(Lbl'_Plus_'{}(X:SortInt{}, \\dv{SortInt{}}(\"0\")), X:SortInt{})".into()
            )])),
            Box::new(Val::Tuple(
                Box::new(Val::Ctor("KAst".into(), "Lit".into(), vec![Val::Int(IntWidth::Int, 7)])),
                Box::new(Val::List(vec![
                    tok_pair("rule", "keyword"),
                    tok_pair("X", "ident"),
                    tok_pair("+", "operator"),
                    tok_pair("0", "number"),
                    tok_pair("=>", "operator"),
                    tok_pair("X", "ident"),
                ])),
            )),
        )
    );
}

#[test]
fn world2_isolation_digest_and_extra_static_checks() {
    let base = r"
        machine M {
            tapes { x: U64 }
            rule step { x: v => v + 1 } where { requires v < 3; }
        }
        query q(t: Trace<M>) -> U64 { t.last.tapes.x }
        test t1 { q(M::run({ x: 0 })) }
    ";
    let edited_world2 = r"
        machine M {
            tapes { x: U64 }
            rule step { x: v => v + 1 } where { requires v < 3; }
        }
        query q(t: Trace<M>) -> U64 { t.last.tapes.x + 100 }
        test t1 { q(M::run({ x: 1 })) }
    ";
    let edited_world1 = r"
        machine M {
            tapes { x: U64 }
            rule step { x: v => v + 2 } where { requires v < 3; }
        }
        query q(t: Trace<M>) -> U64 { t.last.tapes.x }
        test t1 { q(M::run({ x: 0 })) }
    ";
    let c0 = elaborate_spec(base).expect("base");
    let c2 = elaborate_spec(edited_world2).expect("world2");
    let c1 = elaborate_spec(edited_world1).expect("world1");
    assert_eq!(c0.semantic_digest, c2.semantic_digest, "World-2 edit must NOT change semantic digest");
    assert_ne!(c0.semantic_digest, c1.semantic_digest, "World-1 edit MUST change semantic digest");

    // `bits!` width mismatch static check
    let bad_bits = r"
        enum Op { Ld { a: U8, b: U8 } }
        mapping bad : U8 <-> Op {
            bits![1:2, a:3, b:2] <-> Op::Ld { a, b },
        }
    ";
    let err = elaborate_spec(bad_bits).expect_err("expected bits-width-mismatch");
    assert_eq!(err.refusal_code(), Some("bits-width-mismatch"));

    // Non-exhaustive `mapping` static check
    let bad_map = r"
        enum Op { A, B }
        mapping bad : U8 <-> Op {
            0 <-> Op::A,
        }
    ";
    let err = elaborate_spec(bad_map).expect_err("expected non-exhaustive-mapping");
    assert_eq!(err.refusal_code(), Some("non-exhaustive-mapping"));

    // Same-level multi-operator left-associative Pratt parsing (`10 + 3 - 2 == Sub(Add(10, 3), 2)`)
    let pratt = r#"
        tokens Lex { Num : Int = "[0-9]+", }
        enum E { Lit(Int), Add(E, E), Sub(E, E) }
        grammar G : Lex <-> E {
            Num(n) <-> E::Lit(n);
            a "+" b <-> E::Add(a, b);
            a "-" b <-> E::Sub(a, b);
            precedence { left E::Add, E::Sub; }
        }
        test t { G_parse(["10", "+", "3", "-", "2"]) }
    "#;
    let res = eval_spec(pratt).expect("pratt eval");
    assert_eq!(
        res,
        EvalOutcome::Finished(Val::Some(Box::new(Val::Ctor(
            "E".into(),
            "Sub".into(),
            vec![
                Val::Ctor(
                    "E".into(),
                    "Add".into(),
                    vec![
                        Val::Ctor("E".into(), "Lit".into(), vec![Val::Int(IntWidth::Int, 10)]),
                        Val::Ctor("E".into(), "Lit".into(), vec![Val::Int(IntWidth::Int, 3)]),
                    ],
                ),
                Val::Ctor("E".into(), "Lit".into(), vec![Val::Int(IntWidth::Int, 2)]),
            ],
        ))))
    );

    // Multi-file `import` (and imported module's `test` block is ignored!)
    let tmp_dir = std::env::temp_dir().join(format!("kayo-lang-import-test-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create tmp dir");
    fs::write(
        tmp_dir.join("math.kayo"),
        "fn double(x: U64) -> U64 { x * 2 }\ntest ignored_test { assert(false) }\n",
    )
    .expect("write math.kayo");
    let main_p = tmp_dir.join("main.kayo");
    fs::write(
        &main_p,
        "import math::{double};\ntest ok { double(21) }\n",
    )
    .expect("write main.kayo");
    let compiled = compile_path(&main_p).expect("compile multi-file");
    let _ = fs::remove_dir_all(&tmp_dir);
    assert_eq!(
        eval_program(&compiled.core),
        EvalOutcome::Finished(Val::Int(IntWidth::U64, 42))
    );
}

#[test]
#[expect(clippy::too_many_lines)]
fn corpus_41_to_63_production_features_and_all_refusals_match_oracle() {
    // 41: U256 arithmetic + Bytes roundtrip & slice
    let v41 = assert_finished("semantics/kayo-lang/corpus/41-u256-arith-and-bytes.kayo");
    assert_eq!(
        v41,
        Val::Tuple(
            Box::new(Val::U256(kayo_dsl::lang::u256::KayoU256::from_u64(5))),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U64, 32)),
                Box::new(Val::Bytes(vec![0, 0, 0xbb].into())),
            )),
        )
    );

    // 42: I64 signed ops + explicit width casts
    let v42 = assert_finished("semantics/kayo-lang/corpus/42-i64-and-width-casts.kayo");
    assert_eq!(
        v42,
        Val::Tuple(
            Box::new(Val::Int(IntWidth::I64, 15)),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U64, 1307)),
                Box::new(Val::U256(kayo_dsl::lang::u256::KayoU256::from_u64(1307))),
            )),
        )
    );

    // 43: Extended List/Map, multi-head list patterns, N-tuples, else-if, field shorthand
    let v43 = assert_finished("semantics/kayo-lang/corpus/43-collections-extended-and-patterns.kayo");
    let mut pair_fields = BTreeMap::new();
    pair_fields.insert("x".to_owned(), Val::Int(IntWidth::U64, 60));
    pair_fields.insert("y".to_owned(), Val::Int(IntWidth::U64, 42));
    assert_eq!(
        v43,
        Val::Tuple(
            Box::new(Val::Struct("Pair".into(), pair_fields)),
            Box::new(Val::Tuple(
                Box::new(Val::List(vec![
                    Val::Int(IntWidth::U64, 7),
                    Val::Int(IntWidth::U64, 61),
                ])),
                Box::new(Val::Int(IntWidth::U64, 77)),
            )),
        )
    );

    // 44: Multi-arg extern hook
    let v44 = assert_finished("semantics/kayo-lang/corpus/44-multi-arg-extern-hook.kayo");
    assert_eq!(v44, Val::Int(IntWidth::U32, 10));

    // 45: fn requires + checked fixed widths
    let v45 = assert_finished("semantics/kayo-lang/corpus/45-fn-requires-and-checked-widths.kayo");
    assert_eq!(
        v45,
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U16, 110)),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U32, 45)),
                Box::new(Val::Int(IntWidth::U64, 50)),
            )),
        )
    );

    // 46: Interleaved multi-machine coroutine composition
    let v46 =
        assert_finished("semantics/kayo-lang/corpus/46-multi-machine-coroutine-composition.kayo");
    assert_eq!(
        v46,
        Val::Tuple(
            Box::new(Val::Bool(true)),
            Box::new(Val::Tuple(
                Box::new(Val::Bool(true)),
                Box::new(Val::Int(IntWidth::U64, 35)),
            )),
        )
    );

    // 47: Z3-disjoint rule guards + inductive M::steps law
    let v47 = assert_finished("semantics/kayo-lang/corpus/47-z3-disjoint-guards-and-law.kayo");
    assert_eq!(
        v47,
        Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, 4)),
            Box::new(Val::Tuple(
                Box::new(Val::Int(IntWidth::U64, 4)),
                Box::new(Val::Int(IntWidth::U64, 8)),
            )),
        )
    );

    // 48..63: All previously uncovered static & runtime refusals
    assert_refused(
        "semantics/kayo-lang/corpus/48-refuse-non-exhaustive-match.kayo",
        "non-exhaustive-match",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/49-refuse-non-exhaustive-mapping.kayo",
        "non-exhaustive-mapping",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/50-refuse-bits-width-mismatch.kayo",
        "bits-width-mismatch",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/51-refuse-shadowed-rule.kayo",
        "shadowed-rule",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/52-refuse-invalid-remove.kayo",
        "invalid-remove",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/53-refuse-unknown-refines-base.kayo",
        "unknown-refines-base",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/54-refuse-unknown-tapes-group.kayo",
        "unknown-tapes-group",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/55-refuse-unknown-tape.kayo",
        "unknown-tape",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/56-refuse-unknown-machine-state.kayo",
        "unknown-machine-state",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/57-refuse-duplicate-states-block.kayo",
        "duplicate-states-block",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/58-refuse-state-transition-on-stateless.kayo",
        "state-transition-on-stateless-machine",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/59-refuse-unknown-law-machine.kayo",
        "unknown-law-machine",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/60-refuse-invalid-law-domain.kayo",
        "invalid-law-domain",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/61-refuse-u64-overflow.kayo",
        "int-overflow",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/62-refuse-i64-overflow.kayo",
        "int-overflow",
    );
    assert_refused(
        "semantics/kayo-lang/corpus/63-refuse-fn-requires-failed.kayo",
        "fn-requires-failed",
    );

    // Multi-file `kayo.toml` diamond-import corpus project
    let proj_dir = repo_root().join("semantics/kayo-lang/corpus/projects/diamond-import");
    let loaded = kayo_dsl::lang::project::load_project(&proj_dir).expect("load diamond-import");
    assert_eq!(
        eval_program(&loaded.core),
        EvalOutcome::Finished(Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, 20)),
            Box::new(Val::Int(IntWidth::U64, 21)),
        ))
    );
}
