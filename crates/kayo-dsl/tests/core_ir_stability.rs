#![forbid(unsafe_code)]
//! Semantic stability at the surface-to-core boundary.
use kayo_dsl::lang::{
    backend::{
        lean::emit_batch_lean_spec,
        native::emit_batch_native_lib,
        symbolic::{KoreProfile, emit_kore},
    },
    core_ir::CoreProgram,
    elaborate_spec,
};

fn program(first: &str) -> CoreProgram {
    elaborate_spec(&format!(
        r"
        fn changed(xs: List<U64>) -> List<U64> {{ {first} }}
        fn stable(xs: List<U64>) -> List<U64> {{
            let ys = List::map(xs, |x| x + 1);
            List::filter(ys, |x| x > 2)
        }}
        test run_stable {{ stable([1,2,3]) }}
    "
    ))
    .expect("well-typed test")
}

#[test]
fn formatting_is_absent_from_core() {
    let source = include_str!("../../../semantics/kayo-lang/corpus/64-pipe-and-soacs.kayo");
    let reformatted = format!(
        "// unrelated note\n\n{}",
        source[source.find("fn demo").expect("fixture function")..]
            .replace("let ", "\n    // local binding\n    let    ")
            .replace(" |> ", "\n    |>  ")
            .replace(" = ", "   =  ")
    );
    let before = elaborate_spec(source).expect("original");
    let after = elaborate_spec(&reformatted).expect("reformatted");
    assert_eq!(before.semantic_digest, after.semantic_digest);
    let bytes = serde_json::to_vec(&before).expect("serialize core");
    assert_eq!(
        bytes,
        serde_json::to_vec(&after).expect("serialize formatted core")
    );
    assert!(
        !String::from_utf8(bytes)
            .expect("JSON text")
            .contains("\"span\":")
    );
}

fn emitted(core: &CoreProgram) -> [String; 3] {
    let native = emit_batch_native_lib(core, &[]);
    let lean = emit_batch_lean_spec(core, &[]).expect("Lean emission");
    let kore = emit_kore(core, KoreProfile::Default).expect("KORE emission");
    [native, lean, kore]
}

#[test]
fn fresh_names_are_local_to_each_declaration() {
    let before = program("xs");
    let after = program("List::map(xs, |v| v + 3)");
    assert_ne!(before.semantic_digest, after.semantic_digest);
    assert_eq!(before.fns[1], after.fns[1]);
    for ((a, b), marker) in emitted(&before).into_iter().zip(emitted(&after)).zip([
        "fn __kayo_fn_stable",
        "def __kayo_fn_stable",
        "F'stable",
    ]) {
        let section = |s: String| {
            // KORE interleaves all symbol declarations, then all equations.
            if marker == "F'stable" {
                let lines: Vec<_> = s
                    .lines()
                    .filter(|line| line.contains(marker) || line.contains("'2x"))
                    .collect();
                assert!(
                    lines
                        .iter()
                        .any(|line| line.contains("axiom") && line.contains(marker))
                );
                assert!(lines.iter().any(|line| line.contains("'2x")));
                return lines.join("\n");
            }
            let start = s.find(marker).unwrap_or_else(|| panic!("missing {marker}"));
            let suffix = &s[start..];
            suffix
                .split("endmodule")
                .next()
                .expect("first module")
                .to_owned()
        };
        assert_eq!(section(a), section(b), "{marker}");
    }
}

#[test]
fn explicit_pairs_and_flat_triples_keep_distinct_projections() {
    use kayo_dsl::lang::core_ir::{CoreExpr as E, CoreTy as T, IntWidth};
    let core = elaborate_spec(
        r"
        fn nested(q:(U8, (U8, U8))) -> (U8,U8) { q.1 }
        fn flat(q:(U8,U8,U8)) -> U8 { q.1 }
        fn widen(n:U8) -> U64 { U8::to_u64(n) }
        fn literal() -> U8 { 7 }
    ",
    )
    .expect("tuple projections");
    assert!(matches!(core.fns[0].body.ty(), T::Pair(..)));
    assert!(matches!(&core.fns[1].body,E::Field{base,field,..}
        if field=="0" && matches!(base.as_ref(),E::Field{field,..} if field=="1")));
    assert!(matches!(
        core.fns[2].body,
        E::Coerce {
            src: IntWidth::U8,
            result_ty: T::Int(IntWidth::U64),
            ..
        }
    ));
    assert!(matches!(core.fns[3].body, E::Int(7, T::Int(IntWidth::U8))));
}

#[test]
fn equality_is_local_to_a_pattern() {
    use kayo_dsl::lang::core_ir::{CoreExpr as E, CorePat as P};
    let core = elaborate_spec(
        "fn same(x: U8, p:(U8, U8)) -> Bool { match p { (x,x) => true, _ => false, } }",
    )
    .expect("nonlinear pattern");
    let E::Match { arms, .. } = &core.fns[0].body else {
        panic!("match expected")
    };
    let P::Tuple(a, b) = &arms[0].0 else {
        panic!("pair expected")
    };
    assert!(
        matches!((a.as_ref(),b.as_ref()), (P::Bind(v),P::EqVar(w)) if v==w && v.id!=core.fns[0].params[0].id)
    );
}

#[test]
fn fold_temporaries_cannot_capture_source_names() {
    use kayo_dsl::lang::compare::{
        CanonicalOutcome, CompareLeg, evaluate_leg, lean_toolchain_available,
        resolve_kore_lean_binary,
    };
    let src = r"
        fn add_each(__fold_acc_0: U64, xs: List<U64>) -> List<U64> {
            List::map(xs, |__fold_el_1| __fold_el_1 + __fold_acc_0)
        }
        test check { add_each(3, [1, 2]) }
    ";
    let expected = CanonicalOutcome::Finished {
        value: "list([int(4), int(5)])".into(),
    };
    for leg in CompareLeg::CANONICAL {
        if leg == CompareLeg::Lean && !lean_toolchain_available()
            || leg == CompareLeg::KoreLean && resolve_kore_lean_binary().is_none()
        {
            continue;
        }
        assert_eq!(evaluate_leg(leg, src), expected, "{leg:?}");
    }
}
