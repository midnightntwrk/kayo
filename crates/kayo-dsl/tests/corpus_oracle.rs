#![forbid(unsafe_code)]
//! World-2 edits leave sealed World-1 semantics unchanged.
use kayo_dsl::lang::elaborate_spec;

#[test]
fn world2_isolation_digest() {
    let base =
        "machine M { tapes { x: U64 } rule step { x: v => v + 1 } where { requires v < 3; } }
        query q(t: Trace<M>) -> U64 { t.last.tapes.x }
        test t1 { q(M::run({ x: 0 })) }";
    let world2 = base
        .replace("tapes.x }", "tapes.x + 100 }")
        .replace("x: 0", "x: 1");
    let digest = |src: &str| elaborate_spec(src).expect("sealed").semantic_digest.clone();
    assert_eq!(digest(base), digest(&world2));
    assert_ne!(digest(base), digest(&base.replace("v + 1", "v + 2")));
}
