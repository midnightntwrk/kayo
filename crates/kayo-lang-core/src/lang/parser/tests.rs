//! Parser unit tests for the additive v2 declaration surface.

use super::parse_program;
use crate::lang::ast::{
    BinOp, ConstNatExpr, CrashClause, CrashRuleRef, Expr, GenericParam, IfaceKind, LawBody,
    Program, TopItem, TypeExpr,
};

/// Vignette A: selective cross-package import + `use law_group` + `using ... except`.
const VIGNETTE_A: &str = r#"
// kayo.toml: [dependencies] stdlib = { path = "../stdlib" }
import stdlib::u256::{U256, add_wrapping, mul_wrapping};
use law_group stdlib::u256::ring@"1.0.0";

pub fn mac(a: U256, b: U256, c: U256) -> U256 {
    add_wrapping(mul_wrapping(a, b), c)
}

pub law mac_zero: forall b: U256, c: U256.
    mac(U256::ZERO, b, c) == c
    using ring@"1.0.0" except { mul_distrib };
"#;

/// Vignette B: security-agnostic `abi`, const-`Nat` generic machine, standalone `refinement`.
const VIGNETTE_B: &str = r"
effect BusMem { fn read(addr: U16) -> U8; }

pub abi GbAbi {
    fn rom_len() -> U64;
    rule cycle();
}

pub machine HardwareGb : GbAbi [BusMem] {
    tapes { ..GbDevices, cycles: U64 }
    rule cycle() { /* 1 SM83 instruction */ }
}

pub machine ZkBatchedGb<const N: Nat> : GbAbi [BusMem] {
    tapes { ..GbDevices, cycles: U64 }
    rule cycle() { /* N SM83 instructions */ }
}

refinement ZkRefinesHw : ZkBatchedGb<2> => HardwareGb {
    observes = { cycle };
}
";

/// Vignette C: `law_group` + `premise` + `#[proof_only] relation` + `ChipAbi<32>` +
/// `pub transparent fn` disclosure + `refinement ... using`.
const VIGNETTE_C: &str = r#"
import riscv::rv32im::{Rv32Core};
import fri::verifier::{FriParams, fri_accepts};

law_group hash_ro@"1.0.0" {
    premise poseidon_collision_resistant: forall x: Bytes, y: Bytes.
        poseidon(x) == poseidon(y) ==> x == y;
}

premise fri_algebraic_folding: forall p: FriParams. fri_accepts(p);

#[proof_only] relation trace_ok(c: Rv32Core, t: Trace<32>);

pub abi ChipAbi<const W: Nat> {
    fn io_commit() -> Digest;
    fn witness_trace() -> Trace<W>;
    rule verify();
}

pub machine Rv32Chip : ChipAbi<32> [] { rule verify() { /* ... fri_accepts(...) ... */ } }

pub transparent fn chip_disclosed(c: Rv32Chip) -> (Digest, Digest) {
    (c.io_commit(), poseidon(c.witness_key()))
}

refinement ChipRunsRv32 : Rv32Chip => Rv32Core {
    map      = trace_ok;
    observes = { io_commit };
} using hash_ro@"1.0.0";
"#;

fn parse(src: &str) -> Program {
    parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"))
}

fn parse_err(src: &str) -> String {
    match parse_program(src) {
        Ok(p) => panic!("expected a parse error for:\n{src}\ngot {:?}", p.items),
        Err(e) => e.to_string(),
    }
}

fn nat(n: u64) -> TypeExpr {
    TypeExpr::ConstNat(ConstNatExpr::lit(n).expect("literal fits"))
}

fn named(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::Named(name.to_owned(), args)
}

fn item(prog: &Program, pred: impl Fn(&TopItem) -> bool) -> &TopItem {
    prog.items.iter().find(|i| pred(i)).expect("item present")
}

#[test]
fn vignette_a_selective_import_use_law_group_and_using_except() {
    let prog = parse(VIGNETTE_A);
    let TopItem::Import {
        package,
        module,
        names,
        ..
    } = &prog.items[0]
    else {
        panic!("expected import, got {:?}", prog.items[0]);
    };
    assert_eq!(package.as_deref(), Some("stdlib"));
    assert_eq!(module, "u256");
    assert_eq!(names, &["U256", "add_wrapping", "mul_wrapping"]);

    let TopItem::UseLawGroup(u) = &prog.items[1] else {
        panic!("expected use law_group, got {:?}", prog.items[1]);
    };
    assert_eq!(u.package.as_deref(), Some("stdlib"));
    assert_eq!((u.module.as_str(), u.name.as_str()), ("u256", "ring"));
    assert_eq!(u.version, "1.0.0");

    let TopItem::Law(law) = item(&prog, |i| matches!(i, TopItem::Law(_))) else {
        unreachable!()
    };
    assert_eq!(law.name, "mac_zero");
    assert!(!law.is_premise);
    assert!(matches!(&law.body, LawBody::ForallVal { params, .. } if params.len() == 2));
    assert_eq!(law.using_groups.len(), 1);
    let g = &law.using_groups[0];
    assert_eq!((g.group.as_str(), g.version.as_str()), ("ring", "1.0.0"));
    assert_eq!(g.except, ["mul_distrib"]);
    assert!(
        prog.pub_decls.len() >= 2,
        "`pub fn` and `pub law` are exported"
    );
}

#[test]
fn vignette_b_abi_const_nat_machine_and_standalone_refinement() {
    let prog = parse(VIGNETTE_B);
    let TopItem::Effect(eff) = &prog.items[0] else {
        panic!("expected effect");
    };
    assert_eq!(eff.kind, IfaceKind::Effect);

    let TopItem::Abi(abi) = &prog.items[1] else {
        panic!("expected abi, got {:?}", prog.items[1]);
    };
    assert_eq!(abi.kind, IfaceKind::Abi);
    assert_eq!(abi.name, "GbAbi");
    assert!(abi.generic_params.is_empty());
    assert_eq!(abi.fns.len(), 1);
    assert!(!abi.fns[0].functional);
    assert_eq!(abi.rules.len(), 1);
    assert_eq!(abi.rules[0].name, "cycle");
    assert!(abi.rules[0].params.is_empty() && abi.rules[0].ret_ty.is_none());

    let TopItem::Machine(hw) = &prog.items[2] else {
        panic!("expected machine");
    };
    assert_eq!(hw.ifaces, vec![named("GbAbi", vec![])]);
    assert_eq!(hw.hooks, ["BusMem"]);
    assert!(hw.generic_params.is_empty());

    let TopItem::Machine(zk) = &prog.items[3] else {
        panic!("expected machine");
    };
    assert!(matches!(
        zk.generic_params.as_slice(),
        [GenericParam::ConstNat { name, .. }] if name == "N"
    ));
    assert_eq!(zk.ifaces, vec![named("GbAbi", vec![])]);

    let TopItem::Refinement(r) = &prog.items[4] else {
        panic!("expected refinement, got {:?}", prog.items[4]);
    };
    assert_eq!(r.name, "ZkRefinesHw");
    assert_eq!(r.impl_ty, named("ZkBatchedGb", vec![nat(2)]));
    assert_eq!(r.spec_ty, named("HardwareGb", vec![]));
    assert!(r.map_expr.is_none());
    assert_eq!(r.observes, ["cycle"]);
    assert!(r.allow_undef.is_empty() && r.using_groups.is_empty());
}

#[test]
fn vignette_c_premise_proof_only_relation_transparent_fn_and_refinement_using() {
    let prog = parse(VIGNETTE_C);
    let TopItem::Import {
        package, module, ..
    } = &prog.items[1]
    else {
        panic!("expected import");
    };
    assert_eq!(
        (package.as_deref(), module.as_str()),
        (Some("fri"), "verifier")
    );

    let TopItem::LawGroup(g) = &prog.items[2] else {
        panic!("expected law_group, got {:?}", prog.items[2]);
    };
    assert_eq!((g.name.as_str(), g.version.as_str()), ("hash_ro", "1.0.0"));
    assert_eq!(g.laws.len(), 1);
    assert!(g.laws[0].is_premise);

    let TopItem::Law(prem) = &prog.items[3] else {
        panic!("expected premise");
    };
    assert!(prem.is_premise && prem.using_groups.is_empty());
    assert_eq!(prem.name, "fri_algebraic_folding");

    let TopItem::Relation(rel) = &prog.items[4] else {
        panic!("expected relation, got {:?}", prog.items[4]);
    };
    assert!(rel.proof_only);
    assert_eq!(rel.name, "trace_ok");
    assert_eq!(rel.params[1].ty, TypeExpr::Trace(Box::new(nat(32))));

    let TopItem::Abi(abi) = &prog.items[5] else {
        panic!("expected abi");
    };
    assert!(matches!(
        abi.generic_params.as_slice(),
        [GenericParam::ConstNat { name, .. }] if name == "W"
    ));
    assert_eq!(
        abi.fns[1].ret_ty,
        TypeExpr::Trace(Box::new(named("W", vec![])))
    );

    let TopItem::Machine(chip) = &prog.items[6] else {
        panic!("expected machine");
    };
    assert_eq!(chip.ifaces, vec![named("ChipAbi", vec![nat(32)])]);
    assert!(chip.hooks.is_empty());

    let TopItem::Fn(f) = &prog.items[7] else {
        panic!("expected fn");
    };
    assert!(f.is_transparent && !f.is_partial);
    assert_eq!(f.name, "chip_disclosed");

    let TopItem::Refinement(r) = &prog.items[8] else {
        panic!("expected refinement");
    };
    assert!(matches!(&r.map_expr, Some(Expr::Var(n, _)) if n == "trace_ok"));
    assert_eq!(r.observes, ["io_commit"]);
    assert_eq!(r.using_groups.len(), 1);
    assert_eq!(r.using_groups[0].group, "hash_ro");
    assert!(r.using_groups[0].except.is_empty());
}

#[test]
fn nested_generics_and_const_nat_type_arguments() {
    let prog = parse(
        "fn f(x: List<BitVec<32>>, y: Option<List<U8>>, z: BitVec<N + 1>, w: BitVec<2 * N - 1>) \
         -> Map<U8, List<List<U8>>> { x }",
    );
    let TopItem::Fn(f) = &prog.items[0] else {
        panic!("expected fn");
    };
    assert_eq!(
        f.params[0].ty,
        TypeExpr::List(Box::new(named("BitVec", vec![nat(32)])))
    );
    assert_eq!(
        f.params[1].ty,
        TypeExpr::Option(Box::new(TypeExpr::List(Box::new(TypeExpr::U8))))
    );
    let n = ConstNatExpr::var("N".to_owned());
    let n_plus_1 = n
        .add(&ConstNatExpr::lit(1).expect("lit"))
        .expect("no overflow");
    assert_eq!(
        f.params[2].ty,
        named("BitVec", vec![TypeExpr::ConstNat(n_plus_1)])
    );
    let two_n_minus_1 = n
        .scale(2)
        .and_then(|e| e.sub(&ConstNatExpr::lit(1)?))
        .expect("no overflow");
    assert_eq!(
        f.params[3].ty,
        named("BitVec", vec![TypeExpr::ConstNat(two_n_minus_1)])
    );
    assert_eq!(
        f.ret_ty,
        TypeExpr::Map(
            Box::new(TypeExpr::U8),
            Box::new(TypeExpr::List(Box::new(TypeExpr::List(Box::new(
                TypeExpr::U8
            )))))
        )
    );
    // `N * 2` normalizes like `2 * N`; `N + 0` like `N`.
    let prog2 = parse("fn g(a: BitVec<N * 2 + 0>) -> U8 { 0 }");
    let TopItem::Fn(g) = &prog2.items[0] else {
        panic!("expected fn");
    };
    assert_eq!(
        g.params[0].ty,
        named("BitVec", vec![TypeExpr::ConstNat(n.scale(2).expect("ok"))])
    );
}

#[test]
fn shift_right_is_adjacent_gt_gt() {
    let prog = parse("fn f(a: U8) -> U8 { a >> 2 }");
    let TopItem::Fn(f) = &prog.items[0] else {
        panic!("expected fn");
    };
    assert!(
        matches!(&f.body, Expr::Binary { op: BinOp::Shr, .. }),
        "{:?}",
        f.body
    );
    parse_err("fn f(a: U8) -> U8 { a > > 2 }");
}

#[test]
fn contextual_refinement_field_names_stay_ordinary_identifiers() {
    let prog = parse(
        "struct S { map: U8, observes: U8, allow_undef: U8 }\n\
         fn map(map: U8) -> U8 { let observes = map; let allow_undef = observes; allow_undef }\n\
         fn abi(relation: U8, premise: U8, transparent: U8, using: U8) -> U8 { relation }\n\
         refinement R : A => B { allow_undef = { div_zero }; map = map; }",
    );
    let TopItem::Fn(f) = &prog.items[1] else {
        panic!("expected fn");
    };
    assert_eq!(f.name, "map");
    assert_eq!(f.params[0].name, "map");
    let TopItem::Refinement(r) = &prog.items[3] else {
        panic!("expected refinement");
    };
    assert!(matches!(&r.map_expr, Some(Expr::Var(n, _)) if n == "map"));
    assert_eq!(r.allow_undef, ["div_zero"]);
    assert!(r.observes.is_empty());
}

fn crash_clause(body: &str) -> CrashClause {
    let prog = parse(&format!(
        "refinement R : A => B {{ map = m; crash = {{ {body} }}; }}"
    ));
    let TopItem::Refinement(r) = &prog.items[0] else {
        panic!("expected refinement");
    };
    r.crash.clone().expect("crash clause")
}

fn crash_refs(refs: &[CrashRuleRef]) -> Vec<(&str, &str)> {
    refs.iter()
        .map(|r| (r.tape.as_str(), r.rule.as_str()))
        .collect()
}

#[test]
fn contextual_crash_names_stay_ordinary_identifiers() {
    let prog = parse(
        "struct S { crash: U8, persist: U8, faults: U8, barrier: U8, reboot: U8 }\n\
         fn crash(persist: U8, faults: U8) -> U8 { let barrier = persist; let reboot = faults; let crash = barrier; reboot }\n\
         machine persist { tapes { crash: U8, faults: U8 } states { reboot } rule barrier() { crash: x => x } }\n\
         refinement crash : persist => reboot { observes = { crash, persist, faults, barrier, reboot }; map = crash; }",
    );
    let TopItem::Struct(s) = &prog.items[0] else {
        panic!("expected struct");
    };
    let fields: Vec<_> = s.fields.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(fields, ["crash", "persist", "faults", "barrier", "reboot"]);
    let TopItem::Refinement(r) = &prog.items[3] else {
        panic!("expected refinement");
    };
    assert_eq!(r.name, "crash");
    assert_eq!(r.observes, fields);
    assert!(r.crash.is_none());

    let c = crash_clause("persist = persist.crash; reboot = reboot;");
    assert_eq!(crash_refs(&c.persist), [("persist", "crash")]);
    assert_eq!(c.reboot.as_deref(), Some("reboot"));
}

#[test]
fn crash_clause_parses_single_and_set_fields_in_any_order() {
    let c = crash_clause(
        "persist = disk.power_loss; faults = disk.crash_faults; barrier = disk.sync_all; reboot = Scan;",
    );
    assert_eq!(crash_refs(&c.persist), [("disk", "power_loss")]);
    assert_eq!(crash_refs(&c.faults), [("disk", "crash_faults")]);
    assert_eq!(crash_refs(&c.barrier), [("disk", "sync_all")]);
    assert_eq!(c.reboot.as_deref(), Some("Scan"));

    let c = crash_clause("faults = { b.f }; persist = { a.power_loss, b.power_loss, }");
    assert_eq!(
        crash_refs(&c.persist),
        [("a", "power_loss"), ("b", "power_loss")]
    );
    assert_eq!(crash_refs(&c.faults), [("b", "f")]);
    assert!(c.barrier.is_empty() && c.reboot.is_none());

    assert_eq!(
        crash_refs(&crash_clause("persist = d.p").persist),
        crash_refs(&crash_clause("persist = { d.p }").persist)
    );
    assert!(crash_clause("persist = {};").persist.is_empty());
}

#[test]
fn crash_refs_accept_contextual_keyword_tape_names() {
    for tape in ["left", "right", "tapes", "states", "rule", "machine"] {
        let prog = parse(&format!(
            "machine Wal {{ tapes {{ {tape}: Disk }} }}\n\
             refinement R : Wal => Kv {{ crash = {{ persist = {tape}.power_loss; faults = {{ {tape}.cuts }}; }}; }}"
        ));
        let TopItem::Refinement(r) = &prog.items[1] else {
            panic!("expected refinement");
        };
        let c = r.crash.as_ref().expect("crash clause");
        assert_eq!(crash_refs(&c.persist), [(tape, "power_loss")]);
        assert_eq!(crash_refs(&c.faults), [(tape, "cuts")]);
    }
    assert!(parse_program("refinement R : A => B { crash = { persist = d.left; }; }").is_err());
}

#[test]
fn malformed_crash_clauses_are_refused() {
    for (body, needle) in [
        ("crash = { };", "missing crash field `persist`"),
        ("crash = { reboot = S; };", "missing crash field `persist`"),
        (
            "crash = { persist = d.p; persist = d.p; };",
            "duplicate crash field `persist`",
        ),
        (
            "crash = { persist = d.p; faults = d.f; faults = d.f; };",
            "duplicate crash field `faults`",
        ),
        (
            "crash = { persist = d.p; barrier = d.b; barrier = d.b; };",
            "duplicate crash field `barrier`",
        ),
        (
            "crash = { persist = d.p; reboot = S; reboot = S; };",
            "duplicate crash field `reboot`",
        ),
    ] {
        let src = format!("refinement R : A => B {{ {body} }}");
        let prog = parse(&src);
        let err = crate::lang::check::check_and_elaborate(&prog)
            .expect_err("must be refused")
            .to_string();
        assert!(
            err.contains(needle),
            "`{body}`: expected `{needle}` in `{err}`"
        );
    }
    for (body, needle) in [
        (
            "crash = { persist = d.p; map = m; };",
            "unknown crash field `map`",
        ),
        (
            "crash = { persist = d.p; }; crash = { persist = d.p; };",
            "duplicate refinement field `crash`",
        ),
        ("persist = d.p;", "unknown refinement field `persist`"),
        ("crash = { persist = d; };", "expected `.`"),
        ("crash = { persist = d.p reboot = S; };", "expected `}`"),
        ("crash = { persist = d.p; }", "expected `;`"),
        ("crash = { persist = d.p;", "expected"),
    ] {
        let err = parse_err(&format!("refinement R : A => B {{ {body} }}"));
        assert!(
            err.contains(needle),
            "`{body}`: expected `{needle}` in `{err}`"
        );
    }
}

#[test]
fn crash_clause_changes_the_surface_digest() {
    let digest = |fields: &str| {
        crate::lang::hash::canon_surface(&parse(&format!(
            "refinement R : A => B {{ map = m; {fields} }}"
        )))
    };
    let digests: std::collections::BTreeSet<String> = [
        "",
        "crash = { persist = d.p; };",
        "crash = { persist = d.q; };",
        "crash = { persist = e.p; };",
        "crash = { persist = d.p; faults = d.f; };",
        "crash = { persist = d.p; barrier = d.f; };",
        "crash = { persist = d.p; reboot = S; };",
    ]
    .iter()
    .map(|f| digest(f).to_string())
    .collect();
    assert_eq!(digests.len(), 7);
    assert_eq!(
        digest("crash = { persist = d.p; };"),
        digest("crash = { persist = { d.p } };")
    );
}

#[test]
fn generic_refinement_with_refinement_bound_and_except_lists() {
    let prog = parse(
        "pub refinement Lift<S1: StepAbi, S2: StepAbi, R: S1 => S2> : System<S1> => System<S2> {\n\
             map = R;\n\
             observes = { step, };\n\
             allow_undef = {};\n\
         } using g@\"1.0.0\" except { a, b }, h@\"2.1.0\";",
    );
    let TopItem::Refinement(r) = &prog.items[0] else {
        panic!("expected refinement");
    };
    match r.generic_params.as_slice() {
        [
            GenericParam::Type {
                abi_bound: Some(b1),
                ..
            },
            GenericParam::Type {
                abi_bound: Some(_), ..
            },
            GenericParam::RefBound {
                name,
                impl_ty,
                spec_ty,
                ..
            },
        ] => {
            assert_eq!(b1, &named("StepAbi", vec![]));
            assert_eq!(name, "R");
            assert_eq!(impl_ty, &named("S1", vec![]));
            assert_eq!(spec_ty, &named("S2", vec![]));
        }
        other => panic!("unexpected generics {other:?}"),
    }
    assert_eq!(r.impl_ty, named("System", vec![named("S1", vec![])]));
    assert_eq!(r.observes, ["step"]);
    assert_eq!(r.using_groups.len(), 2);
    assert_eq!(r.using_groups[0].except, ["a", "b"]);
    assert_eq!(r.using_groups[1].version, "2.1.0");
    assert_eq!(prog.pub_decls.len(), 1);
}

#[test]
fn abi_and_machine_generic_headers() {
    let prog = parse(
        "abi StepAbi<S: StepAbi, const N: Nat> { rule step(x: U8) -> U8; law l: true; premise p: true; }\n\
         machine M<S: StepAbi, const N: Nat> : StepAbi<S, N> [Bus] emits Ev { }",
    );
    let TopItem::Abi(abi) = &prog.items[0] else {
        panic!("expected abi");
    };
    assert_eq!(abi.generic_params.len(), 2);
    assert_eq!(abi.laws.len(), 2);
    assert!(!abi.laws[0].is_premise && abi.laws[1].is_premise);
    assert_eq!(abi.rules[0].ret_ty, Some(TypeExpr::U8));
    let TopItem::Machine(m) = &prog.items[1] else {
        panic!("expected machine");
    };
    assert_eq!(m.generic_params.len(), 2);
    assert_eq!(
        m.ifaces,
        vec![named(
            "StepAbi",
            vec![named("S", vec![]), named("N", vec![])]
        )]
    );
    assert_eq!(m.hooks, ["Bus"]);
    assert_eq!(m.emits, Some(named("Ev", vec![])));
}

#[test]
fn retired_v1_inheritance_is_refused_with_migration_hint() {
    for src in [
        "machine A { } machine B refines A { }",
        "machine B { tapes { n: U8 } override rule step() { n: x => x, } }",
        "machine B { tapes { n: U8 } rule step() { n: x => x, } remove rule step; }",
    ] {
        assert!(
            !crate::lang::fmt::parse_kayo_cst(src).is_ok(),
            "syntax.kayo must reject {src}"
        );
        let err = parse_program(src).expect_err("v1 inheritance must be refused");
        assert_eq!(err.refusal_code(), Some("retired-v1-refines"), "{src}: {err}");
        let msg = err.to_string();
        assert!(
            msg.contains("retired in Kayo v2")
                && msg.contains("shared `abi`")
                && msg.contains("refinement Name : Impl => Spec"),
            "{src}: {msg}"
        );
    }
}

#[test]
fn retired_v1_words_stay_ordinary_identifiers() {
    let prog = parse(
        "fn refines(remove: U8, override: U8) -> U8 { remove }\n\
         machine M { tapes { remove: U8 } rule step() { remove: x => x, } }",
    );
    assert_eq!(prog.items.len(), 2);
}

#[test]
fn fn_modifier_order_is_fixed() {
    let prog = parse(
        "pub transparent partial fn a() -> U8 { 0 }\n\
         #[decreases(n)] transparent fn b(n: U8) -> U8 { 0 }\n\
         partial fn c() -> U8 { 0 }",
    );
    let flags: Vec<(bool, bool)> = prog
        .items
        .iter()
        .map(|i| match i {
            TopItem::Fn(f) => (f.is_transparent, f.is_partial),
            other => panic!("expected fn, got {other:?}"),
        })
        .collect();
    assert_eq!(flags, [(true, true), (true, false), (false, true)]);
    parse_err("partial transparent fn d() -> U8 { 0 }");
    parse_err("transparent pub fn d() -> U8 { 0 }");
}

#[test]
fn local_imports_and_relations_keep_legacy_shape() {
    let prog = parse("import m::{a, b};\nimport n;\nrelation r(x: U8);");
    assert!(matches!(
        &prog.items[0],
        TopItem::Import { package: None, module, names, .. } if module == "m" && names.len() == 2
    ));
    assert!(matches!(
        &prog.items[1],
        TopItem::Import { package: None, module, names, .. } if module == "n" && names.is_empty()
    ));
    assert!(matches!(&prog.items[2], TopItem::Relation(r) if !r.proof_only));
    let prog2 = parse("use law_group m::g@\"0.1.0\";");
    assert!(matches!(
        &prog2.items[0],
        TopItem::UseLawGroup(u) if u.package.is_none() && u.module == "m" && u.name == "g"
    ));
}

#[test]
fn v2_declaration_refusals() {
    for (src, needle) in [
        (
            "refinement R : A => B { map = x; map = y; }",
            "duplicate refinement field `map`",
        ),
        (
            "refinement R : A => B { maps = x; }",
            "unknown refinement field",
        ),
        ("refinement R : A => B { } using g@\"1\"", "expected `;`"),
        ("pub use law_group m::g@\"1\";", "cannot be marked `pub`"),
        ("use law_group g@\"1\";", "expected `use law_group"),
        ("abi A { #[functional] fn f() -> U8; }", "no attributes"),
        ("abi A { tapes { } }", "inside `abi`"),
        ("machine M<> { }", "empty generic parameter list"),
        ("machine M<const N: Int> { }", "expected `Nat`"),
        ("fn f(x: BitVec<N * M>) -> U8 { 0 }", "literal factor"),
        ("fn f(x: BitVec<List<U8> + 1>) -> U8 { 0 }", "operand"),
        (
            "#[proof_only] fn f() -> U8 { 0 }",
            "unknown function attribute",
        ),
        ("law_group g@\"1\" { fn f() -> U8; }", "expected `}`"),
    ] {
        let err = parse_err(src);
        assert!(
            err.contains(needle),
            "`{src}`: expected `{needle}` in `{err}`"
        );
    }
}

#[test]
fn v2_vignettes_format_idempotently_through_syntax_kayo_tables() {
    for src in [
        VIGNETTE_A,
        VIGNETTE_B,
        VIGNETTE_C,
        "fn f(x: List<BitVec<32>>, z: BitVec<N + 1>, w: BitVec<2 * N - 1>) -> U8 { x >> 2 }\n",
        "pub refinement Lift<S1: StepAbi, S2: StepAbi, R: S1 => S2> : System<S1> => System<S2> { map = R; allow_undef = { div_zero }; } using g@\"1.0.0\" except { a, b };\n",
        "machine M<S: StepAbi, const N: Nat> : StepAbi<S, N> [Bus] emits Ev { }\n",
        "pub #[decreases(n)] transparent partial fn b(n: U8) -> U8 { 0 }\n",
        "relation r(x: U8);\nuse law_group m::g@\"0.1.0\";\nimport p::m;\n",
        "pub import sub::{a, b};\nimport m::{c};\npub import p::m::{d};\n",
    ] {
        let once = crate::lang::fmt::format_source(src)
            .unwrap_or_else(|e| panic!("format failed: {e:?}\n{src}"));
        let twice = crate::lang::fmt::format_source(&once).expect("reformat");
        assert_eq!(once, twice, "formatter not idempotent:\n{once}");
        let before = parse(src);
        let after = parse(&once);
        assert_eq!(
            crate::lang::hash::canon_surface(&before),
            crate::lang::hash::canon_surface(&after),
            "formatting changed the AST:\n{src}\n---\n{once}"
        );
    }
}

#[test]
fn pub_import_marks_the_import_and_formats_canonically() {
    let prog = parse("pub import sub::{a, b};\npub import p::m::{c};\nimport q::{d};\n");
    let flags: Vec<_> = prog
        .items
        .iter()
        .map(|it| match it {
            TopItem::Import {
                is_pub, package, ..
            } => (*is_pub, package.clone()),
            other => panic!("expected import, got {other:?}"),
        })
        .collect();
    assert_eq!(
        flags,
        [(true, None), (true, Some("p".to_owned())), (false, None)]
    );
    assert!(prog.pub_decls.is_empty(), "re-exports are not declarations");
    assert_eq!(
        crate::lang::fmt::format_source("pub   import sub::{ a,b } ;\npub import p :: m::{c};\n")
            .expect("formats"),
        "pub import sub::{a, b};\npub import p::m::{c};\n"
    );
    let err = parse_program("pub use law_group m::g@\"1\";\n").expect_err("pub use");
    assert!(err.to_string().contains("cannot be marked `pub`"), "{err}");
}

#[test]
fn v2_headers_format_to_canonical_layout() {
    let src = "pub   refinement Lift<S1:StepAbi,S2:StepAbi,R:S1=>S2>:System<S1>=>System<S2>{map=R;allow_undef={div_zero};}using g@\"1.0.0\" except {a,b};\n\
               machine M<const N:Nat>:Abi<N + 1>[Bus]{}\n";
    let want = "pub refinement Lift<S1: StepAbi, S2: StepAbi, R: S1 => S2> : System<S1> => System<S2> {\n    map = R;\n    allow_undef = { div_zero };\n} using g@\"1.0.0\" except { a, b };\n\nmachine M<const N: Nat> : Abi<N + 1> [Bus] {}\n";
    assert_eq!(crate::lang::fmt::format_source(src).expect("formats"), want);
}

/// Elaborates `ast.kayo` and `syntax.kayo` alone, without the checker and evaluator modules.
fn elaborate_grammar_alone() -> crate::lang::core_ir::CoreProgram {
    let spec = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec");
    let ws = crate::lang::resolve::fixtures::TempWorkspace::new("grammar-alone");
    for file in ["ast.kayo", "syntax.kayo"] {
        ws.write(file, &std::fs::read_to_string(spec.join(file)).expect("read spec module"));
    }
    let entry = ws.write(
        "main.kayo",
        "import ast::{KProgram};\nimport syntax::{KayoLang};\n",
    );
    crate::lang::elaborate_project_or_path(&entry).expect("elaborate ast.kayo and syntax.kayo")
}

#[test]
fn syntax_kayo_alone_is_conflict_free_and_matches_committed_tables() {
    let core = elaborate_grammar_alone();
    let g = core
        .grammars
        .iter()
        .find(|g| g.name == "KayoLang")
        .expect("KayoLang grammar");
    let table = &g.runtime_cache.runtime(g).table;
    assert!(table.conflicts.is_empty(), "{:#?}", table.conflicts);
    assert!(table.lexical_clashes.is_empty(), "{:#?}", table.lexical_clashes);
    assert!(!table.state_limit_exceeded);
    let encoded = crate::lang::fmt::kayo_tables::encode_kayo_lang_tables(g);
    assert!(
        encoded == crate::lang::fmt::kayo_tables::KAYO_LANG_TABLES_BIN,
        "kayo_lang_tables.bin is stale relative to syntax.kayo"
    );
}

fn const_nat(name: &str, min: u64) -> (String, Option<u64>) {
    (name.to_owned(), Some(min))
}

fn param_shape(params: &[GenericParam]) -> Vec<(String, Option<u64>)> {
    params
        .iter()
        .map(|p| match p {
            GenericParam::ConstNat { name, min, .. } => (name.clone(), Some(*min)),
            other => (other.name().to_owned(), None),
        })
        .collect()
}

#[test]
fn every_declaration_takes_unified_generic_params() {
    let prog = parse(
        "struct S<T, const N: Nat> { }\n\
         linear struct L<const N: Nat >= 1> { }\n\
         affine struct A<const N: Nat>= 2,> { }\n\
         enum E<const N: Nat >= 9223372036854775807> { V }\n\
         fn f<S: Abi, const N: Nat >= 1_0>(x: Int) -> Int { x }\n\
         machine M<const N: Nat >= 1> { }\n\
         abi B<const N: Nat >= 1> { }",
    );
    let shapes: Vec<_> = prog
        .items
        .iter()
        .map(|it| match it {
            TopItem::Struct(d) => param_shape(&d.generic_params),
            TopItem::Enum(d) => param_shape(&d.generic_params),
            TopItem::Fn(d) => param_shape(&d.generic_params),
            TopItem::Machine(d) => param_shape(&d.generic_params),
            TopItem::Abi(d) => param_shape(&d.generic_params),
            other => panic!("unexpected {other:?}"),
        })
        .collect();
    let ty = |n: &str| (n.to_owned(), None);
    assert_eq!(
        shapes,
        [
            vec![ty("T"), const_nat("N", 0)],
            vec![const_nat("N", 1)],
            vec![const_nat("N", 2)],
            vec![const_nat("N", 9_223_372_036_854_775_807)],
            vec![ty("S"), const_nat("N", 10)],
            vec![const_nat("N", 1)],
            vec![const_nat("N", 1)],
        ]
    );
}

#[test]
fn const_param_bounds_and_turbofish_refusals() {
    for (src, needle, grammar_rejects) in [
        ("fn f<const N: Nat >= K>() -> Int { 0 }", "must be a decimal literal", true),
        ("fn f<const N: Nat >= -1>() -> Int { 0 }", "must be a decimal literal", true),
        ("fn f<const N: Nat >= 1 + 1>() -> Int { 0 }", "expected `>`", true),
        ("fn f<const N: Nat > 1>() -> Int { 0 }", "expected `(`", true),
        ("struct S<> { }", "empty generic parameter list", true),
        ("fn g() -> Int { f::<>() }", "empty generic argument list", true),
        ("fn g() -> Int { f::<3> }", "expected `(` or `::`", true),
        ("fn g(x: M) -> Int { x.step::<3>() }", "expected `}`", true),
        ("fn g() -> Int { m::f::<3>() }", "expected `}`", true),
    ] {
        let err = parse_err(src);
        assert!(err.contains(needle), "`{src}`: expected `{needle}` in `{err}`");
        assert_eq!(
            !crate::lang::fmt::parse_kayo_cst(src).is_ok(),
            grammar_rejects,
            "syntax.kayo verdict for {src}"
        );
    }
    for src in [
        "struct S<const N: Nat >= 9223372036854775808> { }",
        "struct S<const N: Nat >= 999999999999999999999999999999999999999999> { }",
    ] {
        assert!(crate::lang::fmt::parse_kayo_cst(src).is_ok(), "{src}");
        assert!(parse_program(src).is_ok(), "parser stays bidirectional with syntax.kayo for {src}");
        let err = crate::lang::elaborate_spec(src)
            .expect_err(src)
            .to_string();
        assert!(err.contains("exceeds `i64::MAX`"), "`{src}`: {err}");
    }
}

fn parse_body(body: &str) -> Expr {
    let prog = parse(&format!("fn g() -> Int {{ {body} }}"));
    let Some(TopItem::Fn(f)) = prog.items.into_iter().next() else {
        panic!("expected fn");
    };
    f.body
}

#[test]
fn turbofish_records_explicit_type_args() {
    let u8s = || TypeExpr::List(Box::new(TypeExpr::U8));
    for (body, want) in [
        ("f::<3>()", vec![nat(3)]),
        ("f::<List<U8>, 3,>(1)", vec![u8s(), nat(3)]),
        ("List::<U8>::empty()", vec![TypeExpr::U8]),
        ("Opt::<1, 2>::None", vec![nat(1), nat(2)]),
        ("Opt::<1, 2>::Some { a: 1 }", vec![nat(1), nat(2)]),
        ("Option::<U8>::None", vec![TypeExpr::U8]),
        ("Option::<U8>::Some(1)", vec![TypeExpr::U8]),
        ("Result::<U8, Int>::Err(1)", vec![TypeExpr::U8, TypeExpr::Int]),
        ("new Word::<4> { bits: [true] }", vec![nat(4)]),
        ("Fifo::<4>::init({ n: 0 })", vec![nat(4)]),
        ("Fifo::<4>::run({ n: 0 })", vec![nat(4)]),
    ] {
        let e = parse_body(body);
        assert_eq!(e.explicit_type_args(), want, "{body}");
        let lowered = crate::lang::desugar::desugar_expr(&e).expect("desugars");
        assert_eq!(lowered.explicit_type_args(), want, "desugared {body}");
    }
    assert!(matches!(
        parse_body("Fifo::<4>::init({ n: 0 })"),
        Expr::MachineInit { .. }
    ));
    assert!(matches!(parse_body("Fifo::<4>::run({ n: 0 })"), Expr::MachineRun { .. }));
}

#[test]
fn pipes_and_folds_keep_explicit_type_args() {
    for body in [
        "x |> f::<U8>(1)",
        "x |> List::<U8>::push(1)",
        "x |> Option::<U8>::Some",
        "x |> Option::<U8>::Some()",
        "List::<U8>::fold(xs, 0, |a, b| a)",
    ] {
        let lowered = crate::lang::desugar::desugar_expr(&parse_body(body)).expect("desugars");
        assert_eq!(lowered.explicit_type_args(), [TypeExpr::U8], "{body}: {lowered:?}");
    }
}

#[test]
fn turbofish_call_in_condition_before_block() {
    let Expr::If { cond, .. } = parse_body("if f::<3>() < x { 1 } else { 2 }") else {
        panic!("expected if");
    };
    let Expr::Binary { lhs, .. } = *cond else {
        panic!("expected comparison");
    };
    assert_eq!(lhs.explicit_type_args(), [nat(3)]);
    assert!(matches!(
        parse_body("if Opt::<1, 2>::None == y { 1 } else { 2 }"),
        Expr::If { .. }
    ));
}

#[test]
fn law_domains_record_explicit_type_args() {
    let prog = parse(
        "law a: forall [s, t] in Fifo::<4>::steps. true;\n\
         law b: forall [s, .., t] in Fifo::<4>::runs. true;",
    );
    let args: Vec<_> = prog
        .items
        .iter()
        .map(|it| match it {
            TopItem::Law(l) => match &l.body {
                LawBody::Steps {
                    explicit_type_args, ..
                }
                | LawBody::Runs {
                    explicit_type_args, ..
                } => explicit_type_args.clone(),
                other => panic!("unexpected {other:?}"),
            },
            other => panic!("unexpected {other:?}"),
        })
        .collect();
    assert_eq!(args, [vec![nat(4)], vec![nat(4)]]);
}

#[test]
fn desugar_normalizes_const_params_of_struct_enum_fn_and_rule_bodies() {
    let prog = parse(
        "struct W<const N: Nat> { inner: B<N> }\n\
         enum E<const N: Nat> { T(B<N>), S { f: B<N> } }\n\
         fn f<const N: Nat, T>(x: B<N>, y: T) -> B<N> { let z: B<N> = g::<N>(x); z }\n\
         machine M<const N: Nat> { rule r(x: B<N>) -> B<N> { } where { h::<N>(x) } }",
    );
    let text = format!(
        "{:?}",
        crate::lang::desugar::desugar_program(&prog).expect("desugars").items
    );
    assert!(!text.contains("Named(\"N\""), "{text}");
    assert!(text.contains("Named(\"T\""), "type parameters stay named");
}

#[test]
fn generic_params_and_turbofish_format_canonically() {
    let src = "struct Boxed<T,>{inner:T,}\n\
        pub fn tail<const N:Nat>=1>(w:Word<N>)->Word<N - 1>{if f :: < 3 >()<x{List::<U8>::empty()}else{new Word::<4>{bits:[true]}}}\n\
        fn mk()->Int{let a=Fifo::<4>::init({n:0});let b=Fifo::<4>::run({n:0});Opt::<1,2>::None}\n\
        law l:forall [x,y] in Fifo::<4>::steps.true;\n";
    let once = crate::lang::fmt::format_source(src).expect("formats");
    for want in [
        "tail<const N: Nat >= 1>(w: Word<N>)",
        "if f::<3>() < x {",
        "List::<U8>::empty()",
        "new Word::<4> { bits: [true] }",
        "Fifo::<4>::init({ n: 0 })",
        "Fifo::<4>::run({ n: 0 })",
        "Opt::<1, 2>::None",
        "forall [x, y] in Fifo::<4>::steps. true;",
    ] {
        assert!(once.contains(want), "expected `{want}` in\n{once}");
    }
    assert_eq!(crate::lang::fmt::format_source(&once).expect("reformats"), once);
    assert_eq!(
        crate::lang::hash::canon_surface(&parse(src)),
        crate::lang::hash::canon_surface(&parse(&once))
    );
    let variant = "fn g() -> O {\n    Opt::<1, 2>::Some { a: 1 }\n}\n";
    assert_eq!(crate::lang::fmt::format_source(variant).expect("formats"), variant);
}

#[test]
fn trailing_comma_in_generic_params_and_turbofish_formats_inline() {
    let src = "struct Boxed<T,> {}\n\n\
               abi A<T, const N: Nat >= 1,> {}\n\n\
               machine M<T,> {}\n\n\
               fn g() -> Int {\n    f::<U8, 3,>()\n}\n";
    let messy = src.replace(", ", ",").replace(" {}", "{}");
    assert_eq!(crate::lang::fmt::format_source(&messy).expect("formats"), src);
    assert_eq!(crate::lang::fmt::format_source(src).expect("reformats"), src);
}

#[test]
fn machine_state_types_parse_and_format_canonically() {
    let states = |base: TypeExpr, names: &[&str]| {
        TypeExpr::MachineStates(Box::new(base), names.iter().map(|&n| n.to_owned()).collect())
    };
    let conn = || TypeExpr::Named("Conn".to_owned(), Vec::new());
    let fifo = || {
        TypeExpr::Named(
            "Fifo".to_owned(),
            vec![TypeExpr::ConstNat(ConstNatExpr::lit(4).expect("in range"))],
        )
    };
    for (messy, canonical, ty) in [
        ("Conn :: Open", "Conn::Open", states(conn(), &["Open"])),
        ("Conn::{ A,B }", "Conn::{A, B}", states(conn(), &["A", "B"])),
        (
            "Conn::{B,A,}",
            "Conn::{\n    B,\n    A,\n}",
            states(conn(), &["A", "B"]),
        ),
        ("Fifo<4> ::Ready", "Fifo<4>::Ready", states(fifo(), &["Ready"])),
        (
            "Fifo<4>::{Ready,Full}",
            "Fifo<4>::{Ready, Full}",
            states(fifo(), &["Ready", "Full"]),
        ),
        (
            "Option<Conn::{A,B}>",
            "Option<Conn::{A, B}>",
            TypeExpr::Option(Box::new(states(conn(), &["A", "B"]))),
        ),
    ] {
        let source = |ty: &str| format!("fn f(c: {ty}) -> {ty} {{\n    c\n}}\n");
        let formatted = crate::lang::fmt::format_source(&source(messy)).expect("formats");
        assert_eq!(formatted, source(canonical));
        assert_eq!(
            crate::lang::fmt::format_source(&formatted).expect("reformats"),
            formatted
        );
        for src in [source(messy), formatted] {
            let TopItem::Fn(f) = &parse(&src).items[0] else {
                panic!("expected a fn");
            };
            assert_eq!((&f.params[0].ty, &f.ret_ty), (&ty, &ty), "{src}");
        }
    }
    let commented = "fn f(c: Conn::{\n    A, // first\n    B,\n}) -> Int {\n    1\n}\n";
    let once = crate::lang::fmt::format_source(commented).expect("formats");
    assert!(once.contains("A, // first"), "{once}");
    assert_eq!(crate::lang::fmt::format_source(&once).expect("reformats"), once);
    for ty in ["Conn::{}", "Conn::{,}", "Conn::A::B", "U8::A", "Conn::"] {
        assert!(parse_program(&format!("fn f(c: {ty}) -> Int {{ 1 }}")).is_err(), "{ty}");
    }
}

#[test]
fn crash_clause_formats_canonically_and_idempotently() {
    for (src, want) in [
        (
            "refinement R:A=>B{map=m;crash={persist=disk.power_loss;faults=disk . crash_faults;barrier=disk.sync_all;reboot=Scan;};}",
            "refinement R : A => B {\n    map = m;\n    crash = {\n        persist = disk.power_loss;\n        faults = disk.crash_faults;\n        barrier = disk.sync_all;\n        reboot = Scan;\n    };\n}\n",
        ),
        (
            "refinement R:A=>B{crash={persist={a.p,b.p};reboot=S};}",
            "refinement R : A => B {\n    crash = {\n        persist = { a.p, b.p };\n        reboot = S\n    };\n}\n",
        ),
    ] {
        let once = crate::lang::fmt::format_source(src).expect("formats");
        assert_eq!(once, want);
        assert_eq!(crate::lang::fmt::format_source(&once).expect("reformats"), once);
        assert_eq!(
            crate::lang::hash::canon_surface(&parse(src)),
            crate::lang::hash::canon_surface(&parse(&once))
        );
    }
}

#[test]
fn multi_iface_machine_and_pure_rule_sugar_parse() {
    let src = r#"
        machine ToyIde : EffA, EffB, [HookX] emits Ev {
            rule op = target_fn;
            rule fmt(s: Str) -> Str = toy_fmt(s, 1);
            rule ping(x: Int) = ();
        }
        machine TrailingBeforeBrace : EffA, {
            rule op = target_fn;
        }
        machine TrailingBeforeEmits : EffA, EffB, emits Ev {
            rule op = target_fn;
        }
    "#;
    let prog = parse(src);
    let TopItem::Machine(toy) = &prog.items[0] else {
        panic!("expected machine");
    };
    assert_eq!(toy.ifaces, vec![named("EffA", vec![]), named("EffB", vec![])]);
    assert_eq!(toy.hooks, vec!["HookX"]);
    assert_eq!(toy.emits, Some(named("Ev", vec![])));
    let crate::lang::ast::MachineItem::Rule(r_op) = &toy.items[0] else {
        panic!("expected rule op");
    };
    assert_eq!(r_op.name, "op");
    assert_eq!(r_op.delegate.as_ref().map(|(n, _)| n.as_str()), Some("target_fn"));
    assert!(!r_op.has_input_parens);
    assert!(r_op.ret_ty.is_none() && r_op.ret_expr.is_none());

    let crate::lang::ast::MachineItem::Rule(r_fmt) = &toy.items[1] else {
        panic!("expected rule fmt");
    };
    assert_eq!(r_fmt.name, "fmt");
    assert!(r_fmt.has_input_parens);
    assert!(r_fmt.delegate.is_none());
    assert!(!r_fmt.infer_ret_ty);
    assert_eq!(r_fmt.ret_ty, Some(TypeExpr::Str));
    assert!(r_fmt.diffs.is_empty() && r_fmt.ret_expr.is_some());

    let crate::lang::ast::MachineItem::Rule(r_ping) = &toy.items[2] else {
        panic!("expected rule ping");
    };
    assert_eq!(r_ping.name, "ping");
    assert!(r_ping.has_input_parens && r_ping.infer_ret_ty && r_ping.ret_ty.is_none());

    let TopItem::Machine(tb) = &prog.items[1] else {
        panic!("expected machine");
    };
    assert_eq!(tb.ifaces, vec![named("EffA", vec![])]);

    let TopItem::Machine(te) = &prog.items[2] else {
        panic!("expected machine");
    };
    assert_eq!(te.ifaces, vec![named("EffA", vec![]), named("EffB", vec![])]);
    assert_eq!(te.emits, Some(named("Ev", vec![])));

    assert!(
        parse_program("machine M { rule op = mod::target_fn; }").is_err(),
        "qualified target in point-free delegation must be rejected"
    );
    assert!(
        parse_program("machine M : { }").is_err(),
        "empty interface list after `:` must be rejected"
    );
}

#[test]
fn generic_effect_parses_with_generic_params_and_empty_rules() {
    let src = r#"
        pub effect Formatter<Ast> {
            fn parse(s: Str) -> Option<Ast>;
            fn unparse(a: Ast) -> Str;
            fn fmt(s: Str) -> Str;
        }
        effect Bounded<T, const N: Nat >= 1> {
            fn check(x: T) -> Bool;
        }
    "#;
    let prog = parse(src);
    let TopItem::Effect(fmt) = &prog.items[0] else {
        panic!("expected effect Formatter");
    };
    assert_eq!(fmt.name, "Formatter");
    assert_eq!(fmt.kind, IfaceKind::Effect);
    assert_eq!(param_shape(&fmt.generic_params), vec![("Ast".to_owned(), None)]);
    assert!(fmt.rules.is_empty());
    assert_eq!(fmt.fns.len(), 3);

    let TopItem::Effect(bounded) = &prog.items[1] else {
        panic!("expected effect Bounded");
    };
    assert_eq!(bounded.kind, IfaceKind::Effect);
    assert_eq!(
        param_shape(&bounded.generic_params),
        vec![("T".to_owned(), None), const_nat("N", 1)]
    );
    assert!(bounded.rules.is_empty());
}
