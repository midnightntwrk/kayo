//! Cross-leg parity of the KORE lowering, checked by evaluating the emitted equations with a
//! call-by-value interpreter over the hooked `INT`/`BOOL`/`STRING` builtins.

use super::kdsl::{EqnAttr, Term, Unit};
use super::lower::{Cx, KoreProfile, Lowerer, try_symbol};
use super::prelude::prelude_unit;
use kayo_lang_core::lang::boundary::PropTarget;
use kayo_lang_core::lang::core_ir::CoreProgram;
use kayo_lang_core::lang::grammar_lr::{cached_lalr1_table, parse_token_val_for_type};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

fn core(src: &str) -> CoreProgram {
    kayo_lang_core::lang::elaborate_spec(src).expect("spec elaborates")
}

fn lower_all<'a>(core: &'a CoreProgram, prelude: &Unit) -> Lowerer<'a> {
    let mut lw = Lowerer::new(core, prelude, KoreProfile::Default);
    lw.declare_decls();
    lw.lower_machines();
    lw.lower_consts();
    for f in &core.fns {
        lw.lower_fn(f);
    }
    for q in &core.queries {
        lw.lower_query(q);
    }
    for l in &core.laws {
        lw.lower_law(l);
    }
    lw.lower_tests(false);
    lw.lower_qmiss();
    assert_eq!(lw.error(), None);
    lw
}

fn app(f: &str, args: Vec<Term>) -> Term {
    Term::app(f, args)
}

fn int(n: i128) -> Term {
    Term::Int(n.to_string())
}

fn st(s: &str) -> Term {
    Term::Str(s.to_owned())
}

fn nil() -> Term {
    app("LNil", Vec::new())
}

fn norm(t: &Term) -> Term {
    match t {
        Term::RawStr(s) => Term::Str(s.clone()),
        Term::App(f, args) => Term::App(f.clone(), args.iter().map(norm).collect()),
        other => other.clone(),
    }
}

fn as_int(t: &Term) -> Option<i128> {
    match t {
        Term::Int(n) => n.parse().ok(),
        _ => None,
    }
}

fn as_bool(t: &Term) -> Option<bool> {
    match t {
        Term::Bool(b) => Some(*b),
        _ => None,
    }
}

fn as_str(t: &Term) -> Option<&str> {
    match t {
        Term::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

/// The hooked builtins reached by the equations under test (ASCII strings only).
#[expect(clippy::many_single_char_names, reason = "concise helper closures f/a/i/b/s in test evaluator")]
fn hook(f: &str, a: &[Term]) -> Option<Term> {
    let i = |k: usize| a.get(k).and_then(as_int);
    let b = |k: usize| a.get(k).and_then(as_bool);
    let s = |k: usize| a.get(k).and_then(as_str);
    Some(match f {
        "IntAdd" => int(i(0)? + i(1)?),
        "IntSub" => int(i(0)? - i(1)?),
        "IntMul" => int(i(0)? * i(1)?),
        "IntMin" => int(i(0)?.min(i(1)?)),
        "IntMax" => int(i(0)?.max(i(1)?)),
        "IntLt" => Term::Bool(i(0)? < i(1)?),
        "IntLe" => Term::Bool(i(0)? <= i(1)?),
        "IntGt" => Term::Bool(i(0)? > i(1)?),
        "IntGe" => Term::Bool(i(0)? >= i(1)?),
        "IntEq" => Term::Bool(i(0)? == i(1)?),
        "IntNe" => Term::Bool(i(0)? != i(1)?),
        "BoolAnd" => Term::Bool(b(0)? && b(1)?),
        "BoolOr" => Term::Bool(b(0)? || b(1)?),
        "BoolNot" => Term::Bool(!b(0)?),
        "StrLen" => int(i128::try_from(s(0)?.chars().count()).ok()?),
        "StrEq" => Term::Bool(s(0)? == s(1)?),
        "StrNe" => Term::Bool(s(0)? != s(1)?),
        "StrLt" => Term::Bool(s(0)? < s(1)?),
        "StrOrd" => int(i128::from(u32::from(s(0)?.chars().next()?))),
        "StrReplaceAll" => Term::Str(s(0)?.replace(s(1)?, s(2)?)),
        "StrToBase" => int(i128::from_str_radix(s(0)?, u32::try_from(i(1)?).ok()?).ok()?),
        "StrSubstr" => {
            let from = usize::try_from(i(1)?).ok()?;
            let to = usize::try_from(i(2)?).ok()?;
            Term::Str(s(0)?.chars().skip(from).take(to.checked_sub(from)?).collect())
        }
        _ => return None,
    })
}

fn bind(p: &Term, v: &Term, env: &mut BTreeMap<String, Term>) -> bool {
    match (p, v) {
        (Term::Var(x), _) => {
            if let Some(prev) = env.get(x) {
                prev == v
            } else {
                env.insert(x.clone(), v.clone());
                true
            }
        }
        (Term::App(f, ps), Term::App(g, vs)) => {
            f == g && ps.len() == vs.len() && ps.iter().zip(vs).all(|(p, v)| bind(p, v, env))
        }
        _ => p == v,
    }
}

fn instantiate(t: &Term, env: &BTreeMap<String, Term>) -> Term {
    match t {
        Term::Var(x) => env.get(x).cloned().unwrap_or_else(|| t.clone()),
        Term::App(f, args) => Term::App(f.clone(), args.iter().map(|a| instantiate(a, env)).collect()),
        other => other.clone(),
    }
}

/// Call-by-value evaluation of the equations of `units` in priority order (`@owise` last);
/// heads selected by `stop` are left unevaluated with evaluated arguments.
struct Eval<'a> {
    units: [&'a Unit; 2],
    stop: &'a dyn Fn(&str) -> bool,
}

impl Eval<'_> {
    fn eval(&self, t: &Term) -> Term {
        let Term::App(head, args) = t else {
            return norm(t);
        };
        let args: Vec<Term> = args.iter().map(|a| self.eval(a)).collect();
        if (self.stop)(head) {
            return Term::App(head.clone(), args);
        }
        if let Some(v) = hook(head, &args) {
            return v;
        }
        let value = Term::App(head.clone(), args);
        let mut eqs: Vec<_> = self
            .units
            .iter()
            .flat_map(|u| u.test_equations(head))
            .collect();
        eqs.sort_by_key(|(_, _, _, attr)| match attr {
            EqnAttr::Priority(p) => *p,
            EqnAttr::Owise => u32::MAX,
        });
        for (lhs, rhs, guard, _) in eqs {
            let mut env = BTreeMap::new();
            if !bind(&norm(lhs), &value, &mut env) {
                continue;
            }
            if let Some(g) = guard
                && self.eval(&instantiate(&norm(g), &env)) != Term::Bool(true)
            {
                continue;
            }
            return self.eval(&instantiate(&norm(rhs), &env));
        }
        value
    }
}

fn heads_in(t: &Term, out: &mut BTreeSet<String>) {
    if let Term::App(f, args) = t {
        out.insert(f.clone());
        for a in args {
            heads_in(a, out);
        }
    }
}

fn ctor_enums_in(t: &Term, out: &mut BTreeSet<String>) {
    if let Term::App(f, args) = t {
        if matches!(f.as_str(), "VCtor" | "VCtorS" | "WCtor")
            && let Some(Term::Str(e) | Term::RawStr(e)) = args.first()
        {
            out.insert(e.clone());
        }
        for a in args {
            ctor_enums_in(a, out);
        }
    }
}

const U256_MEASURE: &str = r"
    #[decreases(n)]
    fn down(n: U256) -> U256 {
        if (n == 0) { n } else { down(n - 1) }
    }

    test t { down(3) }
";

#[test]
fn decreases_measure_extraction_matches_core_eval() {
    let program = core(U256_MEASURE);
    let prelude = prelude_unit().expect("prelude");
    let lw = lower_all(&program, &prelude);
    let entries: Vec<&str> = lw
        .u
        .test_equation_heads()
        .into_iter()
        .filter(|h| (h.starts_with("DC'") || h.starts_with("DCR'")) && !h.ends_with('K'))
        .collect();
    assert!(entries.iter().any(|h| h.starts_with("DC'")), "{entries:?}");
    assert!(entries.iter().any(|h| h.starts_with("DCR'")), "{entries:?}");
    for entry in entries {
        let k = format!("{entry}K");
        let stop = |h: &str| h == k;
        let ev = Eval {
            units: [&lw.u, &prelude],
            stop: &stop,
        };
        let (lhs, ..) = lw.u.test_equations(entry)[0];
        let Term::App(_, args) = lhs else {
            panic!("`{entry}` equation LHS is not an application");
        };
        for (measure, want) in [
            (app("VU256", vec![int(7)]), 7),
            (app("VU256", vec![int(0)]), 0),
            (app("VInt", vec![int(3), int(7)]), 7),
            (app("VInt", vec![int(6), int(-2)]), -2),
        ] {
            let mut probe = args.clone();
            probe[0] = measure.clone();
            let got = ev.eval(&Term::App(entry.to_owned(), probe));
            let Term::App(got_head, got_args) = &got else {
                panic!("`{entry}` on {measure:?} reduced to {got:?}");
            };
            assert_eq!(got_head, &k, "`{entry}` on {measure:?}");
            assert_eq!(got_args[0], int(want), "`{entry}` on {measure:?}");
        }
    }
}

const MIXED: &str = r"
    enum Key { Rec { x: Int }, Tup(Int), Leaf }

    test t { Key::Leaf }
";

#[test]
fn mixed_variant_kinds_order_by_declaration_rank() {
    let program = core(MIXED);
    let prelude = prelude_unit().expect("prelude");
    let lw = lower_all(&program, &prelude);
    let stop = |_: &str| false;
    let ev = Eval {
        units: [&lw.u, &prelude],
        stop: &stop,
    };
    let rec = |x: i128| {
        app(
            "VCtorS",
            vec![
                st("Key"),
                st("Rec"),
                app(
                    "FCons",
                    vec![st("x"), app("VInt", vec![int(6), int(x)]), app("FNil", Vec::new())],
                ),
            ],
        )
    };
    let tup = |x: i128| {
        app(
            "VCtor",
            vec![
                st("Key"),
                st("Tup"),
                app("LCons", vec![app("VInt", vec![int(6), int(x)]), nil()]),
            ],
        )
    };
    let leaf = app("VCtor", vec![st("Key"), st("Leaf"), nil()]);
    let ascending = [rec(0), rec(1), tup(0), tup(1), leaf];
    for (i, a) in ascending.iter().enumerate() {
        for (j, b) in ascending.iter().enumerate() {
            let want = match i.cmp(&j) {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            };
            let got = ev.eval(&app("Cmp", vec![a.clone(), b.clone()]));
            assert_eq!(got, int(want), "Cmp({a:?}, {b:?})");
        }
    }
    let other = app("VCtorS", vec![st("Other"), st("Rec"), app("FNil", Vec::new())]);
    assert_eq!(ev.eval(&app("Cmp", vec![tup(0), other.clone()])), int(-1));
    assert_eq!(ev.eval(&app("Cmp", vec![other, tup(0)])), int(1));
}

const SPLIT: &str = r#"
    tokens SplitLex {
        #[skip] Ws = "[ \t\r\n]+",
        Num: Int = "[0-9]+",
    }

    enum SplitExpr { Lit(Int), Imp(SplitExpr, SplitExpr), Eq(SplitExpr, SplitExpr) }

    grammar SplitLang: SplitLex <-> SplitExpr {
        a "==>" b <-> SplitExpr::Imp(a, b);
        a "==" b <-> SplitExpr::Eq(a, b);
        Num(n) <-> SplitExpr::Lit(n);

        precedence {
            left SplitExpr::Eq;
            left SplitExpr::Imp;
        }
    }

    test t { SplitLang_parse(["1", "==>2"]) }
"#;

#[test]
fn g_parse_splits_at_the_longest_classifying_prefix() {
    let program = core(SPLIT);
    let prelude = prelude_unit().expect("prelude");
    let lw = lower_all(&program, &prelude);
    let grammar = &program.grammars[0];
    let table = cached_lalr1_table(grammar);
    let (look, lr) = ("LRL'SplitLang", "LR'SplitLang");
    let stop = |h: &str| h == lr;
    let ev = Eval {
        units: [&lw.u, &prelude],
        stop: &stop,
    };
    let stack = |state: usize| {
        app(
            "LCons",
            vec![app("VInt", vec![int(6), Term::Int(state.to_string())]), nil()],
        )
    };
    let toks = |ts: &[&str]| {
        ts.iter()
            .rev()
            .fold(nil(), |acc, t| app("LCons", vec![app("VStr", vec![st(t)]), acc]))
    };
    let mut longest_hits = 0_usize;
    let mut class_hits = 0_usize;
    for (state, acts) in table.actions.iter().enumerate() {
        let literal = |p: &str| {
            table
                .cfg
                .lit_to_term
                .get(p)
                .is_some_and(|tid| acts.contains_key(tid))
        };
        let class = |p: &str| {
            grammar.tokens.iter().any(|spec| {
                !spec.is_skip
                    && table
                        .cfg
                        .tok_to_term
                        .get(&spec.name)
                        .is_some_and(|tid| acts.contains_key(tid))
                    && grammar.token_dfas[&spec.name].matches_exact(p)
                    && parse_token_val_for_type(&spec.ty, p).is_some()
            })
        };
        for tok in ["==>2", "==2", "==>", "=", "", "2==>", "12==>", "x==>y"] {
            let probe = app(
                look,
                vec![app("VNone", Vec::new()), stack(state), nil(), toks(&[tok])],
            );
            let at = tok
                .char_indices()
                .map(|(i, _)| i)
                .filter(|&i| i > 0)
                .rev()
                .find(|&i| literal(&tok[..i]) || class(&tok[..i]));
            let want = match at {
                Some(i) => {
                    if &tok[..i] == "==>" {
                        longest_hits += 1;
                    }
                    if class(&tok[..i]) {
                        class_hits += 1;
                    }
                    app(lr, vec![stack(state), nil(), toks(&[&tok[..i], &tok[i..]])])
                }
                None => app("VNone", Vec::new()),
            };
            assert_eq!(ev.eval(&probe), want, "state {state}, token {tok:?}");
        }
    }
    assert!(
        longest_hits > 0,
        "some LR state must split `==>2` at `==>` rather than `==`"
    );
    assert!(class_hits > 0, "some LR state must split at a token-class prefix");
}

const TEMPORAL_CONST: &str = r"
    enum Micro { Go, Stop }

    machine Tick {
        tapes { k: List<Micro> }
        rule step { k: [Micro::Go, rest @ ..] => rest, }
    }

    const OK: List<U8> = [1, 2];

    query q(t: Trace<Tick>) -> Bool {
        match (t) {
            [.., s1, mid @ .., s2, ..] where {
                requires forall x in OK. x > 0;
            } => true,
            _ => false,
        }
    }

    test t { q(Tick::run({ k: [Micro::Go, Micro::Go] })) }
";

#[test]
fn temporal_requires_forall_resolves_module_constants() {
    let program = core(TEMPORAL_CONST);
    let prelude = prelude_unit().expect("prelude");
    let lw = lower_all(&program, &prelude);
    let mut referenced = BTreeSet::new();
    for head in lw.u.test_equation_heads() {
        if head.starts_with("TJ'") {
            for (_, rhs, _, _) in lw.u.test_equations(head) {
                heads_in(rhs, &mut referenced);
            }
        }
    }
    assert!(
        referenced.contains("Const'OK"),
        "the temporal clause must quantify over `Const'OK()`: {referenced:?}"
    );
}

const OWNED_STATES: &str = r"
    machine Gate {
        tapes { n: U8 }
        states { Open, Shut }
        rule close: Open -> Shut { n: v => v, }
    }

    machine FastGate {
        tapes { n: U8 }
        states { Open, Shut }
        rule close: Open -> Shut { n: v => v + 1, }
    }

    test t { FastGate::run({ n: 1 }).last.state is FastGate::Shut }
";

#[test]
fn every_machine_uses_its_own_state_enum() {
    let program = core(OWNED_STATES);
    let fast = program
        .machines
        .iter()
        .find(|m| m.name == "FastGate")
        .expect("FastGate");
    assert_eq!(fast.state_enum(&program.machines), "FastGate");
    let prelude = prelude_unit().expect("prelude");
    let lw = lower_all(&program, &prelude);
    assert_eq!(lw.ctor_enum("FastGate"), "FastGate");
    assert_eq!(lw.ctor_enum("Gate"), "Gate");
    let mut enums = BTreeSet::new();
    for head in lw.u.test_equation_heads() {
        for (lhs, rhs, guard, _) in lw.u.test_equations(head) {
            for t in [Some(lhs), Some(rhs), guard].into_iter().flatten() {
                ctor_enums_in(t, &mut enums);
            }
        }
    }
    assert_eq!(
        enums,
        BTreeSet::from(["FastGate".to_owned(), "Gate".to_owned()]),
        "{enums:?}"
    );
}

#[test]
fn try_lowering_follows_the_boundary_table() {
    assert_eq!(Cx::new(0).prop_target(), PropTarget::FnReturn);
    assert_eq!(Cx::new(1).prop_target(), PropTarget::RuleStep);
    assert_eq!(Cx::new(2).prop_target(), PropTarget::QueryReturn);
    assert_eq!(try_symbol(PropTarget::RuleStep), "Try1");
    assert_eq!(try_symbol(PropTarget::FnReturn), "Try0");
    assert_eq!(try_symbol(PropTarget::QueryReturn), "Try0");
}
