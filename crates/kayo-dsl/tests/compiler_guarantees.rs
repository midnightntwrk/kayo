//! Compiler-rule misunderstanding / fault-injection test suite for `kayo-dsl`.
//!
//! Keeps `crates/kayo-dsl/src/lang/hillclimb.rs` 100% general to any language specified in Kayo,
//! while verifying here that `kayo-dsl`'s own static checks, refusal coverage, and corpus
//! mutation kill rate are genuinely tight:
//!   1. Every `LangError::refusal("...")` code in `check.rs` and `compose.rs` has a corpus
//!      program in the flow or compiler refusal corpus that actually produces that refusal code.
//!   2. Every `compose` / typestate / linearity / `Pool` / `emits` / `refines` compiler rule has
//!      both a passing positive witness and a minimal single-edit negative twin refusing with
//!      the exact refusal code (proving each rule is neither vacuous nor over-rejecting).
//!   3. Deep pre-elaboration surface AST mutation testing (`cap = 16` per program) across all
//!      new corpus programs (`64`–`69`, `77`–`79`) achieves >= 85% semantic mutation kill rate.

use std::collections::BTreeSet;
use std::path::PathBuf;

use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::load_kayo_cases;
use kayo_dsl::lang::core_eval::{eval_program, EvalOutcome, Val};
use kayo_dsl::lang::hillclimb::generate_surface_mutants;
use kayo_dsl::lang::parser::parse_program;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn corpus_dir() -> PathBuf {
    repo_root().join("semantics/kayo-lang/corpus")
}

fn eval_outcome(src: &str) -> Result<EvalOutcome, kayo_dsl::lang::LangError> {
    let prog = parse_program(src)?;
    let core = check_and_elaborate(&prog)?;
    Ok(eval_program(&core))
}

fn assert_ok_int(label: &str, src: &str, expected: i128) {
    let out = eval_outcome(src).unwrap_or_else(|e| panic!("[{label}] expected Ok, got error: {e}"));
    match out {
        EvalOutcome::Finished(Val::Int(_, v)) => {
            assert_eq!(v, expected, "[{label}] unexpected runtime integer");
        }
        other => panic!("[{label}] expected Finished(Int({expected})), got {other:?}"),
    }
}

fn assert_refused(label: &str, src: &str, expected_code: &str) {
    let err = eval_outcome(src)
        .expect_err(&format!("[{label}] expected static refusal `{expected_code}`, but succeeded"));
    assert_eq!(
        err.refusal_code(),
        Some(expected_code),
        "[{label}] expected refusal code `{expected_code}`, got: {err}"
    );
}

/// Extract every static refusal code emitted by `check.rs` and `compose/`.
fn collect_compiler_refusal_codes() -> BTreeSet<String> {
    let mut codes = BTreeSet::new();
    let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/lang");
    let mut files = vec![src_dir.join("check.rs")];
    let compose_dir = src_dir.join("compose");
    for entry in std::fs::read_dir(&compose_dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", compose_dir.display()))
    {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            files.push(path);
        }
    }
    for path in files {
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        // Match `LangError::refusal(\n? *"<code-name>"`
        let bytes = text.as_bytes();
        let needle = b"LangError::refusal(";
        let mut i = 0;
        while i + needle.len() < bytes.len() {
            if &bytes[i..i + needle.len()] == needle {
                let mut j = i + needle.len();
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'"' {
                    let start = j + 1;
                    let mut end = start;
                    while end < bytes.len() && bytes[end] != b'"' {
                        end += 1;
                    }
                    if end < bytes.len() {
                        codes.insert(text[start..end].to_owned());
                    }
                }
                i += needle.len();
            } else {
                i += 1;
            }
        }
    }
    // Dynamic linear/affine scope-exit codes computed from `Linearity` enum in `compose.rs`
    codes.insert("linear-unconsumed".to_owned());
    codes.insert("affine-unconsumed".to_owned());
    codes
}

#[test]
fn all_compiler_static_refusal_codes_covered_in_flow_corpus() {
    let required = collect_compiler_refusal_codes();
    assert!(
        required.len() >= 34,
        "expected at least 34 refusal codes in check.rs + compose.rs, found {}",
        required.len()
    );

    let lang = repo_root().join("semantics/kayo-lang");
    let mut covered = BTreeSet::new();
    for (_, _, src) in load_kayo_cases(&lang.join("hillclimb.toml")).expect("flow corpus") {
        if let Ok(prog) = parse_program(&src)
            && let Err(err) = check_and_elaborate(&prog)
            && let Some(code) = err.refusal_code()
        {
            covered.insert(code.to_owned());
        }
    }
    for (code, _, src) in load_kayo_cases(&lang.join("compiler-refusals")).expect("compiler corpus") {
        assert_refused(&code, &src, &code);
        covered.insert(code);
    }

    let missing: Vec<&String> = required.difference(&covered).collect();
    assert!(
        missing.is_empty(),
        "static refusal codes in check.rs/compose.rs missing from flow and compiler refusal corpora: {missing:?}"
    );
}

#[test]
fn linearity_positive_negative_twin_fault_injection() {
    // 1. Copyable vs linear field borrow + transitive linear drop + wildcard drop + branch asymmetry
    let lin_ok = r"
linear struct Coin { val: U64 }
struct Envelope { tag: U64, coin: Coin }
fn consume_coin(c: Coin) -> U64 { match (c) { Coin { val } => val } }
fn open_env(e: Envelope) -> U64 {
    let t = e.tag;
    match (e) { Envelope { tag: _, coin } => t + consume_coin(coin) }
}
test t { open_env(new Envelope { tag: 7, coin: new Coin { val: 35 } }) }
";
    assert_ok_int("lin_ok", lin_ok, 42);

    // Fault 1a: borrow linear field directly instead of destructuring
    assert_refused(
        "lin_field_borrow",
        r"
linear struct Coin { val: U64 }
struct Envelope { tag: U64, coin: Coin }
fn consume_coin(c: Coin) -> U64 { match (c) { Coin { val } => val } }
fn bad(e: Envelope) -> U64 { consume_coin(e.coin) }
test t { bad(new Envelope { tag: 7, coin: new Coin { val: 35 } }) }
",
        "linear-field-borrow",
    );

    // Fault 1b: drop transitive linear field via `..`
    assert_refused(
        "lin_transitive_dotdot_drop",
        r"
linear struct Coin { val: U64 }
struct Envelope { tag: U64, coin: Coin }
fn bad(e: Envelope) -> U64 { match (e) { Envelope { tag, .. } => tag } }
test t { bad(new Envelope { tag: 7, coin: new Coin { val: 35 } }) }
",
        "linear-unconsumed",
    );

    // Fault 1c: drop linear value via wildcard `let _ = c;`
    assert_refused(
        "lin_wildcard_drop",
        r"
linear struct Coin { val: U64 }
fn bad(c: Coin) -> U64 { let _ = c; 0 }
test t { bad(new Coin { val: 1 }) }
",
        "linear-unconsumed",
    );

    // Fault 1d: double consumption
    assert_refused(
        "lin_double_consume",
        r"
linear struct Coin { val: U64 }
fn consume_coin(c: Coin) -> U64 { match (c) { Coin { val } => val } }
fn bad(c: Coin) -> U64 { consume_coin(c) + consume_coin(c) }
test t { bad(new Coin { val: 1 }) }
",
        "linear-already-consumed",
    );

    // Fault 1e: `discard(x)` forbidden on `linear`, allowed on `affine`
    assert_refused(
        "lin_cannot_discard",
        r"
linear struct Coin { val: U64 }
fn bad(c: Coin) -> U64 { discard(c); 0 }
test t { bad(new Coin { val: 1 }) }
",
        "linear-cannot-discard",
    );
    assert_ok_int(
        "affine_can_discard",
        r"
affine struct Ticket { id: U64 }
fn ok(t: Ticket) -> U64 { let x = t.id; discard(t); x }
test t { ok(new Ticket { id: 9 }) }
",
        9,
    );

    // Fault 1f: `affine` unconsumed at scope exit & asymmetric branch
    assert_refused(
        "affine_unconsumed",
        r"
affine struct Ticket { id: U64 }
fn bad(t: Ticket) -> U64 { t.id }
test t { bad(new Ticket { id: 9 }) }
",
        "affine-unconsumed",
    );
    assert_refused(
        "affine_branch_asymmetric",
        r"
affine struct Ticket { id: U64 }
fn bad(flag: Bool, t: Ticket) -> U64 { if flag { discard(t); 1 } else { 0 } }
test t { bad(true, new Ticket { id: 9 }) }
",
        "affine-unconsumed",
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "tests all hierarchical machine + effect positive/negative fault-injection twins together")]
fn compose_positive_negative_twin_fault_injection() {
    // 2. Hierarchical machine encapsulation, typestate, terminal state, Pool, emits, duplicate-tape, refines, effects
    let compose_ok = r"
enum Ev { Tick(U64) }
machine Lock {
    tapes { x: U64 }
    states { Locked, Open, terminal Sealed }
    rule unlock(k: U64) -> Bool : Locked -> Open { x: v => v + 1 } where { requires k == 1; true }
    rule seal() : Open -> Sealed { x: v => v + 10 }
    rule read_x() -> U64 : Sealed -> Sealed { x: v } where { v }
}
machine Base emits Ev {
    tapes { lock: Lock, out: U64 }
    rule go(k: U64) {
        lock: l => l_next,
        out: o => o_next,
    } where {
        let (l_next, o_next) = match (l) {
            Lock::Locked => match (l.unlock(k)) {
                Option::Some((l1, _)) => (l1.seal(), o + 1),
                Option::None => (l, o),
            },
            Lock::Open => (l.seal(), o),
            Lock::Sealed => (l, o),
        };
        emit Ev::Tick(1);
    }
}
fn id_proj(x: U64) -> U64 { x }
machine Sub refines Base via id_proj {
    override rule go(k: U64) {
        lock: l => l_next,
        out: o => o_next,
    } where {
        let (l_next, o_next) = match (l) {
            Lock::Locked => match (l.unlock(k)) {
                Option::Some((l1, _)) => (l1.seal(), o + 2),
                Option::None => (l, o),
            },
            Lock::Open => (l.seal(), o),
            Lock::Sealed => (l, o),
        };
        emit Ev::Tick(2);
    }
}
test t {
    let tr = Sub::init({ lock: Lock::init({ x: 0 }), out: 0 }).go(1);
    tr.last.tapes.out
}
";
    // `read_x : Sealed -> Sealed` is a transition from terminal state — test that exact refusal first!
    assert_refused("transition_from_terminal", compose_ok, "transition-from-terminal-state");

    // Removing the illegal terminal transition makes `compose_ok` pass cleanly!
    let compose_ok_clean = compose_ok.replace(
        "rule read_x() -> U64 : Sealed -> Sealed { x: v } where { v }\n",
        "",
    );
    assert_ok_int("compose_ok_clean", &compose_ok_clean, 2);

    // Fault 2a: private sub-machine tape read inside parent machine
    assert_refused(
        "private_submachine_tape",
        &compose_ok_clean.replace("(l1.seal(), o + 1)", "(l1.seal(), l.x)"),
        "private-submachine-tape",
    );

    // Fault 2b: guarded typestate union `{Locked, Open}` used without `match`
    assert_refused(
        "guarded_typestate_union",
        &compose_ok_clean.replace(
            "Option::Some((l1, _)) => (l1.seal(), o + 1),\n                Option::None => (l, o),",
            "Option::Some((l1, _)) => (l1.seal(), o + 1),\n                Option::None => (l.seal(), o),",
        ),
        "wrong-submachine-state",
    );

    // Fault 2c: unknown sub-machine rule
    assert_refused(
        "unknown_submachine_rule",
        &compose_ok_clean.replace("l1.seal()", "l1.bogus()"),
        "unknown-submachine-rule",
    );

    // Fault 2d: emit without `emits` header
    assert_refused(
        "compose_emit_without_header",
        &compose_ok_clean.replace("machine Base emits Ev", "machine Base"),
        "emit-without-event-tape",
    );

    // Fault 2e: duplicate tape in machine
    assert_refused(
        "compose_duplicate_tape",
        &compose_ok_clean.replace(
            "tapes { lock: Lock, out: U64 }",
            "tapes { lock: Lock, out: U64, out: U64 }",
        ),
        "duplicate-tape",
    );

    // Fault 2f: invalid override, invalid remove, shadowed rule, unknown refines base
    assert_refused(
        "compose_invalid_override",
        &compose_ok_clean.replace("override rule go(k: U64)", "override rule nonexistent(k: U64)"),
        "invalid-override",
    );
    assert_refused(
        "compose_invalid_remove",
        &compose_ok_clean.replace(
            "machine Sub refines Base via id_proj {",
            "machine Sub refines Base via id_proj {\n    remove rule nonexistent;",
        ),
        "invalid-remove",
    );
    assert_refused(
        "compose_shadowed_step",
        &compose_ok_clean.replace("override rule go(k: U64)", "rule go(k: U64)"),
        "shadowed-rule",
    );
    assert_refused(
        "compose_unknown_refines_base",
        &compose_ok_clean.replace(
            "machine Sub refines Base via id_proj",
            "machine Sub refines Ghost via id_proj",
        ),
        "unknown-refines-base",
    );

    // Fault 2g: unknown Pool machine type
    assert_refused(
        "unknown_pool_machine",
        r"
machine Bad {
    tapes { ps: Pool<NoSuchMachine> }
    rule noop() { ps: p => p }
}
test t { 0 }
",
        "unknown-pool-machine",
    );

    // Fault 2h: one-shot `effect` unknown-effect & effect-handler-mismatch
    assert_refused(
        "unknown_effect_in_handle",
        r"
effect Bus { fn read(a: U8) -> U8; }
machine Cpu { tapes { x: U8 } rule step() { x: v => v } }
machine Mem { tapes { v: U8 } rule read(a: U8) -> U8 { v: cur } where { cur + a } }
machine Sys {
    tapes { c: Cpu, m: Mem }
    rule tick() { c: c => c1, m: m => m1 } where {
        let (c1, m1) = handle c.step() with Bus => m;
    }
}
test t { 0 }
",
        "unknown-effect",
    );
    assert_refused(
        "effect_handler_missing_op",
        r"
effect Bus { fn read(a: U8) -> U8; }
machine Cpu [Bus] { tapes { x: U8 } rule step() { x: _ => Bus::read(1) } }
machine BadMem { tapes { v: U8 } rule other(a: U8) -> U8 { v: cur } where { cur + a } }
machine Sys {
    tapes { c: Cpu, m: BadMem }
    rule tick() { c: c => c1, m: m => m1 } where {
        let (c1, m1) = handle c.step() with Bus => m;
    }
}
test t { 0 }
",
        "effect-handler-mismatch",
    );
}

#[test]
fn corpus_64_to_79_deep_surface_mutation_kill_rate_exceeds_85_percent() {
    let programs = [
        "64-pipe-and-soacs.kayo",
        "65-compose-foldiboy-refines.kayo",
        "66-compose-ecs-battle-pool.kayo",
        "67-compose-sigma-protocol-run.kayo",
        "68-compose-nested-character-and-linear-exchange.kayo",
        "69-compose-law-and-z3.kayo",
        "77-compose-emits-and-nested-while.kayo",
        "78-transitive-linearity-and-move.kayo",
        "79-compose-map-step-and-guarded-typestate.kayo",
    ];

    let mut total = 0usize;
    let mut killed = 0usize;
    let mut survivors = Vec::new();

    for file in programs {
        let src = std::fs::read_to_string(corpus_dir().join(file))
            .unwrap_or_else(|e| panic!("read {file}: {e}"));
        let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {file}: {e}"));
        let core = check_and_elaborate(&prog).unwrap_or_else(|e| panic!("elab {file}: {e}"));
        let baseline = eval_program(&core);
        assert!(
            matches!(baseline, EvalOutcome::Finished(_)),
            "[{file}] expected Finished baseline, got {baseline:?}"
        );

        let mutants = generate_surface_mutants(&prog, 16);
        assert!(
            !mutants.is_empty(),
            "[{file}] expected at least 1 surface mutant"
        );
        for (tag, mcore) in mutants {
            total += 1;
            let mout = eval_program(&mcore);
            if mout == baseline {
                survivors.push(format!("{file}::{tag}"));
            } else {
                killed += 1;
            }
        }
    }

    let pct_whole = (killed * 100) / total;
    eprintln!(
        "Deep surface AST mutation score (64..79, cap=16): {killed}/{total} ({pct_whole}%), survivors={survivors:?}"
    );
    assert!(
        total >= 40,
        "expected >= 40 deep surface mutants across 64..79, got {total}"
    );
    assert!(
        killed * 100 >= total * 85,
        "expected >= 85% deep surface mutation kill rate across 64..79, got {killed}/{total} ({pct_whole}%), survivors={survivors:?}"
    );
}
