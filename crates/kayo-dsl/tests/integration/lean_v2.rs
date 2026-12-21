//! Live tests of the pinned modular and standalone Lean backends.
use kayo_dsl::lang::{
    backend::lean::{LeanBackend, TOOLCHAIN, emit_batch_lean_spec},
    compare::canonicalize_val_for,
    compile_project_or_path,
    core_eval::{EvalOutcome, eval_program},
    core_ir::CoreProgram,
    elaborate_spec,
};
use kayo_process::{ProcessOutput, ProcessSpec};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::OnceLock,
    time::Instant,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn prelude() -> PathBuf {
    root().join("lean/kayo-prelude")
}
fn corpus(file: &str) -> CoreProgram {
    compile_project_or_path(&root().join("semantics/kayo-lang/corpus").join(file))
        .expect("compile fixture")
        .core
}

struct Project(PathBuf);
impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn log(o: &ProcessOutput) -> String {
    format!("{}{}", o.stdout_lossy(), o.stderr_lossy())
}
fn success(o: &ProcessOutput) -> String {
    let s = log(o);
    assert!(
        o.success() && !s.contains("warning:") && !s.contains("error:"),
        "{s}"
    );
    s
}

fn cli() -> &'static Path {
    static CLI: OnceLock<PathBuf> = OnceLock::new();
    CLI.get_or_init(|| {
        let build = kayo_process::run(
            &ProcessSpec::new(env!("CARGO"))
                .current_dir(root())
                .args(["build", "-p", "kayo-cli", "--message-format=json"]),
        )
        .expect("build CLI");
        assert!(build.success(), "{}", log(&build));
        build
            .stdout_lossy()
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .find_map(|v| {
                (v["target"]["name"] == "kayo")
                    .then(|| v["executable"].as_str().map(PathBuf::from))
                    .flatten()
            })
            .expect("CLI executable")
    })
}

impl Project {
    fn new(name: &str) -> Self {
        let p = std::env::temp_dir().join(format!("kayo-lean-v2-{}-{name}", std::process::id()));
        fs::create_dir(&p).expect("fresh directory");
        fs::write(p.join("lean-toolchain"), format!("{TOOLCHAIN}\n")).expect("pin toolchain");
        Self(p)
    }
    fn emit(&self, core: &CoreProgram) -> usize {
        LeanBackend::write_modular_project(core, &self.0, &prelude()).expect("write project")
    }
    fn build(&self) -> String {
        let start = Instant::now();
        let out = kayo_process::run(&ProcessSpec::new("lake").current_dir(&self.0).arg("build"))
            .expect("lake build");
        eprintln!(
            "{} build {:?}\n{}",
            self.0.display(),
            start.elapsed(),
            log(&out)
        );
        success(&out)
    }
    fn probe(&self, src: &str) -> String {
        let out = kayo_process::run(
            &ProcessSpec::new("lake")
                .current_dir(&self.0)
                .args(["env", "lean", "--stdin"])
                .stdin_bytes(format!("import Spec\nopen KayoSpec\n{src}\n").into_bytes()),
        )
        .expect("Lean result");
        success(&out)
    }
    fn command(&self, op: &str, args: &[&str]) -> ProcessOutput {
        kayo_process::run(
            &ProcessSpec::new(cli())
                .current_dir(&self.0)
                .args(["lean", op, "."])
                .args(args),
        )
        .expect("kayo lean")
    }
    fn audit(&self) {
        let s = success(&self.command("audit", &[]));
        eprintln!("{s}");
        assert!(s.contains("lake check accepted"), "expected lake check accepted, got: {s}");
    }
    fn parity(&self, core: &CoreProgram) -> String {
        let expected = match eval_program(core) {
            EvalOutcome::Finished(v) => format!("finished:{}", canonicalize_val_for(&v, Some(core))),
            EvalOutcome::Refused(e) => format!("refused:{e}"),
            EvalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
        };
        let actual = self.probe("#eval IO.println __kayo_test_main");
        assert_eq!(actual.trim(), expected);
        expected
    }
}

fn self_hosted_regressions(p: &Project, core: &CoreProgram) {
    use kayo_dsl::lang::core_eval::{Val, eval_fn_with_coverage};
    use std::collections::BTreeMap;
    use std::fmt::Write as _;

    let mut probe = String::new();
    let mut expected = String::new();
    for (src, code) in [
        (
            "test t { let x: U256 = 18446744073709551616; U64::to_int(x) }",
            "type-mismatch",
        ),
        ("test t { U8::to_u16(1) }", "unknown-width-op"),
        ("test t { U8::from_int(1) }", "unknown-width-op"),
        ("test t { U8::to_hex(1) }", "unknown-width-op"),
        ("test t { 1.bogus() }", "type-mismatch"),
        (
            "query q() -> Bool { base() } law base: q();",
            "world2-cycle",
        ),
        ("query q() -> Bool { q() }", "world2-cycle"),
        ("law bad: bad();", "world2-cycle"),
    ] {
        assert_eq!(
            elaborate_spec(src).expect_err(src).refusal_code(),
            Some(code)
        );
        let got = eval_fn_with_coverage(
            core,
            "check_kayo_source",
            vec![Val::Str(src.into())],
            &BTreeMap::new(),
        )
        .0;
        assert_eq!(
            got,
            EvalOutcome::Finished(Val::Err(Box::new(Val::Str(code.into())))),
            "{src}"
        );
        writeln!(
            probe,
            "#eval IO.println (kayoFormatOutcome (__kayo_fn_check_kayo_source {src:?}))"
        )
        .expect("write comparison");
        writeln!(expected, "finished:err(str(\"{code}\"))").expect("write comparison");
    }
    for src in [
        "test t { match 170141183460469231731687303715884105728 { 170141183460469231731687303715884105728 => true, _ => false } }",
        "test t { let x: U256 = 2; Map::insert(Map::empty(), x, 1) == Map::insert(Map::empty(), 2, 1) }",
        "test t { let x: U8 = 2; Map::insert(Map::empty(), x, 1) == Map::insert(Map::empty(), 2, 1) }",
        "query q() -> Bool { base() } law base: true; test t { q() }",
        "fn f(unconstrained: Int) -> Bool { unconstrained < 2 } test t { f(1) }",
    ] {
        writeln!(
            probe,
            "#eval IO.println (kayoFormatOutcome (__kayo_fn_eval_kayo_source {src:?}))"
        )
        .expect("write comparison");
        writeln!(expected, "finished:ok(str(\"bool(true)\"))").expect("write comparison");
    }
    let choice = "test t { unconstrained<U8>() }";
    for (entry, result) in [("check", "ok(str(\"ok\"))"), ("eval", "err(str(\"unconstrained\"))")] {
        writeln!(
            probe,
            "#eval IO.println (kayoFormatOutcome (__kayo_fn_{entry}_kayo_source {choice:?}))"
        )
        .expect("write choice probe");
        writeln!(expected, "finished:{result}").expect("write choice result");
    }
    assert_eq!(p.probe(&probe), expected);
}

#[test]
fn self_hosted_project() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let spec = root().join("semantics/kayo-lang/spec/main.kayo");
            let compiled = compile_project_or_path(&spec).expect("compile self-hosted spec");
            let core = &compiled.core;
            let p = Project::new("self");
            p.emit(core);
            let files = LeanBackend::emit_modular(core, &prelude())
                .expect("modular package")
                .files;
            assert!(
                files.len() > core.modules.len() + 4,
                "modular emission must emit sharded Decls/Cmp/Canon/Eqns files, got {}",
                files.len()
            );
            assert!(
                files.iter().any(|f| f.path.ends_with("Spec/AstDecls.lean")),
                "modular emission must shard Spec/AstDecls.lean"
            );
            for file in files.iter().chain(&compiled.lean.files) {
                assert!(
                    !file.contents.contains("partial def") && !file.contents.contains("KoreLean"),
                    "{}",
                    file.path
                );
            }
            assert!(
                files
                    .iter()
                    .any(|f| f.contents.contains("runFuel_mono_of_step_mono"))
            );
            p.build();
            p.audit();
            self_hosted_regressions(&p, core);
            let reduced = p.probe(
                r#"
#reduce KVal.Unit == KVal.Unit
example : (KVal.List [.SomeVal .Unit, .Unit] == KVal.List [.SomeVal .Unit, .Unit]) = true := rfl
example : (KVal.List [.Unit] == KVal.List [.SomeVal .Unit]) = false := rfl
#reduce __kayo_fn_id_list_vec (.Cons "x" (.Single "y"))
#reduce __kayo_fn_type_list_vec (.Single .U8)
example : String → Bool := __kayo_fn_parse_kayo_ok
example : __kayo_fn_mask_width .U8 (-1) = 255 := by decide
example : __kayo_law_kayo_mask_matches_wrapping_u64 __KayoHooks.empty 18446744073709551615 1 =
    .ok true := by decide +kernel
def checkHeads (ps : List MPat) (expected : List String) : Bool :=
  match __kayo_fn_column_heads (ps.map fun p => ([p], false)) [] with
  | .ok hs => hs == expected
  | .refused _ => false
example : checkHeads [.Rec "{}" [], .Rec "S" []] ["%S"] := by decide +kernel
example : checkHeads [.Rec "S" [], .Rec "{}" []] ["%S"] := by decide +kernel
example : checkHeads [.Rec "{}" [], .Ctor "X" []] ["X", "%{}"] := by decide +kernel
"#,
            );
            assert_eq!(reduced.trim(), "true\n[\"x\", \"y\"]\n[KType.U8]");
            let value = p.parity(core);
            eprintln!("self_hosted_kayo_smoke {value}");
            assert_eq!(value, r#"finished:tuple(ok(str("int(42)")), tuple(err(str("non-exhaustive-match")), ok(str("some(int(3))"))))"#);
            assert_eq!(p.emit(core), 0);
            assert!(!p.build().contains("Built Spec"));
            let imports = core
                .with_tests(
                    core.tests
                        .iter()
                        .filter(|test| test.name == "self_hosted_private_import")
                        .cloned()
                        .collect(),
                )
                .expect("filter self_hosted_private_import");
            assert_eq!(imports.tests.len(), 1);
            p.emit(&imports);
            p.build();
            let value = p.parity(&imports);
            eprintln!("self_hosted_private_import {value}");
            assert_eq!(value, r#"finished:tuple(err(str("private-import")), tuple(ok(str("ok")), tuple(err(str("private-import")), ok(str("ok")))))"#);
        })
        .expect("self-hosting thread")
        .join()
        .expect("self-hosting");
}

#[test]
fn ordered_machines() {
    for (file, machine) in [
        ("38-machine-states-typestate.kayo", "Sm83Coroutine"),
        ("13-atomic-where-rollback.kayo", "Guarded"),
        ("14-input-driven-rules.kayo", "Calc"),
    ] {
        let p = Project::new(machine);
        let core = corpus(file);
        p.emit(&core);
        p.build();
        p.audit();
        p.parity(&core);
        p.probe(&format!("#check {machine}_step_sound\n#check {machine}_step_complete\n#check {machine}_step_deterministic\n#check {machine}_deterministic"));
        if machine == "Calc" {
            p.probe("example (hooks : __KayoHooks) (c : CalcCfg) : Calc_step_fn hooks c = .propNone := rfl");
        }
        if machine == "Guarded" {
            p.probe(
                r"
example : GuardedStep __KayoHooks.empty ⟨⟨10, false⟩, ()⟩ .auto (.ok ⟨⟨11, true⟩, ()⟩ (some .Committed)) :=
  Guarded_step_sound rfl
example : Guarded_step_fn __KayoHooks.empty ⟨⟨10, true⟩, ()⟩ = .propNone := rfl
#check Guarded_labeled_step_sound
#check Guarded_labeled_step_complete
#check Guarded_labeled_deterministic
#check Guarded_run_with_sound",
            );
        }
    }
}

#[test]
fn private_edits_comparator_and_adversarial_audit_bypasses() {
    let p = Project::new("incremental");
    let helper = p.0.join("helper.kayo");
    let main = p.0.join("main.kayo");
    fs::write(
        &main,
        "import helper::{visible}; fn entry(n: Int) -> Int { visible(n) } test t { entry(1) }",
    )
    .expect("main");
    let write = |n| {
        fs::write(
            &helper,
            format!(
                "fn hidden(n: Int) -> Int {{ n + {n} }} pub fn visible(n: Int) -> Int {{ hidden(n) }}"
            ),
        )
        .expect("helper");
        let changed = p.emit(&compile_project_or_path(&main).expect("compile").core);
        // Ensure Proof is a @[default_target] so `lake check` audits it.
        let lf = p.0.join("lakefile.lean");
        let lake = fs::read_to_string(&lf).expect("read lakefile");
        if !lake.contains("lean_lib Proof") {
            fs::write(
                &lf,
                format!("{lake}\n@[default_target] lean_lib Proof\nlean_lib Challenge\n"),
            )
            .expect("write lakefile");
        }
        changed
    };
    write(1);
    let proof = p.0.join("Proof.lean");
    let theorem = |binder: &str, statement: &str, body: &str| {
        fs::write(
            &proof,
            format!(
                "module\npublic import Spec\nopen KayoSpec\npublic theorem stable ({binder} : Int) : __kayo_fn_entry {binder} = {statement} := by {body}\n"
            ),
        )
        .expect("proof");
    };
    theorem("n", "__kayo_fn_visible n", "rfl");
    let audit_ok = success(&p.command("audit", &[]));
    assert!(audit_ok.contains("lake check accepted"), "{audit_ok}");

    let challenge = p.0.join("Challenge.lean");
    fs::write(
        &challenge,
        "import Spec\nopen KayoSpec\ntheorem stable (n : Int) : __kayo_fn_entry n = __kayo_fn_visible n := sorry\n",
    )
    .expect("challenge");
    let cfg = p.0.join("comparator.json");
    fs::write(
        &cfg,
        r#"{
  "challenge_module": "Challenge",
  "solution_module": "Proof",
  "theorem_names": ["stable"],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}"#,
    )
    .expect("comparator config");
    let cmp_ok = success(&p.command("compare", &["--config", "comparator.json"]));
    assert!(cmp_ok.contains("lake comparator accepted"), "{cmp_ok}");

    // Alpha-renamed binder and refactored proof still pass `lake comparator`.
    theorem("k", "__kayo_fn_visible k", "exact rfl");
    success(&p.command("compare", &["--config", "comparator.json"]));

    // Statement drift is rejected by `lake comparator`.
    theorem("k", "__kayo_fn_entry k", "rfl");
    let drift = p.command("compare", &["--config", "comparator.json"]);
    assert!(!drift.status.success(), "statement drift must fail: {}", log(&drift));
    theorem("k", "__kayo_fn_visible k", "rfl");
    success(&p.command("compare", &["--config", "comparator.json"]));
    fs::remove_file(&challenge).expect("remove challenge before build");

    // Private edit in helper only re-emits Spec/Helper.lean.
    let stamp = || {
        fs::metadata(p.0.join("Spec/Main.lean"))
            .expect("metadata")
            .modified()
            .expect("mtime")
    };
    let before = stamp();
    assert_eq!(write(2), 2); // Spec/Helper.lean + lakefile.lean (Spec/Main.lean unchanged)
    assert_eq!(stamp(), before);
    let build_out = success(&p.command("build", &["--heartbeats"]));
    assert!(build_out.contains("Spec.Helper"), "{build_out}");
}

#[test]
fn adversarial_audit_bypasses_all_fail_closed() {
    let p = Project::new("adversarial-bypasses");
    let main = p.0.join("main.kayo");
    fs::write(&main, "fn id(n: Int) -> Int { n } test t { id(1) }").expect("main");
    p.emit(&compile_project_or_path(&main).expect("compile").core);
    let lf = p.0.join("lakefile.lean");
    let lake = fs::read_to_string(&lf).expect("read lakefile");
    fs::write(&lf, format!("{lake}\n@[default_target] lean_lib Proof\n")).expect("write lakefile");
    let proof = p.0.join("Proof.lean");

    // Four adversarial negative bypass routes that formerly defeated `Audit.lean`:
    let bypass_cases = [
        (
            "debug.skipKernelTC",
            "import Spec\nset_option debug.skipKernelTC true in\ntheorem fake_false : False := by exact (unsafeCast () : False)\n",
        ),
        (
            "forged custom axiom",
            "import Spec\naxiom bogus : False\ntheorem fake : False := bogus\n",
        ),
        (
            "macro_rules hiding sorry",
            "import Spec\nmacro \"trust_me\" : tactic => `(tactic| exact sorryAx _ false)\ntheorem hidden_hole : False := by trust_me\n",
        ),
        (
            "non-total partial def (opaque in kernel)",
            "import Spec\npartial def loop (n : Nat) : Nat := loop n\n",
        ),
    ];
    for (label, body) in bypass_cases {
        fs::write(&proof, body).expect("write adversarial Proof.lean");
        let rejected = p.command("audit", &[]);
        assert!(
            !rejected.status.success(),
            "adversarial bypass `{label}` MUST be rejected by `kayo lean audit`, got:\n{}",
            log(&rejected)
        );
    }
}

#[test]
fn measured_and_fuel_recursion() {
    let p = Project::new("recursion");
    let core = corpus("06-decreases-recursion.kayo");
    p.emit(&core);
    p.build();
    p.parity(&core);
    p.probe("example : __kayo_fn_collatz_steps_fuel 0 6 0 = .timeout := rfl\n#check kayo_collatz_steps_fuel_mono");
    let bad = corpus("29-refuse-decreases-violation.kayo");
    let batch = emit_batch_lean_spec(&bad, &bad.tests.iter().collect::<Vec<_>>()).expect("batch");
    fs::write(p.0.join("Batch.lean"), batch).expect("batch file");
    let result = kayo_process::run(
        &ProcessSpec::new("lean")
            .current_dir(&p.0)
            .args(["--run", "Batch.lean"]),
    )
    .expect("batch run");
    assert!(success(&result).contains("refused:decreases-not-decreasing"));
}

#[test]
fn contextual_lr_and_ebnf() {
    let source = fs::read_to_string(
        root().join("semantics/kayo-lang/corpus/101-multi-nonterminal-grammar.kayo"),
    )
    .expect("grammar");
    let (grammar, _) = source
        .split_once("test multi_nonterminal")
        .expect("fixture test");
    let grammar_with_comments = grammar.replace(
        "Ws = \"[ \\\\t\\\\r\\\\n]+\",",
        "Ws = \"[ \\\\t\\\\r\\\\n]+\",\n    #[skip]\n    LineComment = \"//[^\\\\n]*\",\n    #[skip]\n    BlockComment = \"/\\\\*[^*]*\\\\*+(?:[^/*][^*]*\\\\*+)*/\",",
    );
    let core = elaborate_spec(&format!(
        r#"{grammar_with_comments}
test parse {{ MiniLang_parse_str("let x = /* skip */ f(1, 2) + 3 * 4; // tail") }}"#
    ))
    .expect("elaborate");
    let p = Project::new("grammar");
    p.emit(&core);
    p.build();
    assert!(p.parity(&core).contains("MiniExpr::Mul"));
}

#[test]
fn pattern_guards_and_refusals() {
    assert!(matches!(
        elaborate_spec("fn bad(b: Bool) -> Int { match b { true => 1 } }"),
        Err(kayo_dsl::lang::span::LangError::Refusal { code, .. }) if code == "non-exhaustive-match"
    ));
    let core = elaborate_spec(
        r"
struct Pair { a: Int, b: Int }
fn get(p: Pair) -> Int { match (p) { Pair { a, .. } => a } }
enum Op { Push { x: U8 }, Pop }
fn payload(op: Op) -> U8 { match op { Op::Push { x } => x, Op::Pop => 0 } }
fn same(p: (Int, Int)) -> Bool { match (p) { (x, x) => true, _ => false } }
fn bad(b: Bool) -> Int { match (b) { true => 1, false => 0 } }
test go { same((1, 2)) }
",
    )
    .expect("patterns");
    let core = core
        .try_reseal(|draft| {
            for name in ["same", "bad"] {
                let f = draft
                    .fns
                    .iter_mut()
                    .find(|f| f.name == name)
                    .expect("fixture");
                let kayo_dsl::lang::core_ir::Expr::Match { arms, .. } = &mut f.body else {
                    panic!("expected match in {name}");
                };
                assert_eq!(arms.len(), 2);
                arms.pop();
            }
        })
        .expect("reseal match arm drop");
    let p = Project::new("patterns");
    p.emit(&core);
    p.build();
    assert_eq!(p.parity(&core), "refused:non-exhaustive-match");
    p.probe(
        r#"
example : __kayo_fn_get ⟨3, 4⟩ = 3 := rfl
example : __kayo_fn_payload (.Push 7) = 7 := rfl
example : __kayo_fn_same (5, 5) = .ok true := rfl
example : __kayo_fn_bad false = .refused "non-exhaustive-match" := rfl
"#,
    );
}

#[test]
fn wide_numeric_boundaries() {
    let core = elaborate_spec(
        r"
fn take(x: U16) -> U16 { x }
fn narrow(n: U256) -> (U8, (U16, (U32, (U64, I64)))) {
    let a: U8 = U256::to_u8(n);
    let c: U64 = U256::to_u64(n);
    let b: U32 = U64::to_u32(c);
    let d: I64 = U64::to_i64(c);
    (a, (take(65535), (b, (c, d))))
}
fn mixed(n: U256, i: Int) -> (Bool, Bool) { (U256::to_int(n) == i, i != U256::to_int(n)) }
fn shifts(n: U256, i: U256) -> (U256, U256) { (n << i, n >> i) }
fn quotient(a: I64, b: I64) -> I64 { a / b }
test wide {
    let m: U256 = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;
    (narrow(m), (mixed(m, 0 - 1), (shifts(m, 256), (shifts(m, 18446744073709551616), (I64::checked_div(1, 0), quotient(0 - 7, 3))))))
}
",
    ).expect("wide integer program");
    let p = Project::new("wide");
    p.emit(&core);
    p.build();
    let result = p.parity(&core);
    assert!(result.starts_with("finished:"), "{result}");
    p.probe(
        r#"
example : __kayo_fn_quotient (Int64.ofInt 1) (Int64.ofInt 0) = .refused "div-by-zero" := rfl
example : __kayo_fn_quotient (Int64.ofInt (-9223372036854775808)) (Int64.ofInt (-1)) = .refused "int-overflow" := rfl
example : __kayo_fn_quotient (Int64.ofInt (-7)) (Int64.ofInt 3) = .ok (Int64.ofInt (-3)) := rfl
"#,
    );
}

#[test]
fn mapping_properties() {
    let core = elaborate_spec(
        r"
enum Mode { Low, High }
enum Flag { Off, On }
enum Instr { Halt, Copy(U8, U8), Load { dst: U8 } }
mapping command : U8 <-> Mode { 5 <-> Mode::Low, 9 <-> Mode::High }
mapping wide : U64 <-> Mode { 5 <-> Mode::Low, 300 <-> Mode::High }
mapping flag : Bool <-> Flag { false <-> Flag::Off, true <-> Flag::On }
mapping switch_mode : Mode <-> Flag { Mode::Low <-> Flag::On, Mode::High <-> Flag::Off }
mapping instruction : U8 <-> Instr {
  0 <-> Instr::Halt,
  bits![1:2, src:2, dst:4] <-> Instr::Copy(dst, src),
  bits![2:2, reg:6] <-> Instr::Load { dst: reg },
}
test go { instruction_decode(instruction_encode(Instr::Copy(12, 3))) }
",
    )
    .expect("mappings");
    let p = Project::new("mappings");
    p.emit(&core);
    p.build();
    p.audit();
    p.parity(&core);
    p.probe(
        r"
#check command_encode_decode_canonical
#check command_decode_encode_roundtrip
#check wide_encode_decode_canonical
#check wide_decode_encode_roundtrip
#check flag_encode_decode_canonical
#check flag_decode_encode_roundtrip
#check switch_mode_encode_decode_canonical
#check switch_mode_decode_encode_roundtrip
example (b : UInt8) (i : Instr) (h : __kayo_fn_instruction_decode b = some i) :
    __kayo_fn_instruction_encode i = b := instruction_encode_decode_canonical b i h
example (d s : UInt8) (hd : d.toNat < 16) (hs : s.toNat < 4) :
    __kayo_fn_instruction_decode (__kayo_fn_instruction_encode (.Copy d s)) = some (.Copy d s) :=
  instruction_decode_encode_roundtrip _ ⟨hd, hs⟩
example : ¬ instruction_well_formed (.Load 64) := by simp [instruction_well_formed]
",
    );
}

#[test]
fn readonly_and_refinement() {
    let core = elaborate_spec(
        r"
machine Base {
    tapes { readonly limit: U8, done: Bool }
    rule finish { done: false => true, }
}
machine Fast refines Base {
    override rule finish { done: false => true, }
}
machine Pair {
    tapes { readonly delta: U8, readonly cap: U8, count: U8 }
    rule tick { count: n => n + delta, } where { requires n < cap; }
    rule reset(value: U8) { count: _ => value }
}
test go { Fast::run({ limit: 1, done: false }).last.tapes.done }
",
    )
    .expect("machines");
    let p = Project::new("refinement");
    p.emit(&core);
    p.build();
    p.audit();
    p.parity(&core);
    p.probe(r"
#check Pair_reset_1_readonly_input
def related (a : FastCfg) (b : BaseCfg) := a.tapes.limit = b.tapes.limit ∧ a.tapes.done = b.tapes.done

theorem sim (hooks : __KayoHooks) : Fast_refines_Base hooks related := by
  constructor
  rintro a a' b ⟨ev, step⟩ ⟨limit, done⟩
  cases step with
  | auto ha =>
    cases ha with
    | rule_finish_0 hit =>
      dsimp only [Fast_rule_finish_0, Bind.bind, pure] at hit
      split at hit <;> cases hit
      refine ⟨⟨⟨b.tapes.limit, true⟩, ()⟩, .step ⟨none, .auto (.rule_finish_0 ?_)⟩ .refl, limit, rfl⟩
      simp_all [Base_rule_finish_0, Bind.bind, pure, KayoStepOut.toRule]
    | skip_finish_0 _ next => cases next

example (hooks : __KayoHooks) (a a' : FastCfg) (b : BaseCfg)
    (path : FastStar hooks a a') (r : related a b) :
    ∃ b', BaseStar hooks b b' ∧ related a' b' := (sim hooks).star path r

example (hooks : __KayoHooks) (I : BaseCfg → Prop) (inv : BasePreserved hooks I) :
    FastPreserved hooks (fun a => ∃ b, related a b ∧ I b) := (sim hooks).preserves inv

example (hooks : __KayoHooks) (a b : BaseCfg) (path : BaseStar hooks a b) :
    b.tapes.limit = a.tapes.limit := Base_readonly_star hooks a b path
example (hooks : __KayoHooks) (a b : PairCfg) (path : PairStar hooks a b) :
    (b.tapes.delta, b.tapes.cap) = (a.tapes.delta, a.tapes.cap) :=
  Pair_readonly_star hooks a b path
");
}

#[test]
fn earlier_mapping_arms_reserve_encodings() {
    let p = Project::new("reserved");
    let core = corpus("09-mapping-bits-codec.kayo");
    p.emit(&core);
    p.build();
    p.parity(&core);
    p.probe(
        r"
example : __kayo_fn_sm83_op_encode (.Ld 6 6) = 118 := by rfl
example : __kayo_fn_sm83_op_decode 118 = some .Halt := rfl
example : ¬ sm83_op_well_formed (.Ld 6 6) := by
  change ¬ (_ ∧ _ ∧ (118 : UInt8) ∉ [118])
  simp
example : __kayo_fn_sm83_op_decode (__kayo_fn_sm83_op_encode (.Ld 1 3)) = some (.Ld 1 3) := by
  apply sm83_op_decode_encode_roundtrip
  change (1 : UInt8).toNat < 8 ∧ (3 : UInt8).toNat < 8 ∧ (75 : UInt8) ∉ [118]
  decide +kernel
",
    );
}

#[test]
fn direct_operands_keep_refusal_order() {
    assert!(matches!(
        elaborate_spec("const bad: Bool = unconstrained<Bool>(); test t { bad }"),
        Err(kayo_dsl::lang::span::LangError::Refusal { code, .. }) if code == "const-eval-refused"
    ));
    let core = elaborate_spec(
        r"
struct Boxed { value: U8 }
enum Answer { Pair(U8, Bool), Named { firsta: Int, secondb: Int } }
fn pack(x: Boxed) -> Answer { Answer::Pair(x.value & 3, !(x.value == 0)) }
fn first(n: Int) -> Int { n / 0 }
fn second(n: Int) -> Int { assert(n == 0); n }
test go {
    let a = pack(new Boxed { value: 5 });
    let b = false && (second(1) == 2);
    (a, (b, Answer::Named { secondb: first(1), firsta: second(2) }))
}
",
    )
    .expect("operands");
    let p = Project::new("direct");
    p.emit(&core);
    let src = fs::read_to_string(p.0.join("Spec/Main.lean")).expect("generated source");
    let pack = src
        .split_once("def __kayo_fn_pack ")
        .expect("pack")
        .1
        .lines()
        .nth(1)
        .expect("body");
    assert!(!pack.contains('←'), "{pack}");
    p.build();
    assert_eq!(p.parity(&core), "refused:div-by-zero");
    p.probe("example : __kayo_fn_pack ⟨5⟩ = .Pair 1 true := rfl");
}

#[test]
fn audit_lists_generated_properties() {
    use kayo_dsl::lang::{
        audit::{AuditOptions, LegsSource, run_audit},
        compare::CompareLeg,
    };
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Cli,
        run_mutations: false,
        ..AuditOptions::default()
    };
    for (file, names) in [
        (
            "09-mapping-bits-codec.kayo",
            &[
                "sm83_op_encode_decode_canonical",
                "sm83_op_decode_encode_roundtrip",
            ][..],
        ),
        (
            "11-tapes-atomic-swap.kayo",
            &[
                "Swapper_readonly_step",
                "Swapper_readonly_star",
                "Swapper_step_complete",
                "Swapper_deterministic",
                "Swapper_step_deterministic",
            ][..],
        ),
    ] {
        let report =
            run_audit(&root().join("semantics/kayo-lang/corpus").join(file), &opts).expect("audit");
        let html = kayo_dsl::lang::audit::html::render_audit_html(&report, false);
        assert!(html.contains("pending or unverified"));
        assert!(!html.contains("0 sorry (kernel audit passed)"));
        let keys = if file.starts_with("09") {
            &["lean-roundtrips", "lean-canonical"][..]
        } else {
            &[
                "lean-step-sound",
                "lean-step-complete",
                "lean-determinism",
                "lean-readonly-step",
                "lean-readonly-star",
            ][..]
        };
        for key in keys {
            assert!(
                report.axes.iter().any(|a| a.key == *key && a.uncovered > 0),
                "{key}"
            );
        }
        for name in names {
            assert!(
                report
                    .proofs
                    .lean_theorems
                    .iter()
                    .any(|row| row.theorem_name == *name && !row.zero_sorry),
                "{name}"
            );
        }
    }
}

#[test]
fn labeled_steps_nonvacuous_laws_and_trace_translation_validation() {
    let prelude = root().join("lean/kayo-prelude");

    // 1. False `steps` law over an input rule MUST NOT close by `cases h` (no vacuous input skip).
    let input_false_law = elaborate_spec(
        r"
machine InputCounter {
    tapes { x: Int, }
    rule bump(d: Int) { x: v => v + d, }
}
law bad_monotone:
    forall [s1, s2] in InputCounter::steps. s2.tapes.x >= s1.tapes.x;
test t { InputCounter::init({ x: 0 }).bump(1).last.tapes.x }
",
    )
    .expect("elaborate input_false_law");
    kayo_dsl::lang::backend::lean::assert_false_law_unprovable_in_lean(
        &input_false_law,
        "bad_monotone",
        "intro hooks c1 c2 ev0 ev lbl h; cases h",
        &prelude,
    )
    .expect("input-rule false steps law must be unprovable in Lean");

    // 2. Request/response `steps` law with `s1.event == some(...)` MUST NOT be vacuous (`rfl`).
    let req_resp_false_law = elaborate_spec(
        r"
machine ReqResp emits Int {
    tapes { x: Int, }
    rule step { x: v => v + 1, } where { requires v < 5; emit v; }
}
law bad_req_resp:
    forall [s1, s2] in ReqResp::steps.
        match s1.event {
            Option::Some(_) => s2.tapes.x == 999,
            Option::None => true,
        };
test t { ReqResp::run({ x: 0 }).last.tapes.x }
",
    )
    .expect("elaborate req_resp_false_law");
    kayo_dsl::lang::backend::lean::assert_false_law_unprovable_in_lean(
        &req_resp_false_law,
        "bad_req_resp",
        "intro hooks c1 c2 ev0 ev lbl h; rfl",
        &prelude,
    )
    .expect("request/response false steps law must not close vacuously by rfl");

    // 3. `LawBody::Runs` statement quantifies over `hooks` and `Run hooks tr`.
    let runs_spec = elaborate_spec(
        r"
machine Counter {
    tapes { x: Int, }
    rule inc { x: v => v + 1, } where { requires v < 3; }
}
law ends_at_three:
    forall [first, .., last] in Counter::runs. last.tapes.x >= first.tapes.x;
test t { Counter::run({ x: 0 }) }
",
    )
    .expect("elaborate runs_spec");
    let emitted = kayo_dsl::lang::backend::Backend::emit(&LeanBackend, &runs_spec).expect("emit");
    let spec_src = &emitted
        .files
        .iter()
        .find(|f| f.path == "Spec.lean")
        .expect("Spec.lean")
        .contents;
    assert!(
        spec_src.contains("∀ (hooks : __KayoHooks) (tr : List CounterStepRec), CounterRun hooks tr →"),
        "LawBody::Runs must quantify over hooks and CounterRun hooks tr"
    );

    // 4. Lean Trace Translation Validation verifies a real CoreEval multi-step trace in Lean's kernel!
    let tv = kayo_dsl::lang::hillclimb::run_lean_trace_translation_validation(
        &[("counter".to_owned(), runs_spec)],
        &prelude,
    );
    assert!(tv.failures.is_empty(), "trace validation failed: {:?}", tv.failures);
    assert_eq!(tv.checked, 1);
    assert_eq!(tv.transitions, 3);
}

#[test]
fn exact_carriers_structural_keyord_wf_and_fuel_free_laws() {
    let core = elaborate_spec(
        r"
enum DeclOrder { Zebra, Alpha }
fn key_order() -> Map<DeclOrder, Int> {
    let m0: Map<DeclOrder, Int> = Map::empty();
    let m1 = Map::insert(m0, DeclOrder::Alpha, 2);
    Map::insert(m1, DeclOrder::Zebra, 1)
}
partial fn countdown(n: Int) -> Int {
    if n <= 0 { 0 } else { countdown(n - 1) }
}
law i64_upper_bound: forall x: I64. I64::to_int(x) < 9223372036854775808;
law map_wf_law: forall m: Map<DeclOrder, Int>. Map::contains(Map::insert(m, DeclOrder::Zebra, 1), DeclOrder::Zebra);
law partial_law: forall n: Int. countdown(n) == 0;
test t { key_order() }
",
    )
    .expect("elaborate");
    let p = Project::new("w3t2_carriers");
    p.emit(&core);
    p.build();
    let result = p.parity(&core);
    assert_eq!(
        result,
        "finished:map({ctor(DeclOrder::Zebra) => int(1), ctor(DeclOrder::Alpha) => int(2)})"
    );
    let main_src = fs::read_to_string(p.0.join("Spec/Main.lean")).expect("Main.lean");
    assert!(
        main_src.contains("(x : Int64)"),
        "I64 must emit as Int64: {main_src}"
    );
    assert!(
        main_src.contains("m.WF →"),
        "Map law parameter must carry unbundled WF hypothesis: {main_src}"
    );
    assert!(
        main_src.contains("FuelLawValid (fun __kayo_fuel => __kayo_law_partial_law_fuel __kayo_fuel __KayoHooks.empty n)"),
        "Law calling partial fn must emit non-vacuous FuelLawValid statement: {main_src}"
    );
    p.probe(
        r"
example : KayoKeyOrd.kLt DeclOrder.Zebra DeclOrder.Alpha = true := rfl
example : KayoKeyOrd.kLt DeclOrder.Alpha DeclOrder.Zebra = false := rfl
theorem i64_bound_holds : law_i64_upper_bound := by
  intro x
  simp only [__kayo_law_i64_upper_bound, pure, Outcome.ok.injEq, decide_eq_true_eq]
  have h := BitVec.toInt_lt (x := x.toBitVec)
  change x.toBitVec.toInt < 9223372036854775808
  omega
",
    );
}
