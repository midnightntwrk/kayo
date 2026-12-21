//! Kernel-checked composition and generated proofs in pinned Lake projects.
use kayo_dsl::lang::{
    backend::lean::{LeanBackend, MetaConfig, MetaKind, TOOLCHAIN, emit_meta},
    compile_project_or_path,
    core_eval::{EvalOutcome, eval_program},
    elaborate_spec,
};
use kayo_process::{ProcessOutput, ProcessSpec};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::OnceLock,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn checked(out: &ProcessOutput) -> String {
    let log = format!("{}{}", out.stdout_lossy(), out.stderr_lossy());
    assert!(
        out.success() && !log.contains("warning:") && !log.contains("error:"),
        "{log}"
    );
    log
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
        checked(&build)
            .lines()
            .filter_map(|s| serde_json::from_str::<serde_json::Value>(s).ok())
            .find_map(|v| {
                (v["target"]["name"] == "kayo")
                    .then(|| v["executable"].as_str().map(PathBuf::from))
                    .flatten()
            })
            .expect("CLI executable")
    })
}

struct Package(PathBuf);
impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
impl Package {
    fn new(id: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("kayo-meta-{}-{id}", std::process::id()));
        fs::create_dir(&dir).expect("fresh directory");
        Self(dir)
    }
    fn audit(&self) {
        assert_eq!(
            fs::read_to_string(self.0.join("lean-toolchain"))
                .expect("pin")
                .trim(),
            TOOLCHAIN
        );
        let log = checked(
            &kayo_process::run(
                &ProcessSpec::new(cli())
                    .args(["lean", "audit"])
                    .arg(&self.0),
            )
            .expect("audit"),
        );
        eprintln!("{}\n{log}", self.0.display());
        assert!(
            log.contains("lake check accepted"),
            "expected lake check acceptance, got: {log}"
        );
    }
    fn fixture(&self, source: &str) -> PathBuf {
        let file = self.0.join("fixture.kayo");
        fs::write(&file, source).expect("spec");
        file
    }
    fn generate(&self, file: &Path, machine: &str, kind: &str, args: &[&str], expected: &str) {
        // A failed one-step commutation leaves confluence open: only `nonconfluent` refutes it.
        let unproved_suffix = match expected {
            "theorem overlap"
            | "theorem nonconfluent"
            | "theorem violation"
            | "theorem interference" => Some("Counterexample.lean"),
            "theorem noncommuting" => Some("Inconclusive.lean"),
            _ => None,
        };
        let out = kayo_process::run(
            &ProcessSpec::new(cli())
                .args(["lean", "meta"])
                .arg(file)
                .args(["--machine", machine, "--kind", kind, "--out"])
                .arg(&self.0)
                .args(args),
        )
        .expect("generate proof");
        if unproved_suffix.is_some() {
            assert!(
                !out.success(),
                "meta generation without a proof must exit non-zero: {}",
                out.stdout_lossy()
            );
        } else {
            checked(&out);
        }
        let proof = fs::read_dir(&self.0)
            .expect("package")
            .flatten()
            .find(|e| {
                let fname = e.file_name().to_string_lossy().into_owned();
                fname.starts_with(&format!("{machine}Meta"))
                    && unproved_suffix.is_none_or(|suffix| fname.ends_with(suffix))
                    && fs::read_to_string(e.path()).is_ok_and(|s| s.contains(expected))
            })
            .expect("expected theorem")
            .path();
        let src = fs::read_to_string(proof).expect("proof");
        if unproved_suffix == Some("Inconclusive.lean") {
            assert!(
                !src.contains("Confluent") && !src.contains("theorem nonconfluent"),
                "an inconclusive module must not state a confluence verdict: {src}"
            );
            assert!(
                fs::read_dir(&self.0).expect("package").flatten().all(|e| !e
                    .file_name()
                    .to_string_lossy()
                    .ends_with("ConfluenceCounterexample.lean")),
                "a failed one-step commutation must not be reported as a counterexample"
            );
        }
        assert_eq!(
            src.lines()
                .filter(|l| l.contains("import "))
                .collect::<Vec<_>>(),
            ["import KayoPrelude", "import Spec"]
        );
        assert!(!src.contains("KoreLean") && !src.contains("partial def"));
    }
}

const LEDGER: &str = r"
machine Clock {
    tapes { ticks: Int, }
    rule tick { ticks: t => t + 1, }
}
machine Treasury {
    tapes { balance: Int, issued: Int, }
    rule credit { balance: b => b + 1, issued: i => i + 1, }
}
machine Worker {
    tapes { quota: Int, }
    states { Ready, Busy }
    rule start: Ready -> Busy { quota: q => q, }
}
machine LedgerCoord {
    tapes { clock: Clock, treasury: Treasury, workers: Pool<Worker>, }
    rule tick_clock() { clock: c => c.tick(), }
    rule credit_treasury() { treasury: t => t.credit(), }
    rule spawn_worker() { workers: w => Pool::spawn(w, Worker::init({ quota: 1 })), }
}
";

const PROOF: &str = r"
import KayoPrelude
import Spec
open KayoSpec
namespace LedgerProof
def Funded (c : TreasuryCfg) : Prop := 0 ≤ c.tapes.balance ∧ c.tapes.balance = c.tapes.issued

theorem funded (h : __KayoHooks) : Preserved (TreasuryStepRel h) Funded := by
  rintro a b ⟨ev, step⟩ hi
  cases step with
  | auto ha =>
    cases ha with
    | rule_credit_0 hit =>
      simp [Treasury_rule_credit_0, Bind.bind, Pure.pure, Funded, KayoLift.kLift, KayoInt.kAdd, kayoCheckInt, KayoStepOut.toRule] at *
      grind
    | skip_credit_0 _ next => cases next

def Valid (p : Pool__Worker) : Prop :=
  ∀ k w, p.items.get k = some w → k < p.next_id ∧ 0 < w.toCfg.tapes.quota ∧ w.toCfg.state = .Ready

def Good (c : LedgerCoordCfg) : Prop :=
  Funded c.tapes.treasury.toCfg ∧ Valid c.tapes.workers

def tick (a : LedgerCoordCfg) : LedgerCoordCfg :=
  { a with tapes.clock.ticks := a.tapes.clock.ticks + 1 }
def credit (a : LedgerCoordCfg) : LedgerCoordCfg :=
  { a with tapes.treasury.balance := a.tapes.treasury.balance + 1,
           tapes.treasury.issued := a.tapes.treasury.issued + 1 }

theorem tick_rule (h : __KayoHooks) {a b : LedgerCoordCfg} {ev}
    (hit : LedgerCoord_rule_tick_clock_0 h a = .ok (b, ev)) : b = tick a ∧ ev = none := by
  simp [LedgerCoord_rule_tick_clock_0, __kayo_checked_Clock__call_tick, Bind.bind, Pure.pure,
    KayoLift.kLift, KayoRes.bind, KayoInt.kAdd, kayoCheckInt, tick] at *
  repeat' (split at * <;> simp_all)
  all_goals grind

theorem credit_rule (h : __KayoHooks) {a b : LedgerCoordCfg} {ev}
    (hit : LedgerCoord_rule_credit_treasury_1 h a = .ok (b, ev)) :
    b = credit a ∧ ev = none ∧
    Treasury_rule_credit_0 h a.tapes.treasury.toCfg = .ok (b.tapes.treasury.toCfg, none) := by
  simp [LedgerCoord_rule_credit_treasury_1, __kayo_checked_Treasury__call_credit, Treasury_rule_credit_0,
    Bind.bind, Pure.pure, KayoLift.kLift, KayoRes.bind, KayoInt.kAdd, kayoCheckInt, credit,
    Treasury__Inst.toCfg] at *
  repeat' (split at * <;> simp_all)
  all_goals grind

theorem credit_step_via_bridge (h : __KayoHooks) (i i' : Treasury__Inst)
    (hit : __kayo_checked_Treasury__call_credit i = .ok i') :
    ∃ ev, TreasuryStep h i.toCfg .auto (.ok i'.toCfg ev) :=
  Treasury__call_credit_sound h i i' hit

theorem worker_step_via_bridge (h : __KayoHooks) (i i' : Worker__Inst)
    (hit : __kayo_fn_Worker__step_once i = some i') :
    ∃ ev, WorkerStep h i.toCfg .auto (.ok i'.toCfg ev) :=
  Worker__step_once_sound h i i' hit

theorem commute : tick ∘ credit = credit ∘ tick := rfl

inductive Action (h : __KayoHooks) : LedgerCoordCfg → LedgerCoordCfg → Prop where
  | t {a b ev} : LedgerCoord_rule_tick_clock_0 h a = .ok (b, ev) → Action h a b
  | c {a b ev} : LedgerCoord_rule_credit_treasury_1 h a = .ok (b, ev) → Action h a b
  | s {a b ev} : LedgerCoord_rule_spawn_worker_2 h a = .ok (b, ev) → Action h a b

theorem good (h : __KayoHooks) : Preserved (Action h) Good := by
  rintro a b step ⟨money,pool⟩
  cases step with
  | t hit =>
    obtain ⟨rfl, rfl⟩ := tick_rule h hit
    exact ⟨money,pool⟩
  | c hit =>
    obtain ⟨rfl, rfl, paid⟩ := credit_rule h hit
    exact ⟨funded h ⟨none, .auto (.rule_credit_0 paid)⟩ money,pool⟩
  | s hit =>
    simp [LedgerCoord_rule_spawn_worker_2, __kayo_fn_Pool__Worker__spawn,
      Bind.bind, Pure.pure, KayoLift.kLift, KayoRes.bind, KayoInt.kAdd] at hit
    by_cases tooBig : 18446744073709551615 < a.tapes.workers.next_id.toNat + 1
    · simp [tooBig] at hit
    simp [tooBig] at hit
    obtain ⟨rfl, rfl⟩ := hit
    refine ⟨money, ?_⟩
    intro k w lookup
    dsimp at lookup ⊢
    by_cases same : a.tapes.workers.next_id = k
    · subst k
      rw [KayoMap.get_insert_self] at lookup
      cases lookup
      exact ⟨by simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_one] at *; omega, by decide, rfl⟩
    rw [KayoMap.get_insert_ne _ _ _ _ same] at lookup
    obtain ⟨lt, rest⟩ := pool k w lookup
    exact ⟨by simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_one] at *; omega, rest⟩

theorem reachable (h : __KayoHooks) {a b} (run : Star (Action h) a b)
    (initial : Good a) : Good b := run.preserved (good h) initial
end LedgerProof
";

#[test]
fn ledger_composition() {
    let p = Package::new("ledger");
    let core = elaborate_spec(LEDGER).expect("ledger");
    let ledger = core
        .machines
        .iter()
        .find(|m| m.name == "LedgerCoord")
        .expect("hierarchical machine");
    assert_eq!(
        ledger
            .tapes
            .iter()
            .map(|t| t.name.as_str())
            .collect::<Vec<_>>(),
        ["clock", "treasury", "workers"]
    );
    for (r, t) in ledger.rules.iter().zip(&ledger.tapes) {
        assert_eq!(
            r.diffs
                .iter()
                .filter(|d| d.after.is_some())
                .map(|d| &d.tape)
                .collect::<Vec<_>>(),
            [&t.name]
        );
    }
    fs::write(p.0.join("LedgerProof.lean"), PROOF).expect("proof");
    p.generate(
        &p.fixture(LEDGER),
        "LedgerCoord",
        "confluence",
        &[],
        "theorem commute_1_2",
    );
    let lake_path = p.0.join("lakefile.lean");
    let mut lake = fs::read_to_string(&lake_path).expect("read lakefile");
    if !lake.contains("lean_lib LedgerProof") {
        lake.push_str("\n@[default_target] lean_lib LedgerProof\n");
        fs::write(&lake_path, lake).expect("write lakefile");
    }
    p.audit();
}

fn corpus(name: &str) -> PathBuf {
    root().join("semantics/kayo-lang/corpus").join(name)
}

#[test]
fn corpus_determinism_and_refusal() {
    for (file, machine) in [
        ("13-atomic-where-rollback.kayo", "Guarded"),
        ("38-machine-states-typestate.kayo", "Sm83Coroutine"),
    ] {
        let p = Package::new(machine);
        p.generate(
            &corpus(file),
            machine,
            "determinism",
            &[],
            "theorem unordered_terminal_unique",
        );
        p.audit();
    }
    let p = Package::new("states");
    let file = p.fixture(
        r"
machine Staged {
    tapes { flag: Bool, }
    states { Ready, Busy }
    rule start: Ready -> Busy { flag: false => true, }
    rule skip: Ready -> Busy { flag: true => false, }
    rule reset: Busy -> Ready { flag: _ => false, }
}",
    );
    p.generate(
        &file,
        "Staged",
        "determinism",
        &[],
        "theorem unordered_terminal_unique",
    );
    p.audit();
    let bad = compile_project_or_path(&corpus("29-refuse-decreases-violation.kayo"))
        .expect("recursion")
        .core;
    assert_eq!(
        eval_program(&bad),
        EvalOutcome::Refused("decreases-not-decreasing".to_owned())
    );
    assert!(
        emit_meta(
            &bad,
            "bad_rec",
            MetaKind::Determinism,
            &MetaConfig::default()
        )
        .is_err()
    );
    let p = Package::new("refusal");
    LeanBackend::write_modular_project(&bad, &p.0, &root().join("lean/kayo-prelude"))
        .expect("package");
    p.audit();
}

#[test]
fn disjoint_spends_and_conflicting_updates() {
    let p = Package::new("utxo");
    let file = p.fixture(
        r"
machine StarUTXO {
    tapes { slotA: Int, slotB: Int, paidA: Int, paidB: Int, }
    rule spend_a { slotA: x => 0, paidA: a => a + x, } where { requires x > 0; }
    rule spend_b { slotB: y => 0, paidB: b => b + y, } where { requires y > 0; }
}",
    );
    p.generate(
        &file,
        "StarUTXO",
        "confluence",
        &[],
        "theorem confluent_terminal_unique",
    );
    p.audit();
    let p = Package::new("conflict");
    let file = p.fixture(
        r"
machine Conflict {
    tapes { slot: Int, }
    states { Initial, Open }
    rule deposit: Open -> Open { slot: x => x + 1, }
    rule double: Open -> Open { slot: x => x * 2, }
}",
    );
    p.generate(&file, "Conflict", "determinism", &[], "theorem overlap");
    p.generate(&file, "Conflict", "confluence", &[], "theorem noncommuting");
    p.audit();
    let p = Package::new("read-dependency");
    let file = p.fixture(
        r"
machine ReadConflict {
    tapes { left: Int, right: Int, }
    rule add { left: x => x + 1, }
    rule use { left: x, right: y => z, } where { let z = x + y; }
}",
    );
    p.generate(
        &file,
        "ReadConflict",
        "confluence",
        &[],
        "theorem noncommuting",
    );
    p.audit();
}

#[test]
fn confluent_noncommuting_square_is_inconclusive_and_divergence_is_refuted() {
    // 0 -> 1, 0 -> 2, 1 -> 3, 2 -> 3 is confluent although `fork_a` and `fork_b` do not commute.
    let square = r"
machine Square {
    tapes { node: Int, }
    rule fork_a { node: 0 => 1, }
    rule fork_b { node: 0 => 2, }
    rule close_a { node: 1 => 3, }
    rule close_b { node: 2 => 3, }
}";
    let p = Package::new("square");
    p.generate(
        &p.fixture(square),
        "Square",
        "confluence",
        &[],
        "theorem noncommuting",
    );
    p.audit();
    // 1 -> 3 and 2 -> 4 end in distinct terminal configurations.
    let p = Package::new("divergent-square");
    p.generate(
        &p.fixture(&square.replace("node: 2 => 3", "node: 2 => 4")),
        "Square",
        "confluence",
        &[],
        "theorem nonconfluent",
    );
    p.audit();
}

#[test]
fn conservation_and_progress() {
    let p = Package::new("auto");
    p.generate(
        &corpus("17-law-steps-invariant-term.kayo"),
        "TokenBank",
        "invariant",
        &[],
        "c.tapes.alice.toNat + c.tapes.bob.toNat = supply.toNat",
    );
    p.audit();
    let bank = r"
machine Bank {
    tapes { balance: Int, reserve: Int, }
    rule pay { balance: b => b + 1, reserve: r => r - 1, } where { requires r > 0; }
}";
    for (name, src, expected) in [
        ("bank", bank.to_owned(), "theorem final_of_terminal"),
        ("inflation", bank.replace("r - 1", "r"), "theorem violation"),
    ] {
        let p = Package::new(name);
        p.generate(
            &p.fixture(&src),
            "Bank",
            "invariant",
            &[
                "--invariant",
                "balance + reserve == 10 && reserve >= 0 && balance >= 0",
                "--final",
                "reserve == 0",
            ],
            expected,
        );
        p.audit();
    }
}

#[test]
fn disclosure_and_public_event_leaks() {
    let compact = r"
machine Compact emits Int {
    tapes { witness: Int, nullifier: Int, reveal: Bool, spent: Bool, }
    rule spend {
        witness: w, nullifier: n => if r { w } else { n + 1 },
        reveal: r, spent: false => true,
    } where { emit n; }
}";
    for (name, src, expected) in [
        ("compact", compact.to_owned(), "theorem secure_events"),
        (
            "tape",
            compact.replace("if r { w } else { n + 1 }", "w"),
            "theorem interference",
        ),
        (
            "event",
            compact.replace("emit n", "emit w"),
            "theorem interference",
        ),
    ] {
        let p = Package::new(name);
        p.generate(
            &p.fixture(&src),
            "Compact",
            "noninterference",
            &[
                "--public",
                "nullifier,reveal,spent",
                "--secret",
                "witness",
                "--disclosure",
                "reveal",
            ],
            expected,
        );
        p.audit();
    }
    let core = elaborate_spec(compact).expect("compact");
    for key in ["witness", "missing"] {
        let cfg = MetaConfig {
            public_tapes: vec!["reveal".into()],
            disclosure: Some(key.into()),
            ..MetaConfig::default()
        };
        assert!(emit_meta(&core, "Compact", MetaKind::NonInterference, &cfg).is_err());
    }
}

#[test]
fn input_rule_noninterference_and_invariants() {
    // Input-rule machine leaking secret to public tape MUST be refuted with `theorem interference`!
    let input_leak = r"
machine InputLeak {
    tapes { pub_out: Int, secret: Int, }
    rule leak(x: Int) { pub_out: _ => s + x, secret: s, }
}";
    {
        let p = Package::new("input_leak");
        p.generate(
            &p.fixture(input_leak),
            "InputLeak",
            "noninterference",
            &["--public", "pub_out", "--secret", "secret"],
            "theorem interference",
        );
        p.audit();
    }
    // Secret-dependent refusal leak MUST be refuted with `theorem interference`!
    let refusal_leak = r"
machine RefusalLeak {
    tapes { pub_out: Int, secret: Int, }
    rule divide {
        pub_out: x => x / s,
        secret: s,
    }
}";
    {
        let p = Package::new("refusal_leak");
        p.generate(
            &p.fixture(refusal_leak),
            "RefusalLeak",
            "noninterference",
            &["--public", "pub_out", "--secret", "secret"],
            "theorem interference",
        );
        p.audit();
    }
    // Genuinely non-interferent input-rule machine MUST prove `theorem secure_labeled`!
    let input_safe = r"
machine InputSafe {
    tapes { pub_out: Int, secret: Int, }
    rule bump(x: Int) { pub_out: p => p + x, secret: s => s + 1, }
}";
    {
        let p = Package::new("input_safe");
        p.generate(
            &p.fixture(input_safe),
            "InputSafe",
            "noninterference",
            &["--public", "pub_out", "--secret", "secret"],
            "theorem secure_labeled",
        );
        p.audit();
    }
    // Input-rule invariant proof and counterexample violation!
    let input_inv = r"
machine InputInv {
    tapes { a: Int, b: Int, }
    rule transfer(x: Int) {
        a: av => av - x,
        b: bv => bv + x,
    } where { requires x >= 0; requires av >= x; }
}";
    {
        let p = Package::new("input_inv_ok");
        p.generate(
            &p.fixture(input_inv),
            "InputInv",
            "invariant",
            &["--invariant", "a + b == 10 && a >= 0"],
            "theorem preserved_labeled",
        );
        p.audit();
    }
    let input_inv_bad = r"
machine InputInvBad {
    tapes { a: Int, b: Int, }
    rule mint(x: Int) {
        a: av => av + x + 1,
        b: bv => bv,
    }
}";
    {
        let p = Package::new("input_inv_bad");
        p.generate(
            &p.fixture(input_inv_bad),
            "InputInvBad",
            "invariant",
            &["--invariant", "a + b == 10"],
            "theorem violation",
        );
        p.audit();
    }
}
