//! Live trace certification against the pinned Lean kernel and the symbolic engine.

use kayo_dsl::lang::{
    backend::{
        Backend,
        lean::{TOOLCHAIN, certify},
        symbolic::SymbolicBackend,
    },
    compile_project_or_path, elaborate_spec,
};
use kayo_kore::{Pattern, Sentence, parse_definition};
use std::{
    collections::BTreeSet,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::OnceLock,
};

struct Project(PathBuf);

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn log(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn success(o: &Output) -> String {
    let s = log(o);
    assert!(o.status.success(), "{s}");
    s
}

fn cli() -> &'static Path {
    static CLI: OnceLock<PathBuf> = OnceLock::new();
    CLI.get_or_init(|| {
        let build = Command::new(env!("CARGO"))
            .current_dir(root())
            .args([
                "build",
                "-j",
                "4",
                "-p",
                "kayo-cli",
                "--message-format=json",
            ])
            .output()
            .expect("build CLI");
        success(&build);
        String::from_utf8_lossy(&build.stdout)
            .lines()
            .filter_map(|s| serde_json::from_str::<serde_json::Value>(s).ok())
            .find_map(|v| {
                (v["target"]["name"] == "kayo")
                    .then(|| v["executable"].as_str().map(PathBuf::from))
                    .flatten()
            })
            .expect("kayo executable")
    })
}

impl Project {
    fn new(name: &str) -> Self {
        static DEPENDENCIES: OnceLock<()> = OnceLock::new();
        DEPENDENCIES.get_or_init(|| {
            success(
                &Command::new("lake")
                    .current_dir(root().join("lean/kayo-bridge"))
                    .arg("build")
                    .output()
                    .expect("build shared Lean dependencies"),
            );
        });
        let p = std::env::temp_dir().join(format!("kayo-certify-{}-{name}", std::process::id()));
        fs::create_dir(&p).expect("fresh project");
        Self(p)
    }
    fn read(&self, path: &str) -> String {
        fs::read_to_string(self.0.join(path)).expect("generated file")
    }
    fn lean(&self, source: &str) -> Output {
        assert_eq!(self.read("lean-toolchain").trim(), TOOLCHAIN);
        let mut child = Command::new("lake")
            .current_dir(&self.0)
            .args(["env", "lean", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("lake env lean");
        child
            .stdin
            .take()
            .expect("pipe")
            .write_all(source.as_bytes())
            .expect("Lean input");
        child.wait_with_output().expect("Lean output")
    }
    fn check_symbols(&self, machine: &str, expected: usize) {
        let src = self.read(&format!("Bridge/{machine}.lean"));
        assert_eq!(
            src.lines()
                .filter(|s| s.starts_with("import "))
                .collect::<Vec<_>>(),
            ["import KayoPrelude", "import Spec", "import KayoBridge"]
        );
        let def = parse_definition(&self.read("definition.kore")).expect("parse original KORE");
        let mut heads = BTreeSet::new();
        let shared = include_str!("../../../lean/kayo-bridge/KayoBridge/Encode.lean");
        for line in shared
            .lines()
            .take_while(|s| !s.starts_with("class Faithful"))
            .chain(src.lines())
        {
            let Some((_, rest)) = line.split_once("ctor \"") else {
                continue;
            };
            let (head, args) = rest.split_once("\" [").expect("encoder application");
            let args = args.strip_suffix(']').expect("argument list");
            let arity = if args.is_empty() {
                0
            } else {
                args.split(", ").count()
            };
            let found = def.modules.iter().flat_map(|m| &m.sentences).any(|s| {
                matches!(s, Sentence::SymbolDecl { symbol, arg_sorts, .. }
                    if symbol.as_str().as_bytes() == head.as_bytes() && arg_sorts.len() == arity)
            });
            assert!(found, "unmatched constructor {head}/{arity}");
            heads.insert(head);
        }
        assert_eq!(heads.len(), expected);
    }

    fn audit(&self) -> Output {
        Command::new("lake")
            .current_dir(&self.0)
            .args(["env", "lean", "--run", "tools/AuditBridge.lean"])
            .output()
            .expect("audit package")
    }

    fn check_audit(report: &str) {
        for msg in [
            "P3 hasStart passed",
            "P4 reachability and P2 final-output replay passed",
            "Logic-only isolation passed (72 KORE modules)",
            "0 forbidden tokens",
            "axioms #[propext, Classical.choice, Quot.sound]",
            "exported theorems",
            "KAYO-MACHINE matched",
        ] {
            assert!(report.contains(msg), "{report}");
        }
    }

    fn verify(&self, input: &Path, name: &str, steps: usize, probe: &str) {
        let out = Command::new(cli())
            .args(["lean", "certify"])
            .arg(input)
            .args(["--machine", name, "--out"])
            .arg(&self.0)
            .args(["--build", "--audit"])
            .output()
            .expect("kayo certify");
        let report = success(&out);
        eprintln!("{report}");
        assert!(!report.contains("warning:"), "{report}");
        assert!(report.contains("Wall time"), "{report}");
        Self::check_audit(&report);
        let general = if name == "HardwareGb" {
            assert!(report.contains(
                "EffectSim checked handled_forward_sim, handled_backward_sim and effect_swap_equiv"
            ));
            String::new()
        } else {
            assert!(report.contains("Evidence GeneralEquations"), "{report}");
            let equations = |file| {
                parse_definition(&self.read(file))
                    .expect("parsed theory")
                    .modules
                    .iter()
                    .flat_map(|m| &m.sentences)
                    .filter(|s| {
                        matches!(s, Sentence::Axiom {pattern, ..}
                        if !matches!(pattern.as_ref(), Pattern::Rewrites { .. }))
                    })
                    .count()
            };
            let clauses = equations("equations.kore") - equations("runtime.kore");
            assert!(clauses > 6);
            assert!(
                report.contains(&format!("EqSim checked {clauses} defining equations")),
                "{report}"
            );
            format!(
                r"
open KayoBridge KoreLean
example : Faithful {name}Cfg := inferInstance
example (n : Nat) (s : {name}Cfg) (p : Pat) :
    KoreSteps EqCert.combined n (toKore s) p ↔ ∃ u, p = toKore u ∧ StepsN transition n s u :=
  EqCert.withInputs.steps
example : EqSound EqCert.model EqCert.equations := EqCert.eqSound
example (n : Nat) (s : {name}Cfg) (p : Pat) :
    KoreSteps EqCert.projected n (toKore s) p ↔ ∃ u, p = toKore u ∧ StepsN ({name}StepRel hooks) n s u :=
  EqCert.arbitrary_length hooks n s p
example {{P : {name}Cfg → Prop}} {{s : {name}Cfg}} {{p : Pat}}
    (pres : {name}Preserved hooks P) (init : P s) (run : KoreStar EqCert.projected (toKore s) p) :
    ∃ u, p = toKore u ∧ P u := EqCert.invariant_transfer hooks pres init run"
            )
        };
        parse_definition(&self.read("equations.kore")).expect("parse machine equations");
        let core = compile_project_or_path(input).expect("compile").core;
        let bundle = certify(&core, name, None).expect("regenerate");
        assert_eq!(bundle.steps, steps);
        assert_eq!(bundle.constructors, 21);
        assert_eq!(bundle.write(&self.0).expect("incremental write"), 0);
        let original = SymbolicBackend
            .emit(&core)
            .expect("emit KORE")
            .files
            .into_iter()
            .find(|f| f.path == "definition.kore")
            .expect("definition");
        assert_eq!(
            self.read("definition.kore").as_bytes(),
            original.contents.as_bytes()
        );
        parse_definition(&self.read("trace.kore")).expect("parse driver KORE");
        self.check_symbols(name, bundle.constructors);
        success(&self.lean(&format!(r"import Bridge.{name}Certificates
open Bridge.{name} KayoSpec
example (t : Nat) : KoreLean.Bridge.Duration KayoBridge.Model.standard request t ↔ t = {steps} := duration_exact t
{general}
{probe}")));
    }
}

fn corpus(file: &str) -> PathBuf {
    root().join("semantics/kayo-lang/corpus").join(file)
}

#[test]
fn coroutine_and_tampering() {
    let p = Project::new("coroutine");
    p.verify(
        &corpus("38-machine-states-typestate.kayo"),
        "Sm83Coroutine",
        6,
        r"
example : (config 6).state = .Halted := rfl
example : ((config 6).tapes.a, (config 6).tapes.b) = (41, 99) := rfl
example : (config 6).tapes.ops = [.IncA] := rfl
example : handled (config 1) (config 2) := ⟨rfl, none, rfl⟩
example : handled (config 4) (config 5) := ⟨rfl, none, rfl⟩",
    );
    let original = p.read("Bridge/Sm83CoroutineCertificates.lean");
    for (from, to, diag) in [
        ("[key1]", "[key2]", "is false"),
        (
            r#""SortInt" []) "0""#,
            r#""SortInt" []) "1""#,
            "toKore (row 0)",
        ),
        ("\"99\"", "\"98\"", "toKore (row 5)"),
    ] {
        let edited = original.replacen(from, to, 1);
        assert_ne!(original, edited);
        let out = p.lean(&edited);
        assert!(
            !out.status.success() && log(&out).contains(diag),
            "{}",
            log(&out)
        );
    }
}

#[test]
fn guarded_bank() {
    let p = Project::new("bank");
    p.verify(
        &corpus("17-law-steps-invariant-term.kayo"),
        "TokenBank",
        3,
        r"
example : __kayo_law_conservation_and_progress hooks trace = .ok true := trace_conservation_and_progress
example : (config 3).tapes = ⟨0, 10, 4⟩ := rfl
example : ∀ i : Node, (config i).tapes.alice.toNat + (config i).tapes.bob.toNat = 10 := by decide +kernel
def inert : KoreModel := ⟨fun _ _ => stepStuck⟩
example : ¬ EqSound inert EqCert.equations := by
  intro sound
  have h := EqCert.rule0 sound hooks (config 0)
  exact (by decide +kernel : stepStuck ≠ EqCert.fields.output
    (EqCert.convert (TokenBank_rule_transfer_one_0 hooks (config 0)))) h",
    );
    let inert = p.lean(
        r"import Bridge.TokenBankEqCert
open KayoBridge Bridge.TokenBank
def inert : KoreModel := ⟨fun _ _ => stepStuck⟩
example : EqSound inert EqCert.equations := EqCert.eqSound",
    );
    assert!(
        !inert.status.success() && log(&inert).contains("Type mismatch"),
        "{}",
        log(&inert)
    );
    tamper_guard(&p);
}

#[test]
fn rollback_preserves_only_committed_event() {
    Project::new("event").verify(
        &corpus("13-atomic-where-rollback.kayo"),
        "Guarded",
        1,
        r"
example : (config 1).tapes = ⟨11, true⟩ := rfl
example : trace.map GuardedStepRec.event = [none, some .Committed] := rfl",
    );
}

#[test]
fn disjoint_guards() {
    Project::new("guards").verify(
        &corpus("47-z3-disjoint-guards-and-law.kayo"),
        "DisjointStepper",
        2,
        r"
example : __kayo_law_sum_conserved hooks trace = .ok true := trace_sum_conserved
example : (config 2).tapes = ⟨4, 4, 8⟩ := rfl",
    );
}

const LEDGER: &str = r"
machine Utxo {
    tapes { unspent: U64, paid: U64, }
    states { Available, Spent, }
    rule redeem: Available -> Spent {
        unspent: a => 0,
        paid: b => b + a,
    } where {
        requires a > 0;
        requires b == 0;
    }
}
law conserved:
    forall [s, t] in Utxo::steps.
        s.tapes.unspent + s.tapes.paid == t.tapes.unspent + t.tapes.paid;
test pay { Utxo::run({ unspent: 9, paid: 0 }).last.tapes }
";

#[test]
fn utxo_manifest() {
    let src = Project::new("manifest");
    fs::write(src.0.join("main.kayo"), LEDGER).expect("fixture");
    let input = src.0.join("kayo.toml");
    fs::write(
        &input,
        "[package]\nname = \"ledger\"\nentry = \"main.kayo\"\n",
    )
    .expect("manifest");
    Project::new("utxo").verify(
        &input,
        "Utxo",
        1,
        r"
example : (config 1).state = .Spent := rfl
example : (config 1).tapes = ⟨0, 9⟩ := rfl
example : __kayo_law_conserved hooks trace = .ok true := trace_conserved",
    );
}

#[test]
fn explicit_initial_configuration() {
    let mut core = elaborate_spec(&LEDGER.replace(
        "unspent: 9, paid: 0 }).last.tapes",
        "unspent: 0, paid: 9 })",
    ))
    .expect("closed run");
    let run = core.tests.remove(0).body;
    assert!(certify(&core, "Utxo", None).is_err());
    assert!(certify(&core, "Other", Some(&run)).is_err());
    let bundle = certify(&core, "Utxo", Some(&run)).expect("override test");
    assert_eq!(bundle.steps, 0);
    let p = Project::new("stationary");
    bundle.write(&p.0).expect("write stationary project");
    success(
        &Command::new("lake")
            .current_dir(&p.0)
            .arg("build")
            .output()
            .expect("build stationary case"),
    );
    Project::check_audit(&success(&p.audit()));
}

fn tamper_guard(p: &Project) {
    let files =
        ["definition.kore", "trace.kore", "equations.kore"].map(|file| (file, p.read(file)));
    for (file, src) in &files {
        let mut def = parse_definition(src).expect("parse emitted definition");
        let altered = parse_definition(&src.replacen(
            "LblBGt{}(Varp2:SortVal{}",
            "LblBGe{}(Varp2:SortVal{}",
            1,
        ))
        .expect("altered guard");
        let (module, extra) = def
            .modules
            .iter_mut()
            .zip(altered.modules)
            .find_map(|(module, other)| {
                let extra = other
                    .sentences
                    .into_iter()
                    .find(|s| !module.sentences.contains(s))?;
                Some((module, extra))
            })
            .expect("changed equation");
        module.sentences.push(extra);
        fs::write(p.0.join(file), def.to_kore_string()).expect("append rule");
    }
    let rejected = p.audit();
    assert!(
        !rejected.status.success() && log(&rejected).contains("uncertified operational equation"),
        "{}",
        log(&rejected)
    );
    for (file, src) in files {
        fs::write(p.0.join(file), src).expect("restore");
    }
    let runtime = p.read("runtime.kore");
    fs::write(p.0.join("runtime.kore"), format!("{runtime}\n")).expect("change runtime");
    let rejected = p.audit();
    assert!(
        !rejected.status.success() && log(&rejected).contains("runtime equation digest mismatch"),
        "{}",
        log(&rejected)
    );
    fs::write(p.0.join("runtime.kore"), runtime).expect("restore runtime");
    let original = p.read("definition.kore");
    let altered = original.replacen("LblBGt{}(Varp2:SortVal{}", "LblBGe{}(Varp2:SortVal{}", 1);
    assert_ne!(original, altered);
    let fixed = |source: &str| {
        parse_definition(source)
            .expect("valid KORE")
            .modules
            .into_iter()
            .flat_map(|m| m.sentences)
            .filter(|s| match s {
                Sentence::Axiom { pattern, .. } => {
                    matches!(pattern.as_ref(), Pattern::Rewrites { .. })
                }
                _ => true,
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(fixed(&original), fixed(&altered));
    fs::write(p.0.join("definition.kore"), &altered).expect("change guard");
    let audit = p.audit();
    assert!(
        !audit.status.success()
            && log(&audit).contains("defining equation mismatch in definition.kore"),
        "{}",
        log(&audit)
    );
    for file in ["trace.kore", "equations.kore"] {
        let path = p.0.join(file);
        let src = p.read(file);
        let updated = src.replacen("LblBGt{}(Varp2:SortVal{}", "LblBGe{}(Varp2:SortVal{}", 1);
        assert_ne!(src, updated);
        fs::write(path, updated).expect("change matching guard");
    }
    let out = Command::new("lake")
        .current_dir(&p.0)
        .arg("build")
        .output()
        .expect("rebuild after tampering");
    assert!(
        !out.status.success() && log(&out).contains("EqSim equation mismatch for LblR'TokenBank'0"),
        "{}",
        log(&out)
    );
}

#[test]
fn one_shot_busmem() {
    let src = Project::new("busmem");
    let input = src.0.join("reads.kayo");
    fs::write(
        &input,
        r"
effect BusMem {
    fn read(addr: U16) -> U8;
}

machine Sm83 [BusMem] {
    tapes { pc: U16, a: U8, }
    rule step_instr() {
        pc: p => U16::wrapping_add(p, 1),
        a: _ => byte,
    } where {
        let byte = BusMem::read(p);
    }
}

machine Bus {
    tapes { rom: List<U8>, }
    rule read(addr: U16) -> U8 {
        rom: r,
    } where {
        List::get_or(r, U16::to_u64(addr), 0)
    }
}

machine HardwareGb {
    tapes { cpu: Sm83, bus: Bus, fuel: U64, }
    rule cycle {
        cpu: c => c1,
        bus: b => b1,
        fuel: f => f - 1,
    } where {
        requires f > 0;
        let (c1, b1) = handle c.step_instr() with BusMem => b;
    }
}
test reads {
    HardwareGb::run({
        cpu: Sm83::init({ pc: 0, a: 0 }),
        bus: Bus::init({ rom: [41, 99] }),
        fuel: 2,
    }).last.tapes.cpu.a
}
",
    )
    .expect("effect fixture");
    Project::new("hardware").verify(
        &input,
        "HardwareGb",
        2,
        r"
open KayoBridge EffectCert
example : (config 1).tapes.cpu.a = 41 := rfl
example : (config 2).tapes.cpu.a = 99 := rfl
example : (config 2).tapes.cpu.pc = 2 := rfl
example : KoreSteps internal.rules 2 (internal.encode (splitCfg (config 0)))
    (internal.encode (splitCfg (config 2))) :=
  forward_sim_steps (s := config 0) (u := config 2) (EffectCert.handled_forward_sim hooks)
    (.succ (b := config 1) (show HardwareGbStepRel hooks (config 0) (config 1) from ⟨none, HardwareGb_step_sound rfl⟩)
      (.succ (show HardwareGbStepRel hooks (config 1) (config 2) from ⟨none, HardwareGb_step_sound rfl⟩) .zero))
example (c : ClientState) (b : Bus__Inst) :
    SwapEquiv internal (external ⟨read b⟩) (paired ⟨read b⟩) c b 0 :=
  EffectCert.effect_swap_equiv _ _ _ _ (fun _ => rfl)",
    );
}

#[test]
fn certification_is_independent_of_example_names() {
    fn scan(dir: &Path, extension: &str) {
        for entry in fs::read_dir(dir).expect("source directory") {
            let path = entry.expect("source file").path();
            if path.is_dir() {
                scan(&path, extension);
            } else if path.extension().is_some_and(|e| e == extension) {
                let source = fs::read_to_string(&path).expect("source");
                for word in source.split(|c: char| !c.is_ascii_alphanumeric() && c != '-') {
                    let lower = word.to_ascii_lowercase();
                    if let Some(suffix) = lower.strip_prefix("ca") {
                        let number = suffix.trim_start_matches('-');
                        assert!(
                            !number.starts_with(|c: char| c.is_ascii_digit()),
                            "{} contains a ticket label {word}",
                            path.display()
                        );
                    }
                }
                for machine in [
                    "Sm83Coroutine",
                    "TokenBank",
                    "DisjointStepper",
                    "MiniEvm",
                    "Sm83Spec",
                    "EvmSpec",
                    "Guarded",
                    "Utxo",
                    "MeteredCounter",
                    "TaskQueue",
                ] {
                    assert!(
                        !source.contains(machine),
                        "{} mentions {machine}",
                        path.display()
                    );
                }
            }
        }
    }
    scan(&root().join("crates/kayo-dsl/src"), "rs");
    scan(&root().join("lean/kayo-bridge/KayoBridge"), "lean");
}

#[test]
fn guarded_multi_tape() {
    let src = Project::new("guarded_multi_tape_source");
    let input = src.0.join("main.kayo");
    fs::write(
        &input,
        r"
machine MeteredCounter {
    tapes { budget: U16, total: U32, enabled: Bool, }
    rule charge {
        enabled: true,
        total: n => n + 3,
        budget: b => b - 2,
    } where {
        requires b >= 2;
        requires n < 100;
    }
    rule close {
        enabled: true => false,
        budget: b,
    } where { requires b < 2; }
}
test metered { MeteredCounter::run({ budget: 7, total: 2, enabled: true }).last.tapes }
",
    )
    .expect("held-out machine");
    Project::new("guarded_multi_tape").verify(
        &input,
        "MeteredCounter",
        4,
        r"
example : (config 3).tapes = ⟨1, 11, true⟩ := rfl
example : (config 4).tapes = ⟨1, 11, false⟩ := rfl",
    );
}

#[test]
fn typestate_list_with_inputs() {
    let src = Project::new("typestate_list_with_inputs_source");
    let input = src.0.join("main.kayo");
    fs::write(
        &input,
        r"
enum Job { Fast, Slow }
machine TaskQueue {
    tapes { pending: List<Job>, current: Job, completed: U64, }
    states { Ready, Busy, Finished, }
    rule take: Ready -> Busy {
        pending: [job, rest @ ..] => rest,
        current: _ => job,
    }
    rule finish(count: U64): Busy -> Ready {
        completed: n => n + count,
    }
    rule stop: Ready -> Finished {
        pending: [],
    }
}
test drain {
    let t = TaskQueue::run({ pending: [Job::Fast, Job::Slow], current: Job::Slow, completed: 0 })
      handle { Busy => finish(1), };
    t.last.tapes
}
",
    )
    .expect("held-out machine");
    Project::new("typestate_list_with_inputs").verify(
        &input,
        "TaskQueue",
        5,
        r"
example : (config 1).state = .Busy := rfl
example : handled (config 1) (config 2) := ⟨rfl, none, rfl⟩
example : handled (config 3) (config 4) := ⟨rfl, none, rfl⟩
example : KoreStep EqCert.combined (toKore (config 1)) (toKore (config 2)) :=
  EqCert.withInputs.forward (.inr ⟨rfl, none, rfl⟩)
example : (config 5).state = .Finished := rfl
example : (config 5).tapes = ⟨[], .Slow, 2⟩ := rfl",
    );
}

#[test]
fn strict_certification_rejects_trace_downgrade() {
    use kayo_dsl::lang::backend::lean::certify::CertificateEvidence;
    let project = Project::new("callable");
    let input = project.0.join("main.kayo");
    let src = "machine Input { tapes { value: U8 } rule put(n: U8) { value: _ => n } } test t { Input::run({ value: 0 }) }";
    fs::write(&input, src).expect("source");
    let core = elaborate_spec(src).expect("compile");
    assert_eq!(
        certify(&core, "Input", None).expect("certify").evidence,
        CertificateEvidence::TraceOnly
    );
    let out = Command::new(cli())
        .args(["lean", "certify"])
        .arg(input)
        .args(["--machine", "Input", "--require-equations", "--out"])
        .arg(project.0.join("out"))
        .output()
        .expect("CLI");
    assert!(
        !out.status.success() && log(&out).contains("TraceOnly"),
        "{}",
        log(&out)
    );
}
