//! Live trace certification against the pinned Lean kernel and the symbolic engine.

use kayo_dsl::lang::{
    backend::{
        Backend,
        lean::{TOOLCHAIN, certify},
        symbolic::SymbolicBackend,
    },
    compile_project_or_path, elaborate_spec,
};
use kayo_kore::{Sentence, parse_definition};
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
            .args(["build", "-p", "kayo-cli", "--message-format=json"])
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
        for line in shared.lines().chain(src.lines()) {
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

    fn verify(&self, input: &Path, name: &str, steps: usize, probe: &str) {
        let out = Command::new(cli())
            .arg("certify")
            .arg(input)
            .args(["--machine", name, "--out"])
            .arg(&self.0)
            .args(["--build", "--audit"])
            .output()
            .expect("kayo certify");
        let report = success(&out);
        eprintln!("{report}");
        assert!(!report.contains("warning:"), "{report}");
        for msg in [
            "P3 hasStart passed",
            "P4 reachability and P2 final-output replay passed",
            "Logic-only isolation passed (72 KORE modules)",
            "0 forbidden tokens",
            "axioms #[propext, Classical.choice, Quot.sound]",
            "exported theorems",
            "Wall time",
        ] {
            assert!(report.contains(msg), "{report}");
        }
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
    Project::new("bank").verify(
        &corpus("17-law-steps-invariant-term.kayo"),
        "TokenBank",
        3,
        r"
example : __kayo_law_conservation_and_progress hooks trace = .ok true := trace_conservation_and_progress
example : (config 3).tapes = ⟨0, 10, 4⟩ := rfl
example : ∀ i : Node, (config i).tapes.alice.toNat + (config i).tapes.bob.toNat = 10 := by decide +kernel",
    );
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
}
