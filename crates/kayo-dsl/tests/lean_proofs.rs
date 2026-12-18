#![forbid(unsafe_code)]
//! Real zero-`sorry` Lean 4 theorem proofs over `LeanLayer`'s generated `Evm`, `Wasm` (+ Component
//! Model Canonical ABI), and `Mir` specifications, type-checked directly by live `lean` with
//! strict `#print axioms` verification (zero `sorry`, zero `axiom`, zero `native_decide`).

use kayo_dsl::lang::backend::Backend as _;
use kayo_dsl::lang::backend::lean::LeanBackend;
use kayo_dsl::lang::compare::lean_toolchain_available;
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::project::load_project;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn external_semantics_dir(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .join("semantics")
        .join(name)
}

fn machine_rule_simp_names(core: &CoreProgram, machine_name: &str) -> String {
    let mach = core
        .machines
        .iter()
        .find(|m| m.name == machine_name)
        .unwrap_or_else(|| panic!("missing machine `{machine_name}`"));
    let mut names = Vec::new();
    for (idx, r) in mach.rules.iter().enumerate() {
        if r.input.is_none() {
            names.push(format!("{machine_name}_rule_{}_{idx}_pure", r.name));
            names.push(format!("{machine_name}_rule_{}_{idx}", r.name));
        }
    }
    names.join(", ")
}

fn check_lean_proof_module(
    spec_name: &str,
    build_theorems: impl FnOnce(&CoreProgram) -> String,
    audited_theorems: &[&str],
) {
    if !lean_toolchain_available() {
        eprintln!("skipping lean proof test for `{spec_name}` (lean toolchain not on PATH)");
        return;
    }
    let dir = external_semantics_dir(spec_name);
    if !dir.join("kayo.toml").is_file() {
        eprintln!(
            "skipping lean proof test for `{spec_name}` (external semantics dir not visible in sandbox)"
        );
        return;
    }

    let proj = load_project(&dir).unwrap_or_else(|e| panic!("load `{spec_name}` project: {e}"));
    let emitted = LeanBackend
        .emit(&proj.core)
        .unwrap_or_else(|e| panic!("LeanBackend emit `{spec_name}`: {e}"));
    let spec_file = emitted
        .files
        .iter()
        .find(|f| f.path == "Spec.lean")
        .expect("LeanBackend must emit Spec.lean");
    let extra_theorems = build_theorems(&proj.core);

    // Audit emitted Spec.lean + proof appendix for forbidden shortcuts!
    for (label, text) in [
        ("Spec.lean", spec_file.contents.as_str()),
        ("proofs", extra_theorems.as_str()),
    ] {
        for forbidden in ["sorry", "admit", "native_decide", "\naxiom "] {
            assert!(
                !text.contains(forbidden),
                "`{spec_name}` {label} contains forbidden token `{forbidden}`"
            );
        }
    }

    let tmp = std::env::temp_dir().join(format!(
        "kayo-lean-proofs-{spec_name}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("create lean proof tempdir");

    let mut full_lean = spec_file.contents.clone();
    full_lean.push_str("\n-- ==========================================================\n");
    full_lean.push_str("-- Verified Zero-Sorry Theorems (checked by live Lean 4)\n");
    full_lean.push_str("-- ==========================================================\n");
    full_lean.push_str(&extra_theorems);
    for thm in audited_theorems {
        let _ = writeln!(full_lean, "\n#print axioms {thm}");
    }

    let proof_path = tmp.join("Proofs.lean");
    fs::write(&proof_path, &full_lean).expect("write Proofs.lean");

    let output = Command::new("lean")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude"))
        .arg(&proof_path)
        .output()
        .expect("invoke live lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let _ = fs::remove_dir_all(&tmp);

    assert!(
        output.status.success(),
        "Lean 4 proof checking failed for `{spec_name}`:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(
        !stdout.contains("sorryAx") && !stderr.contains("sorryAx"),
        "`{spec_name}` theorem depended on `sorryAx`!\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(
        !stdout.contains("Lean.ofReduceBool") && !stdout.contains("Lean.trustCompiler"),
        "`{spec_name}` theorem depended on unchecked compiler trust axiom!\nSTDOUT:\n{stdout}"
    );
    for thm in audited_theorems {
        assert!(
            stdout.contains(thm),
            "expected `#print axioms` output for `{thm}` in `{spec_name}`, got:\n{stdout}"
        );
    }
    eprintln!(
        "  [LEAN 4 PROVED] `{spec_name}` ({} theorems, 0 sorry, 0 trustCompiler)",
        audited_theorems.len()
    );
}

#[test]
fn lean4_zero_sorry_theorems_on_evm_spec() {
    check_lean_proof_module(
        "evm",
        |core| {
            let evm_rules = machine_rule_simp_names(core, "Evm");
            format!(
                r"
namespace KayoSpec

theorem core_opcode_byte_encode_injective (a b : FixedOp)
    (h : core_opcode_byte_encode a = core_opcode_byte_encode b) : a = b := by
  have ha := core_opcode_byte_roundtrip a
  have hb := core_opcode_byte_roundtrip b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

inductive EvmStepStar : EvmCfg → EvmCfg → Prop where
  | refl (c : EvmCfg) : EvmStepStar c c
  | step {{a b c : EvmCfg}} (h1 : EvmStep a b) (h2 : EvmStepStar b c) : EvmStepStar a c

theorem evm_step_star_trans {{a b c : EvmCfg}}
    (h1 : EvmStepStar a b) (h2 : EvmStepStar b c) : EvmStepStar a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact EvmStepStar.step hs (ih h2)

def evmStepN : Nat → EvmCfg → EvmCfg
  | 0, c => c
  | n + 1, c =>
      match EvmStep? c with
      | Option.some c' => evmStepN n c'
      | Option.none => c

theorem evm_step_n_sound (n : Nat) (c : EvmCfg) : EvmStepStar c (evmStepN n c) := by
  induction n generalizing c with
  | zero => exact EvmStepStar.refl c
  | succ k ih =>
      unfold evmStepN
      cases h : EvmStep? c with
      | none => exact EvmStepStar.refl c
      | some c' => exact EvmStepStar.step (Evm_step_sound c c' h) (ih c')

theorem evm_halted_no_frames_is_terminal (c : EvmCfg) (st : StatusCode)
    (hphase : c.tapes.phase = ExecPhase.Halted st)
    (hframes : c.tapes.frames = []) :
    EvmStep? c = Option.none := by
  unfold EvmStep?
  cases st <;> simp [hphase, hframes, {evm_rules}]

end KayoSpec
"
            )
        },
        &[
            "KayoSpec.core_opcode_byte_roundtrip",
            "KayoSpec.core_opcode_byte_encode_injective",
            "KayoSpec.Evm_step_sound",
            "KayoSpec.evm_step_star_trans",
            "KayoSpec.evm_step_n_sound",
            "KayoSpec.evm_halted_no_frames_is_terminal",
        ],
    );
}

#[test]
#[expect(clippy::too_many_lines)]
fn lean4_zero_sorry_theorems_on_wasm_and_component_abi_spec() {
    check_lean_proof_module(
        "wasm",
        |core| {
            let wasm_rules = machine_rule_simp_names(core, "Wasm");
            let comp_rules = machine_rule_simp_names(core, "ComponentRuntime");
            format!(
                r"
namespace KayoSpec

inductive WasmStepStar : WasmCfg → WasmCfg → Prop where
  | refl (c : WasmCfg) : WasmStepStar c c
  | step {{a b c : WasmCfg}} (h1 : WasmStep a b) (h2 : WasmStepStar b c) : WasmStepStar a c

def wasmStepN : Nat → WasmCfg → WasmCfg
  | 0, c => c
  | n + 1, c =>
      match WasmStep? c with
      | Option.some c' => wasmStepN n c'
      | Option.none => c

theorem wasm_step_n_sound (n : Nat) (c : WasmCfg) : WasmStepStar c (wasmStepN n c) := by
  induction n generalizing c with
  | zero => exact WasmStepStar.refl c
  | succ k ih =>
      unfold wasmStepN
      cases h : WasmStep? c with
      | none => exact WasmStepStar.refl c
      | some c' => exact WasmStepStar.step (Wasm_step_sound c c' h) (ih c')

theorem wasm_trapped_is_terminal (c : WasmCfg) (r : TrapReason)
    (h : c.tapes.status = WasmStatus.Trapped r) :
    WasmStep? c = Option.none := by
  unfold WasmStep?
  simp [h, {wasm_rules}]

theorem wasm_finished_is_terminal (c : WasmCfg)
    (h : c.tapes.status = WasmStatus.Finished) :
    WasmStep? c = Option.none := by
  unfold WasmStep?
  simp [h, {wasm_rules}]

inductive ComponentStepStar : ComponentRuntimeCfg → ComponentRuntimeCfg → Prop where
  | refl (c : ComponentRuntimeCfg) : ComponentStepStar c c
  | step {{a b c : ComponentRuntimeCfg}}
      (h1 : ComponentRuntimeStep a b) (h2 : ComponentStepStar b c) : ComponentStepStar a c

def componentStepN : Nat → ComponentRuntimeCfg → ComponentRuntimeCfg
  | 0, c => c
  | n + 1, c =>
      match ComponentRuntimeStep? c with
      | Option.some c' => componentStepN n c'
      | Option.none => c

theorem component_step_n_sound (n : Nat) (c : ComponentRuntimeCfg) :
    ComponentStepStar c (componentStepN n c) := by
  induction n generalizing c with
  | zero => exact ComponentStepStar.refl c
  | succ k ih =>
      unfold componentStepN
      cases h : ComponentRuntimeStep? c with
      | none => exact ComponentStepStar.refl c
      | some c' => exact ComponentStepStar.step (ComponentRuntime_step_sound c c' h) (ih c')

theorem component_trapped_is_terminal (c : ComponentRuntimeCfg) (r : CompTrap)
    (h : c.tapes.status = CompStatus.Trapped r) :
    ComponentRuntimeStep? c = Option.none := by
  unfold ComponentRuntimeStep?
  simp [h, {comp_rules}]

theorem component_empty_ops_is_terminal (c : ComponentRuntimeCfg)
    (h : c.tapes.ops = []) :
    ComponentRuntimeStep? c = Option.none := by
  unfold ComponentRuntimeStep?
  cases hs : c.tapes.status <;> simp [h, hs, {comp_rules}]

theorem cabi_is_valid_char_rejects_surrogate (hk : __KayoHooks) (cp : UInt32)
    (hlo : (0xd800 : UInt32) ≤ cp) (hhi : cp ≤ (0xdfff : UInt32)) :
    __kayo_fn_cabi_is_valid_char hk cp = KayoRes.ok false := by
  unfold __kayo_fn_cabi_is_valid_char
  have h1 : decide (cp >= (0xd800 : UInt32)) = true := decide_eq_true hlo
  have h2 : decide (cp <= (0xdfff : UInt32)) = true := decide_eq_true hhi
  by_cases h0 : cp <= (0x10ffff : UInt32)
  · simp [Bind.bind, Pure.pure, KayoRes.bind, h0, h1, h2]
  · simp [Bind.bind, Pure.pure, KayoRes.bind, h0]

theorem cabi_is_valid_char_accepts_ascii (hk : __KayoHooks) (cp : UInt32)
    (hascii : cp ≤ (0x7f : UInt32)) :
    __kayo_fn_cabi_is_valid_char hk cp = KayoRes.ok true := by
  unfold __kayo_fn_cabi_is_valid_char
  have hle : cp ≤ (0x10ffff : UInt32) := by
    rw [UInt32.le_iff_toNat_le] at hascii ⊢
    have h1 : (0x7f : UInt32).toNat = 0x7f := by decide
    have h2 : (0x10ffff : UInt32).toNat = 0x10ffff := by decide
    omega
  have hlt : ¬ (cp ≥ (0xd800 : UInt32)) := by
    intro hge
    change (0xd800 : UInt32) ≤ cp at hge
    rw [UInt32.le_iff_toNat_le] at hascii hge
    have h1 : (0x7f : UInt32).toNat = 0x7f := by decide
    have h2 : (0xd800 : UInt32).toNat = 0xd800 := by decide
    omega
  have hb1 : decide (cp <= (0x10ffff : UInt32)) = true := decide_eq_true hle
  have hb2 : decide (cp >= (0xd800 : UInt32)) = false := decide_eq_false hlt
  simp [Bind.bind, Pure.pure, KayoRes.bind, hb1, hb2]

theorem cabi_discriminant_size_le_four (hk : __KayoHooks) (n : UInt64) :
    ∃ s, __kayo_fn_cabi_discriminant_size hk n = KayoRes.ok s ∧ (1 : UInt64) ≤ s ∧ s ≤ (4 : UInt64) := by
  unfold __kayo_fn_cabi_discriminant_size
  by_cases h1 : n <= (256 : UInt64)
  · refine ⟨1, ?_, by decide, by decide⟩
    simp [Bind.bind, Pure.pure, KayoRes.bind, h1]
  · by_cases h2 : n <= (65536 : UInt64)
    · refine ⟨2, ?_, by decide, by decide⟩
      simp [Bind.bind, Pure.pure, KayoRes.bind, h1, h2]
    · refine ⟨4, ?_, by decide, by decide⟩
      simp [Bind.bind, Pure.pure, KayoRes.bind, h1, h2]

end KayoSpec
"
            )
        },
        &[
            "KayoSpec.Wasm_step_sound",
            "KayoSpec.wasm_step_n_sound",
            "KayoSpec.wasm_trapped_is_terminal",
            "KayoSpec.wasm_finished_is_terminal",
            "KayoSpec.ComponentRuntime_step_sound",
            "KayoSpec.component_step_n_sound",
            "KayoSpec.component_trapped_is_terminal",
            "KayoSpec.component_empty_ops_is_terminal",
            "KayoSpec.cabi_is_valid_char_rejects_surrogate",
            "KayoSpec.cabi_is_valid_char_accepts_ascii",
            "KayoSpec.cabi_discriminant_size_le_four",
        ],
    );
}

#[test]
fn lean4_zero_sorry_theorems_on_mir_spec() {
    check_lean_proof_module(
        "mir",
        |core| {
            let mir_rules = machine_rule_simp_names(core, "Mir");
            format!(
                r"
namespace KayoSpec

inductive MirStepStar : MirCfg → MirCfg → Prop where
  | refl (c : MirCfg) : MirStepStar c c
  | step {{a b c : MirCfg}} (h1 : MirStep a b) (h2 : MirStepStar b c) : MirStepStar a c

def mirStepN : Nat → MirCfg → MirCfg
  | 0, c => c
  | n + 1, c =>
      match MirStep? c with
      | Option.some c' => mirStepN n c'
      | Option.none => c

theorem mir_step_n_sound (n : Nat) (c : MirCfg) : MirStepStar c (mirStepN n c) := by
  induction n generalizing c with
  | zero => exact MirStepStar.refl c
  | succ k ih =>
      unfold mirStepN
      cases h : MirStep? c with
      | none => exact MirStepStar.refl c
      | some c' => exact MirStepStar.step (Mir_step_sound c c' h) (ih c')

theorem mir_returned_is_terminal (c : MirCfg) (v : Value)
    (h : c.tapes.phase = MirPhase.Returned v) :
    MirStep? c = Option.none := by
  unfold MirStep?
  simp [h, {mir_rules}, KayoOpt.propNone]

theorem mir_aborted_is_terminal (c : MirCfg) (e : MirError)
    (h : c.tapes.phase = MirPhase.Aborted e) :
    MirStep? c = Option.none := by
  unfold MirStep?
  simp [h, {mir_rules}, KayoOpt.propNone]

end KayoSpec
"
            )
        },
        &[
            "KayoSpec.Mir_step_sound",
            "KayoSpec.mir_step_n_sound",
            "KayoSpec.mir_returned_is_terminal",
            "KayoSpec.mir_aborted_is_terminal",
        ],
    );
}
