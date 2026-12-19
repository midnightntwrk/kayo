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
    std::env::var_os("KAYO_EXTERNAL_SEMANTICS_DIR")
        .map_or_else(
            || Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../semantics"),
            PathBuf::from,
        )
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
            names.push(format!("{machine_name}_rule_{}_{idx}", r.name));
        }
    }
    names.join(", ")
}

fn step_n_proof(machine: &str, prefix: &str) -> String {
    format!(
        r"
def {prefix}StepN (hooks : __KayoHooks) : Nat → {machine}Cfg → {machine}Cfg
  | 0, c => c
  | n + 1, c =>
      match {machine}_step_fn hooks c with
      | .ok (next, _) => {prefix}StepN hooks n next
      | _ => c

theorem {prefix}_step_n_sound (hooks : __KayoHooks) (n : Nat) (c : {machine}Cfg) :
    {machine}Star hooks c ({prefix}StepN hooks n c) := by
  induction n generalizing c with
  | zero => exact .refl
  | succ k ih =>
      unfold {prefix}StepN
      cases h : {machine}_step_fn hooks c with
      | ok pair =>
          obtain ⟨next, ev⟩ := pair
          exact .step ⟨ev, {machine}_step_sound h⟩ (ih next)
      | propNone | refused | timeout => exact .refl
"
    )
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
            let evm_steps = step_n_proof("Evm", "evm");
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

theorem evm_step_star_trans (hooks : __KayoHooks) {{a b c : EvmCfg}}
    (h1 : EvmStar hooks a b) (h2 : EvmStar hooks b c) : EvmStar hooks a c :=
  h1.trans h2

{evm_steps}

theorem evm_halted_no_frames_is_terminal (hooks : __KayoHooks) (c : EvmCfg) (st : StatusCode)
    (hphase : c.tapes.phase = ExecPhase.Halted st)
    (hframes : c.tapes.frames = []) :
    Evm_step_fn hooks c = .propNone := by
  unfold Evm_step_fn
  cases st <;> simp [hphase, hframes, kayoDispatch, {evm_rules}]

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
fn lean4_zero_sorry_theorems_on_wasm_and_component_abi_spec() {
    check_lean_proof_module(
        "wasm",
        |core| {
            let wasm_steps = step_n_proof("Wasm", "wasm");
            let wasm_rules = machine_rule_simp_names(core, "Wasm");
            let component_steps = step_n_proof("ComponentRuntime", "component");
            let comp_rules = machine_rule_simp_names(core, "ComponentRuntime");
            format!(
                r"
namespace KayoSpec

{wasm_steps}

theorem wasm_trapped_is_terminal (hooks : __KayoHooks) (c : WasmCfg) (r : TrapReason)
    (h : c.tapes.status = WasmStatus.Trapped r) :
    Wasm_step_fn hooks c = .propNone := by
  unfold Wasm_step_fn
  simp [h, kayoDispatch, {wasm_rules}]

theorem wasm_finished_is_terminal (hooks : __KayoHooks) (c : WasmCfg)
    (h : c.tapes.status = WasmStatus.Finished) :
    Wasm_step_fn hooks c = .propNone := by
  unfold Wasm_step_fn
  simp [h, kayoDispatch, {wasm_rules}]

{component_steps}

theorem component_trapped_is_terminal (hooks : __KayoHooks) (c : ComponentRuntimeCfg) (r : CompTrap)
    (h : c.tapes.status = CompStatus.Trapped r) :
    ComponentRuntime_step_fn hooks c = .propNone := by
  unfold ComponentRuntime_step_fn
  simp [h, kayoDispatch, {comp_rules}]

theorem component_empty_ops_is_terminal (hooks : __KayoHooks) (c : ComponentRuntimeCfg)
    (h : c.tapes.ops = []) :
    ComponentRuntime_step_fn hooks c = .propNone := by
  unfold ComponentRuntime_step_fn
  cases hs : c.tapes.status <;> simp [h, hs, kayoDispatch, {comp_rules}]

theorem cabi_is_valid_char_rejects_surrogate (cp : UInt32)
    (hlo : (0xd800 : UInt32) ≤ cp) (hhi : cp ≤ (0xdfff : UInt32)) :
    __kayo_fn_cabi_is_valid_char cp = false := by
  unfold __kayo_fn_cabi_is_valid_char
  have h1 : decide (cp >= (0xd800 : UInt32)) = true := decide_eq_true hlo
  have h2 : decide (cp <= (0xdfff : UInt32)) = true := decide_eq_true hhi
  by_cases h0 : cp <= (0x10ffff : UInt32)
  · simp [h0, h1, h2]
  · simp [h0]

theorem cabi_is_valid_char_accepts_ascii (cp : UInt32)
    (hascii : cp ≤ (0x7f : UInt32)) :
    __kayo_fn_cabi_is_valid_char cp = true := by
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
  simp [hb1, hb2]

theorem cabi_discriminant_size_le_four (n : UInt64) :
    ∃ s, __kayo_fn_cabi_discriminant_size n = s ∧ (1 : UInt64) ≤ s ∧ s ≤ (4 : UInt64) := by
  unfold __kayo_fn_cabi_discriminant_size
  by_cases h1 : n <= (256 : UInt64)
  · refine ⟨1, ?_, by decide, by decide⟩
    simp [h1]
  · by_cases h2 : n <= (65536 : UInt64)
    · refine ⟨2, ?_, by decide, by decide⟩
      simp [h1, h2]
    · refine ⟨4, ?_, by decide, by decide⟩
      simp [h1, h2]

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
            let mir_steps = step_n_proof("Mir", "mir");
            let mir_rules = machine_rule_simp_names(core, "Mir");
            format!(
                r"
namespace KayoSpec

{mir_steps}

theorem mir_returned_is_terminal (hooks : __KayoHooks) (c : MirCfg) (v : Value)
    (h : c.tapes.phase = MirPhase.Returned v) :
    Mir_step_fn hooks c = .propNone := by
  unfold Mir_step_fn
  simp [h, kayoDispatch, {mir_rules}]

theorem mir_aborted_is_terminal (hooks : __KayoHooks) (c : MirCfg) (e : MirError)
    (h : c.tapes.phase = MirPhase.Aborted e) :
    Mir_step_fn hooks c = .propNone := by
  unfold Mir_step_fn
  simp [h, kayoDispatch, {mir_rules}]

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
