import Sm83Spec
import EvmSpec
import MiniKSpec

open KayoSpec
namespace KayoLangProofs

section
open KayoSpec.Sm83Spec

theorem sm83_terminal_unique (hooks : __KayoHooks) (a b c : Sm83Cfg)
    (ab : Sm83Star hooks a b) (ac : Sm83Star hooks a c)
    (hb : Terminal (Sm83StepRel hooks) b) (hc : Terminal (Sm83StepRel hooks) c) : b = c := by
  apply Deterministic.terminal_unique (Sm83_deterministic hooks) ab ac hb hc

theorem sm83_opcode_roundtrip (byte : UInt8) (op : Op)
    (decoded : __kayo_fn_sm83_op_decode byte = some op) :
    __kayo_fn_sm83_op_encode op = byte := by
  have allBytes : ∀ i : Fin 256,
      (match __kayo_fn_sm83_op_decode (UInt8.ofFin i) with
       | some v => __kayo_fn_sm83_op_encode v == UInt8.ofFin i
       | none => true) = true := by decide +kernel
  have h := allBytes byte.toFin
  change (match __kayo_fn_sm83_op_decode byte with
    | some v => __kayo_fn_sm83_op_encode v == byte
    | none => true) = true at h
  rw [decoded] at h
  exact eq_of_beq h

end

section
open KayoSpec.EvmSpec

theorem evm_terminal_unique (hooks : __KayoHooks) (a b c : MiniEvmCfg)
    (ab : MiniEvmStar hooks a b) (ac : MiniEvmStar hooks a c)
    (hb : Terminal (MiniEvmStepRel hooks) b) (hc : Terminal (MiniEvmStepRel hooks) c) : b = c := by
  apply Deterministic.terminal_unique (MiniEvm_deterministic hooks) ab ac hb hc

theorem evm_schedule_step (hooks : __KayoHooks) (a b : MiniEvmCfg)
    (step : MiniEvmStepRel hooks a b) :
    (b.tapes.g_base, b.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash) := by
  obtain ⟨ev, fired⟩ := step
  cases fired <;> rename_i hit
  all_goals
    dsimp only [MiniEvm_rule_exec_push_0, MiniEvm_rule_exec_add_1, MiniEvm_rule_exec_hash_2,
      Bind.bind, pure] at hit
    repeat split at hit
    all_goals cases hit <;> rfl

theorem evm_schedule_preserved (hooks : __KayoHooks) (a b : MiniEvmCfg)
    (steps : MiniEvmStar hooks a b) :
    (b.tapes.g_base, b.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash) := by
  exact steps.preserved (I := fun c =>
    (c.tapes.g_base, c.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash))
    (fun x y step same => (evm_schedule_step hooks x y step).trans same) rfl

end

section
open KayoSpec.MiniKSpec

theorem minik_substitution_iff (pat subj rhs result : KAst) :
    __kayo_fn_match_and_subst pat subj rhs = some result ↔
    ∃ x, pat = .Add (.Var x) (.Lit 0) ∧ subj = .Add result (.Lit 0) ∧ rhs = .Var x := by
  constructor
  · unfold __kayo_fn_match_and_subst
    intro hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    rename_i same
    cases eq_of_beq same
    cases hit
    rename_i pair
    exact ⟨_, (Prod.mk.inj pair).1, (Prod.mk.inj pair).2, rfl⟩
  · rintro ⟨x, rfl, rfl, rfl⟩
    simp [__kayo_fn_match_and_subst]

def minik_remaining (c : MiniKCompilerCfg) : Nat :=
  c.tapes.src_rules.length + (if c.tapes.rewritten then 0 else 1)

theorem minik_step (hooks : __KayoHooks) (a b : MiniKCompilerCfg)
    (step : MiniKCompilerStepRel hooks a b) :
    minik_remaining b + 1 = minik_remaining a ∧
    (a.tapes.kore_out = a.tapes.parsed_rules.map __kayo_fn_emit_kore_term →
     b.tapes.kore_out = b.tapes.parsed_rules.map __kayo_fn_emit_kore_term) := by
  obtain ⟨ev, fired⟩ := step
  cases fired <;> rename_i hit
  all_goals
    dsimp only [MiniKCompiler_rule_compile_rule_0, MiniKCompiler_rule_apply_k_rule_1,
      Bind.bind, pure, KayoRule.unwrap] at hit
    repeat split at hit
    all_goals cases hit <;> simp_all [minik_remaining, Nat.add_right_comm]

theorem minik_kore_preserved (hooks : __KayoHooks) (a b : MiniKCompilerCfg)
    (steps : MiniKCompilerStar hooks a b)
    (init : a.tapes.kore_out = a.tapes.parsed_rules.map __kayo_fn_emit_kore_term) :
    b.tapes.kore_out = b.tapes.parsed_rules.map __kayo_fn_emit_kore_term := by
  exact steps.preserved (I := fun c => c.tapes.kore_out =
    c.tapes.parsed_rules.map __kayo_fn_emit_kore_term)
    (fun x y step => (minik_step hooks x y step).2) init

theorem minik_trace_length (hooks : __KayoHooks) (a b : MiniKCompilerCfg) (n : Nat)
    (steps : StepsN (MiniKCompilerStepRel hooks) n a b) :
    minik_remaining b + n = minik_remaining a := by
  induction steps with
  | zero => rfl
  | succ step _ ih => rw [← Nat.add_assoc, ih, (minik_step hooks _ _ step).1]

end
end KayoLangProofs
