module
public import Spec.Rulings

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem off_rule_part_zero (p : KorePattern) :
    __kayo_fn_off_rule_part_fuel 0 p = .timeout := rfl

theorem off_rule_part_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_off_rule_part_step (__k + 1) (.call_off_rule_part p) =
      tagOutcome kayo_off_rule_partOut.ret_off_rule_part (KayoProg.run (__kayo_body_off_rule_part p) (runFuel kayo_off_rule_part_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_off_rule_part p) (runFuel kayo_off_rule_part_step __k) kayo_off_rule_partOut.ret_off_rule_part

theorem off_rule_part_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_off_rule_part_fuel (__k + 1) p = KayoProg.run (__kayo_body_off_rule_part p) (runFuel kayo_off_rule_part_step __k) := by
  unfold __kayo_fn_off_rule_part_fuel
  rw [off_rule_part_raw_succ]
  cases KayoProg.run (__kayo_body_off_rule_part p) (runFuel kayo_off_rule_part_step __k) <;> rfl

theorem off_rule_part_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_off_rule_part_step __k (.call_off_rule_part p) = tagOutcome kayo_off_rule_partOut.ret_off_rule_part (__kayo_fn_off_rule_part_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [off_rule_part_raw_succ, off_rule_part_succ]

theorem off_rule_part_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_off_rule_partOut)
    (__h : runFuel kayo_off_rule_part_step __k (.call_off_rule_part p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_off_rule_part __v ∧ __kayo_fn_off_rule_part_fuel __k p = .ok __v := by
  rw [off_rule_part_dispatch] at __h
  cases __r : __kayo_fn_off_rule_part_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem off_rule_part_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_off_rule_part (ε := ε) p) (runFuel kayo_off_rule_part_step __k) =
      match __kayo_fn_off_rule_part_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_off_rule_part KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, off_rule_part_dispatch]
  cases __kayo_fn_off_rule_part_fuel __k p <;> rfl

theorem off_rule_part_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_off_rule_part (ε := Empty) p) (runFuel kayo_off_rule_part_step __k) = __kayo_fn_off_rule_part_fuel __k p := by
  unfold KayoProg.run
  rw [off_rule_part_request_eval]
  cases __kayo_fn_off_rule_part_fuel __k p <;> rfl


end KayoSpec
