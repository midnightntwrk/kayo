module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem generator_part_zero (p : KorePattern) :
    __kayo_fn_generator_part_fuel 0 p = .timeout := rfl

theorem generator_part_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_generator_part_step (__k + 1) (.call_generator_part p) =
      tagOutcome kayo_generator_partOut.ret_generator_part (KayoProg.run (__kayo_body_generator_part p) (runFuel kayo_generator_part_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_generator_part p) (runFuel kayo_generator_part_step __k) kayo_generator_partOut.ret_generator_part

theorem generator_part_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_generator_part_fuel (__k + 1) p = KayoProg.run (__kayo_body_generator_part p) (runFuel kayo_generator_part_step __k) := by
  unfold __kayo_fn_generator_part_fuel
  rw [generator_part_raw_succ]
  cases KayoProg.run (__kayo_body_generator_part p) (runFuel kayo_generator_part_step __k) <;> rfl

theorem generator_part_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_generator_part_step __k (.call_generator_part p) = tagOutcome kayo_generator_partOut.ret_generator_part (__kayo_fn_generator_part_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [generator_part_raw_succ, generator_part_succ]

theorem generator_part_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_generator_partOut)
    (__h : runFuel kayo_generator_part_step __k (.call_generator_part p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_generator_part __v ∧ __kayo_fn_generator_part_fuel __k p = .ok __v := by
  rw [generator_part_dispatch] at __h
  cases __r : __kayo_fn_generator_part_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem generator_part_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_generator_part (ε := ε) p) (runFuel kayo_generator_part_step __k) =
      match __kayo_fn_generator_part_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_generator_part KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, generator_part_dispatch]
  cases __kayo_fn_generator_part_fuel __k p <;> rfl

theorem generator_part_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_generator_part (ε := Empty) p) (runFuel kayo_generator_part_step __k) = __kayo_fn_generator_part_fuel __k p := by
  unfold KayoProg.run
  rw [generator_part_request_eval]
  cases __kayo_fn_generator_part_fuel __k p <;> rfl


end KayoSpec
