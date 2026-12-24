module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem free_elems_zero (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_free_elems_fuel 0 p acc = .timeout := rfl

theorem free_elems_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_free_elems_step (__k + 1) (.call_free_elems p acc) =
      tagOutcome kayo_free_elemsOut.ret_free_elems (KayoProg.run (__kayo_body_free_elems p acc) (runFuel kayo_free_elems_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_free_elems p acc) (runFuel kayo_free_elems_step __k) kayo_free_elemsOut.ret_free_elems

theorem free_elems_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_free_elems_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_free_elems p acc) (runFuel kayo_free_elems_step __k) := by
  unfold __kayo_fn_free_elems_fuel
  rw [free_elems_raw_succ]
  cases KayoProg.run (__kayo_body_free_elems p acc) (runFuel kayo_free_elems_step __k) <;> rfl

theorem free_elems_dispatch (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_free_elems_step __k (.call_free_elems p acc) = tagOutcome kayo_free_elemsOut.ret_free_elems (__kayo_fn_free_elems_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [free_elems_raw_succ, free_elems_succ]

theorem free_elems_return_tag (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) (__out : kayo_free_elemsOut)
    (__h : runFuel kayo_free_elems_step __k (.call_free_elems p acc) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_free_elems __v ∧ __kayo_fn_free_elems_fuel __k p acc = .ok __v := by
  rw [free_elems_dispatch] at __h
  cases __r : __kayo_fn_free_elems_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem free_elems_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.eval (__kayo_req_free_elems (ε := ε) p acc) (runFuel kayo_free_elems_step __k) =
      match __kayo_fn_free_elems_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_free_elems KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, free_elems_dispatch]
  cases __kayo_fn_free_elems_fuel __k p acc <;> rfl

theorem free_elems_request_run (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.run (__kayo_req_free_elems (ε := Empty) p acc) (runFuel kayo_free_elems_step __k) = __kayo_fn_free_elems_fuel __k p acc := by
  unfold KayoProg.run
  rw [free_elems_request_eval]
  cases __kayo_fn_free_elems_fuel __k p acc <;> rfl


end KayoSpec
