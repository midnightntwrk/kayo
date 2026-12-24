module
public import Spec.Points

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem injects_between_zero (a : KoreSort) (b : KoreSort) (p : KorePattern) :
    __kayo_fn_injects_between_fuel 0 a b p = .timeout := rfl

theorem injects_between_raw_succ (__k : Nat) (a : KoreSort) (b : KoreSort) (p : KorePattern) :
    runFuel kayo_injects_between_step (__k + 1) (.call_injects_between a b p) =
      tagOutcome kayo_injects_betweenOut.ret_injects_between (KayoProg.run (__kayo_body_injects_between a b p) (runFuel kayo_injects_between_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_injects_between a b p) (runFuel kayo_injects_between_step __k) kayo_injects_betweenOut.ret_injects_between

theorem injects_between_succ (__k : Nat) (a : KoreSort) (b : KoreSort) (p : KorePattern) :
    __kayo_fn_injects_between_fuel (__k + 1) a b p = KayoProg.run (__kayo_body_injects_between a b p) (runFuel kayo_injects_between_step __k) := by
  unfold __kayo_fn_injects_between_fuel
  rw [injects_between_raw_succ]
  cases KayoProg.run (__kayo_body_injects_between a b p) (runFuel kayo_injects_between_step __k) <;> rfl

theorem injects_between_dispatch (__k : Nat) (a : KoreSort) (b : KoreSort) (p : KorePattern) :
    runFuel kayo_injects_between_step __k (.call_injects_between a b p) = tagOutcome kayo_injects_betweenOut.ret_injects_between (__kayo_fn_injects_between_fuel __k a b p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [injects_between_raw_succ, injects_between_succ]

theorem injects_between_return_tag (__k : Nat) (a : KoreSort) (b : KoreSort) (p : KorePattern) (__out : kayo_injects_betweenOut)
    (__h : runFuel kayo_injects_between_step __k (.call_injects_between a b p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_injects_between __v ∧ __kayo_fn_injects_between_fuel __k a b p = .ok __v := by
  rw [injects_between_dispatch] at __h
  cases __r : __kayo_fn_injects_between_fuel __k a b p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem injects_between_request_eval {ε : Type} (__k : Nat) (a : KoreSort) (b : KoreSort) (p : KorePattern) :
    KayoProg.eval (__kayo_req_injects_between (ε := ε) a b p) (runFuel kayo_injects_between_step __k) =
      match __kayo_fn_injects_between_fuel __k a b p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_injects_between KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, injects_between_dispatch]
  cases __kayo_fn_injects_between_fuel __k a b p <;> rfl

theorem injects_between_request_run (__k : Nat) (a : KoreSort) (b : KoreSort) (p : KorePattern) :
    KayoProg.run (__kayo_req_injects_between (ε := Empty) a b p) (runFuel kayo_injects_between_step __k) = __kayo_fn_injects_between_fuel __k a b p := by
  unfold KayoProg.run
  rw [injects_between_request_eval]
  cases __kayo_fn_injects_between_fuel __k a b p <;> rfl


end KayoSpec
