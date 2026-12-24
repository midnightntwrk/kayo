module
public import Spec.BuiltinsRangemap

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem has_range_zero (th : Theory) (t : KorePattern) :
    __kayo_fn_has_range_fuel 0 th t = .timeout := rfl

theorem has_range_raw_succ (__k : Nat) (th : Theory) (t : KorePattern) :
    runFuel kayo_has_range_step (__k + 1) (.call_has_range th t) =
      tagOutcome kayo_has_rangeOut.ret_has_range (KayoProg.run (__kayo_body_has_range th t) (runFuel kayo_has_range_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_range th t) (runFuel kayo_has_range_step __k) kayo_has_rangeOut.ret_has_range

theorem has_range_succ (__k : Nat) (th : Theory) (t : KorePattern) :
    __kayo_fn_has_range_fuel (__k + 1) th t = KayoProg.run (__kayo_body_has_range th t) (runFuel kayo_has_range_step __k) := by
  unfold __kayo_fn_has_range_fuel
  rw [has_range_raw_succ]
  cases KayoProg.run (__kayo_body_has_range th t) (runFuel kayo_has_range_step __k) <;> rfl

theorem has_range_dispatch (__k : Nat) (th : Theory) (t : KorePattern) :
    runFuel kayo_has_range_step __k (.call_has_range th t) = tagOutcome kayo_has_rangeOut.ret_has_range (__kayo_fn_has_range_fuel __k th t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_range_raw_succ, has_range_succ]

theorem has_range_return_tag (__k : Nat) (th : Theory) (t : KorePattern) (__out : kayo_has_rangeOut)
    (__h : runFuel kayo_has_range_step __k (.call_has_range th t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_range __v ∧ __kayo_fn_has_range_fuel __k th t = .ok __v := by
  rw [has_range_dispatch] at __h
  cases __r : __kayo_fn_has_range_fuel __k th t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_range_request_eval {ε : Type} (__k : Nat) (th : Theory) (t : KorePattern) :
    KayoProg.eval (__kayo_req_has_range (ε := ε) th t) (runFuel kayo_has_range_step __k) =
      match __kayo_fn_has_range_fuel __k th t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_range KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_range_dispatch]
  cases __kayo_fn_has_range_fuel __k th t <;> rfl

theorem has_range_request_run (__k : Nat) (th : Theory) (t : KorePattern) :
    KayoProg.run (__kayo_req_has_range (ε := Empty) th t) (runFuel kayo_has_range_step __k) = __kayo_fn_has_range_fuel __k th t := by
  unfold KayoProg.run
  rw [has_range_request_eval]
  cases __kayo_fn_has_range_fuel __k th t <;> rfl


end KayoSpec
