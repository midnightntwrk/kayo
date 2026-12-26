module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem swaps_apart_zero (th : Theory) (marked : (List String)) (p : KorePattern) :
    __kayo_fn_swaps_apart_fuel 0 th marked p = .timeout := rfl

theorem swaps_apart_raw_succ (__k : Nat) (th : Theory) (marked : (List String)) (p : KorePattern) :
    runFuel kayo_swaps_apart_step (__k + 1) (.call_swaps_apart th marked p) =
      tagOutcome kayo_swaps_apartOut.ret_swaps_apart (KayoProg.run (__kayo_body_swaps_apart th marked p) (runFuel kayo_swaps_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_swaps_apart th marked p) (runFuel kayo_swaps_apart_step __k) kayo_swaps_apartOut.ret_swaps_apart

theorem swaps_apart_succ (__k : Nat) (th : Theory) (marked : (List String)) (p : KorePattern) :
    __kayo_fn_swaps_apart_fuel (__k + 1) th marked p = KayoProg.run (__kayo_body_swaps_apart th marked p) (runFuel kayo_swaps_apart_step __k) := by
  unfold __kayo_fn_swaps_apart_fuel
  rw [swaps_apart_raw_succ]
  cases KayoProg.run (__kayo_body_swaps_apart th marked p) (runFuel kayo_swaps_apart_step __k) <;> rfl

theorem swaps_apart_dispatch (__k : Nat) (th : Theory) (marked : (List String)) (p : KorePattern) :
    runFuel kayo_swaps_apart_step __k (.call_swaps_apart th marked p) = tagOutcome kayo_swaps_apartOut.ret_swaps_apart (__kayo_fn_swaps_apart_fuel __k th marked p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [swaps_apart_raw_succ, swaps_apart_succ]

theorem swaps_apart_return_tag (__k : Nat) (th : Theory) (marked : (List String)) (p : KorePattern) (__out : kayo_swaps_apartOut)
    (__h : runFuel kayo_swaps_apart_step __k (.call_swaps_apart th marked p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_swaps_apart __v ∧ __kayo_fn_swaps_apart_fuel __k th marked p = .ok __v := by
  rw [swaps_apart_dispatch] at __h
  cases __r : __kayo_fn_swaps_apart_fuel __k th marked p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem swaps_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (marked : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_swaps_apart (ε := ε) th marked p) (runFuel kayo_swaps_apart_step __k) =
      match __kayo_fn_swaps_apart_fuel __k th marked p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_swaps_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, swaps_apart_dispatch]
  cases __kayo_fn_swaps_apart_fuel __k th marked p <;> rfl

theorem swaps_apart_request_run (__k : Nat) (th : Theory) (marked : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_swaps_apart (ε := Empty) th marked p) (runFuel kayo_swaps_apart_step __k) = __kayo_fn_swaps_apart_fuel __k th marked p := by
  unfold KayoProg.run
  rw [swaps_apart_request_eval]
  cases __kayo_fn_swaps_apart_fuel __k th marked p <;> rfl


end KayoSpec
