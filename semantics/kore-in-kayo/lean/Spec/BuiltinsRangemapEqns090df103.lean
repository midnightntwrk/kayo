module
public import Spec.BuiltinsRangemap

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem touch_walk_zero (th : Theory) (p : KorePattern) (t : KorePattern) (acc : (Option (List (String × KorePattern)))) :
    __kayo_fn_touch_walk_fuel 0 th p t acc = .timeout := rfl

theorem touch_walk_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) (acc : (Option (List (String × KorePattern)))) :
    runFuel kayo_touch_walk_step (__k + 1) (.call_touch_walk th p t acc) =
      tagOutcome kayo_touch_walkOut.ret_touch_walk (KayoProg.run (__kayo_body_touch_walk th p t acc) (runFuel kayo_touch_walk_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_touch_walk th p t acc) (runFuel kayo_touch_walk_step __k) kayo_touch_walkOut.ret_touch_walk

theorem touch_walk_succ (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) (acc : (Option (List (String × KorePattern)))) :
    __kayo_fn_touch_walk_fuel (__k + 1) th p t acc = KayoProg.run (__kayo_body_touch_walk th p t acc) (runFuel kayo_touch_walk_step __k) := by
  unfold __kayo_fn_touch_walk_fuel
  rw [touch_walk_raw_succ]
  cases KayoProg.run (__kayo_body_touch_walk th p t acc) (runFuel kayo_touch_walk_step __k) <;> rfl

theorem touch_walk_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) (acc : (Option (List (String × KorePattern)))) :
    runFuel kayo_touch_walk_step __k (.call_touch_walk th p t acc) = tagOutcome kayo_touch_walkOut.ret_touch_walk (__kayo_fn_touch_walk_fuel __k th p t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [touch_walk_raw_succ, touch_walk_succ]

theorem touch_walk_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) (acc : (Option (List (String × KorePattern)))) (__out : kayo_touch_walkOut)
    (__h : runFuel kayo_touch_walk_step __k (.call_touch_walk th p t acc) = .ok __out) :
    ∃ __v : (Option (List (String × KorePattern))), __out = .ret_touch_walk __v ∧ __kayo_fn_touch_walk_fuel __k th p t acc = .ok __v := by
  rw [touch_walk_dispatch] at __h
  cases __r : __kayo_fn_touch_walk_fuel __k th p t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem touch_walk_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) (acc : (Option (List (String × KorePattern)))) :
    KayoProg.eval (__kayo_req_touch_walk (ε := ε) th p t acc) (runFuel kayo_touch_walk_step __k) =
      match __kayo_fn_touch_walk_fuel __k th p t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_touch_walk KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, touch_walk_dispatch]
  cases __kayo_fn_touch_walk_fuel __k th p t acc <;> rfl

theorem touch_walk_request_run (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) (acc : (Option (List (String × KorePattern)))) :
    KayoProg.run (__kayo_req_touch_walk (ε := Empty) th p t acc) (runFuel kayo_touch_walk_step __k) = __kayo_fn_touch_walk_fuel __k th p t acc := by
  unfold KayoProg.run
  rw [touch_walk_request_eval]
  cases __kayo_fn_touch_walk_fuel __k th p t acc <;> rfl


end KayoSpec
