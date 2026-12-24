module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem wide_arg_zero (p : KorePattern) :
    __kayo_fn_wide_arg_fuel 0 p = .timeout := rfl

theorem wide_arg_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_wide_arg_step (__k + 1) (.call_wide_arg p) =
      tagOutcome kayo_wide_argOut.ret_wide_arg (KayoProg.run (__kayo_body_wide_arg p) (runFuel kayo_wide_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_wide_arg p) (runFuel kayo_wide_arg_step __k) kayo_wide_argOut.ret_wide_arg

theorem wide_arg_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_wide_arg_fuel (__k + 1) p = KayoProg.run (__kayo_body_wide_arg p) (runFuel kayo_wide_arg_step __k) := by
  unfold __kayo_fn_wide_arg_fuel
  rw [wide_arg_raw_succ]
  cases KayoProg.run (__kayo_body_wide_arg p) (runFuel kayo_wide_arg_step __k) <;> rfl

theorem wide_arg_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_wide_arg_step __k (.call_wide_arg p) = tagOutcome kayo_wide_argOut.ret_wide_arg (__kayo_fn_wide_arg_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [wide_arg_raw_succ, wide_arg_succ]

theorem wide_arg_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_wide_argOut)
    (__h : runFuel kayo_wide_arg_step __k (.call_wide_arg p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_wide_arg __v ∧ __kayo_fn_wide_arg_fuel __k p = .ok __v := by
  rw [wide_arg_dispatch] at __h
  cases __r : __kayo_fn_wide_arg_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem wide_arg_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_wide_arg (ε := ε) p) (runFuel kayo_wide_arg_step __k) =
      match __kayo_fn_wide_arg_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_wide_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, wide_arg_dispatch]
  cases __kayo_fn_wide_arg_fuel __k p <;> rfl

theorem wide_arg_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_wide_arg (ε := Empty) p) (runFuel kayo_wide_arg_step __k) = __kayo_fn_wide_arg_fuel __k p := by
  unfold KayoProg.run
  rw [wide_arg_request_eval]
  cases __kayo_fn_wide_arg_fuel __k p <;> rfl


theorem hooked_call_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_hooked_call_fuel 0 th p = .timeout := rfl

theorem hooked_call_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_hooked_call_step (__k + 1) (.call_hooked_call th p) =
      tagOutcome kayo_hooked_callOut.ret_hooked_call (KayoProg.run (__kayo_body_hooked_call th p) (runFuel kayo_hooked_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hooked_call th p) (runFuel kayo_hooked_call_step __k) kayo_hooked_callOut.ret_hooked_call

theorem hooked_call_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_hooked_call_fuel (__k + 1) th p = KayoProg.run (__kayo_body_hooked_call th p) (runFuel kayo_hooked_call_step __k) := by
  unfold __kayo_fn_hooked_call_fuel
  rw [hooked_call_raw_succ]
  cases KayoProg.run (__kayo_body_hooked_call th p) (runFuel kayo_hooked_call_step __k) <;> rfl

theorem hooked_call_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_hooked_call_step __k (.call_hooked_call th p) = tagOutcome kayo_hooked_callOut.ret_hooked_call (__kayo_fn_hooked_call_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hooked_call_raw_succ, hooked_call_succ]

theorem hooked_call_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_hooked_callOut)
    (__h : runFuel kayo_hooked_call_step __k (.call_hooked_call th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_hooked_call __v ∧ __kayo_fn_hooked_call_fuel __k th p = .ok __v := by
  rw [hooked_call_dispatch] at __h
  cases __r : __kayo_fn_hooked_call_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hooked_call_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_hooked_call (ε := ε) th p) (runFuel kayo_hooked_call_step __k) =
      match __kayo_fn_hooked_call_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hooked_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hooked_call_dispatch]
  cases __kayo_fn_hooked_call_fuel __k th p <;> rfl

theorem hooked_call_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_hooked_call (ε := Empty) th p) (runFuel kayo_hooked_call_step __k) = __kayo_fn_hooked_call_fuel __k th p := by
  unfold KayoProg.run
  rw [hooked_call_request_eval]
  cases __kayo_fn_hooked_call_fuel __k th p <;> rfl


end KayoSpec
