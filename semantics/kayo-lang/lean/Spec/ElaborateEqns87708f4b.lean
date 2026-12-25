module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem settle_state_zero (st : KStateExpr) (s : Elab) :
    __kayo_fn_settle_state_fuel 0 st s = .timeout := rfl

theorem settle_state_raw_succ (__k : Nat) (st : KStateExpr) (s : Elab) :
    runFuel kayo_settle_state_step (__k + 1) (.call_settle_state st s) =
      tagOutcome kayo_settle_stateOut.ret_settle_state (KayoProg.run (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k) kayo_settle_stateOut.ret_settle_state

theorem settle_state_succ (__k : Nat) (st : KStateExpr) (s : Elab) :
    __kayo_fn_settle_state_fuel (__k + 1) st s = KayoProg.run (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k) := by
  unfold __kayo_fn_settle_state_fuel
  rw [settle_state_raw_succ]
  cases KayoProg.run (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k) <;> rfl

theorem settle_state_dispatch (__k : Nat) (st : KStateExpr) (s : Elab) :
    runFuel kayo_settle_state_step __k (.call_settle_state st s) = tagOutcome kayo_settle_stateOut.ret_settle_state (__kayo_fn_settle_state_fuel __k st s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_state_raw_succ, settle_state_succ]

theorem settle_state_return_tag (__k : Nat) (st : KStateExpr) (s : Elab) (__out : kayo_settle_stateOut)
    (__h : runFuel kayo_settle_state_step __k (.call_settle_state st s) = .ok __out) :
    ∃ __v : KStateExpr, __out = .ret_settle_state __v ∧ __kayo_fn_settle_state_fuel __k st s = .ok __v := by
  rw [settle_state_dispatch] at __h
  cases __r : __kayo_fn_settle_state_fuel __k st s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_state_request_eval {ε : Type} (__k : Nat) (st : KStateExpr) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_state (ε := ε) st s) (runFuel kayo_settle_state_step __k) =
      match __kayo_fn_settle_state_fuel __k st s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_state KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_state_dispatch]
  cases __kayo_fn_settle_state_fuel __k st s <;> rfl

theorem settle_state_request_run (__k : Nat) (st : KStateExpr) (s : Elab) :
    KayoProg.run (__kayo_req_settle_state (ε := Empty) st s) (runFuel kayo_settle_state_step __k) = __kayo_fn_settle_state_fuel __k st s := by
  unfold KayoProg.run
  rw [settle_state_request_eval]
  cases __kayo_fn_settle_state_fuel __k st s <;> rfl


end KayoSpec
