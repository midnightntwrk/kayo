module
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem certain_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_certain_fuel 0 th p = .timeout := rfl

theorem certain_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_certain_step (__k + 1) (.call_certain th p) =
      tagOutcome kayo_certainOut.ret_certain (KayoProg.run (__kayo_body_certain th p) (runFuel kayo_certain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_certain th p) (runFuel kayo_certain_step __k) kayo_certainOut.ret_certain

theorem certain_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_certain_fuel (__k + 1) th p = KayoProg.run (__kayo_body_certain th p) (runFuel kayo_certain_step __k) := by
  unfold __kayo_fn_certain_fuel
  rw [certain_raw_succ]
  cases KayoProg.run (__kayo_body_certain th p) (runFuel kayo_certain_step __k) <;> rfl

theorem certain_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_certain_step __k (.call_certain th p) = tagOutcome kayo_certainOut.ret_certain (__kayo_fn_certain_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [certain_raw_succ, certain_succ]

theorem certain_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_certainOut)
    (__h : runFuel kayo_certain_step __k (.call_certain th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_certain __v ∧ __kayo_fn_certain_fuel __k th p = .ok __v := by
  rw [certain_dispatch] at __h
  cases __r : __kayo_fn_certain_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem certain_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_certain (ε := ε) th p) (runFuel kayo_certain_step __k) =
      match __kayo_fn_certain_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_certain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, certain_dispatch]
  cases __kayo_fn_certain_fuel __k th p <;> rfl

theorem certain_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_certain (ε := Empty) th p) (runFuel kayo_certain_step __k) = __kayo_fn_certain_fuel __k th p := by
  unfold KayoProg.run
  rw [certain_request_eval]
  cases __kayo_fn_certain_fuel __k th p <;> rfl


theorem counted_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_counted_fuel 0 th p = .timeout := rfl

theorem counted_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_certain_step (__k + 1) (.call_counted th p) =
      tagOutcome kayo_certainOut.ret_counted (KayoProg.run (__kayo_body_counted th p) (runFuel kayo_certain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_counted th p) (runFuel kayo_certain_step __k) kayo_certainOut.ret_counted

theorem counted_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_counted_fuel (__k + 1) th p = KayoProg.run (__kayo_body_counted th p) (runFuel kayo_certain_step __k) := by
  unfold __kayo_fn_counted_fuel
  rw [counted_raw_succ]
  cases KayoProg.run (__kayo_body_counted th p) (runFuel kayo_certain_step __k) <;> rfl

theorem counted_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_certain_step __k (.call_counted th p) = tagOutcome kayo_certainOut.ret_counted (__kayo_fn_counted_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [counted_raw_succ, counted_succ]

theorem counted_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_certainOut)
    (__h : runFuel kayo_certain_step __k (.call_counted th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_counted __v ∧ __kayo_fn_counted_fuel __k th p = .ok __v := by
  rw [counted_dispatch] at __h
  cases __r : __kayo_fn_counted_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem counted_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_counted (ε := ε) th p) (runFuel kayo_certain_step __k) =
      match __kayo_fn_counted_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_counted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, counted_dispatch]
  cases __kayo_fn_counted_fuel __k th p <;> rfl

theorem counted_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_counted (ε := Empty) th p) (runFuel kayo_certain_step __k) = __kayo_fn_counted_fuel __k th p := by
  unfold KayoProg.run
  rw [counted_request_eval]
  cases __kayo_fn_counted_fuel __k th p <;> rfl


end KayoSpec
