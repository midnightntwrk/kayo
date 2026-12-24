module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem writes_zero_zero (t : Traits) (p : KorePattern) :
    __kayo_fn_writes_zero_fuel 0 t p = .timeout := rfl

theorem writes_zero_raw_succ (__k : Nat) (t : Traits) (p : KorePattern) :
    runFuel kayo_writes_zero_step (__k + 1) (.call_writes_zero t p) =
      tagOutcome kayo_writes_zeroOut.ret_writes_zero (KayoProg.run (__kayo_body_writes_zero t p) (runFuel kayo_writes_zero_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_writes_zero t p) (runFuel kayo_writes_zero_step __k) kayo_writes_zeroOut.ret_writes_zero

theorem writes_zero_succ (__k : Nat) (t : Traits) (p : KorePattern) :
    __kayo_fn_writes_zero_fuel (__k + 1) t p = KayoProg.run (__kayo_body_writes_zero t p) (runFuel kayo_writes_zero_step __k) := by
  unfold __kayo_fn_writes_zero_fuel
  rw [writes_zero_raw_succ]
  cases KayoProg.run (__kayo_body_writes_zero t p) (runFuel kayo_writes_zero_step __k) <;> rfl

theorem writes_zero_dispatch (__k : Nat) (t : Traits) (p : KorePattern) :
    runFuel kayo_writes_zero_step __k (.call_writes_zero t p) = tagOutcome kayo_writes_zeroOut.ret_writes_zero (__kayo_fn_writes_zero_fuel __k t p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [writes_zero_raw_succ, writes_zero_succ]

theorem writes_zero_return_tag (__k : Nat) (t : Traits) (p : KorePattern) (__out : kayo_writes_zeroOut)
    (__h : runFuel kayo_writes_zero_step __k (.call_writes_zero t p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_writes_zero __v ∧ __kayo_fn_writes_zero_fuel __k t p = .ok __v := by
  rw [writes_zero_dispatch] at __h
  cases __r : __kayo_fn_writes_zero_fuel __k t p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem writes_zero_request_eval {ε : Type} (__k : Nat) (t : Traits) (p : KorePattern) :
    KayoProg.eval (__kayo_req_writes_zero (ε := ε) t p) (runFuel kayo_writes_zero_step __k) =
      match __kayo_fn_writes_zero_fuel __k t p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_writes_zero KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, writes_zero_dispatch]
  cases __kayo_fn_writes_zero_fuel __k t p <;> rfl

theorem writes_zero_request_run (__k : Nat) (t : Traits) (p : KorePattern) :
    KayoProg.run (__kayo_req_writes_zero (ε := Empty) t p) (runFuel kayo_writes_zero_step __k) = __kayo_fn_writes_zero_fuel __k t p := by
  unfold KayoProg.run
  rw [writes_zero_request_eval]
  cases __kayo_fn_writes_zero_fuel __k t p <;> rfl


end KayoSpec
