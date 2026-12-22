module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem keys_before_zero (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_keys_before_fuel 0 xs ys = .timeout := rfl

theorem keys_before_raw_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_keys_before_step (__k + 1) (.call_keys_before xs ys) =
      tagOutcome kayo_keys_beforeOut.ret_keys_before (KayoProg.run (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k) kayo_keys_beforeOut.ret_keys_before

theorem keys_before_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_keys_before_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k) := by
  unfold __kayo_fn_keys_before_fuel
  rw [keys_before_raw_succ]
  cases KayoProg.run (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k) <;> rfl

theorem keys_before_dispatch (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_keys_before_step __k (.call_keys_before xs ys) = tagOutcome kayo_keys_beforeOut.ret_keys_before (__kayo_fn_keys_before_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [keys_before_raw_succ, keys_before_succ]

theorem keys_before_return_tag (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) (__out : kayo_keys_beforeOut)
    (__h : runFuel kayo_keys_before_step __k (.call_keys_before xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_keys_before __v ∧ __kayo_fn_keys_before_fuel __k xs ys = .ok __v := by
  rw [keys_before_dispatch] at __h
  cases __r : __kayo_fn_keys_before_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem keys_before_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.eval (__kayo_req_keys_before (ε := ε) xs ys) (runFuel kayo_keys_before_step __k) =
      match __kayo_fn_keys_before_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_keys_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, keys_before_dispatch]
  cases __kayo_fn_keys_before_fuel __k xs ys <;> rfl

theorem keys_before_request_run (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.run (__kayo_req_keys_before (ε := Empty) xs ys) (runFuel kayo_keys_before_step __k) = __kayo_fn_keys_before_fuel __k xs ys := by
  unfold KayoProg.run
  rw [keys_before_request_eval]
  cases __kayo_fn_keys_before_fuel __k xs ys <;> rfl


theorem key_before_zero (a : KVal) (b : KVal) :
    __kayo_fn_key_before_fuel 0 a b = .timeout := rfl

theorem key_before_raw_succ (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_keys_before_step (__k + 1) (.call_key_before a b) =
      tagOutcome kayo_keys_beforeOut.ret_key_before (KayoProg.run (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k) kayo_keys_beforeOut.ret_key_before

theorem key_before_succ (__k : Nat) (a : KVal) (b : KVal) :
    __kayo_fn_key_before_fuel (__k + 1) a b = KayoProg.run (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k) := by
  unfold __kayo_fn_key_before_fuel
  rw [key_before_raw_succ]
  cases KayoProg.run (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k) <;> rfl

theorem key_before_dispatch (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_keys_before_step __k (.call_key_before a b) = tagOutcome kayo_keys_beforeOut.ret_key_before (__kayo_fn_key_before_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [key_before_raw_succ, key_before_succ]

theorem key_before_return_tag (__k : Nat) (a : KVal) (b : KVal) (__out : kayo_keys_beforeOut)
    (__h : runFuel kayo_keys_before_step __k (.call_key_before a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_key_before __v ∧ __kayo_fn_key_before_fuel __k a b = .ok __v := by
  rw [key_before_dispatch] at __h
  cases __r : __kayo_fn_key_before_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem key_before_request_eval {ε : Type} (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.eval (__kayo_req_key_before (ε := ε) a b) (runFuel kayo_keys_before_step __k) =
      match __kayo_fn_key_before_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_key_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, key_before_dispatch]
  cases __kayo_fn_key_before_fuel __k a b <;> rfl

theorem key_before_request_run (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.run (__kayo_req_key_before (ε := Empty) a b) (runFuel kayo_keys_before_step __k) = __kayo_fn_key_before_fuel __k a b := by
  unfold KayoProg.run
  rw [key_before_request_eval]
  cases __kayo_fn_key_before_fuel __k a b <;> rfl


end KayoSpec
