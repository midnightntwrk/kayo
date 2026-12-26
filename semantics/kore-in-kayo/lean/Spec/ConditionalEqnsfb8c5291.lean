module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem parts_of_zero (th : Theory) (seen : (List KoreSort)) (s : KoreSort) :
    __kayo_fn_parts_of_fuel 0 th seen s = .timeout := rfl

theorem parts_of_raw_succ (__k : Nat) (th : Theory) (seen : (List KoreSort)) (s : KoreSort) :
    runFuel kayo_parts_of_step (__k + 1) (.call_parts_of th seen s) =
      tagOutcome kayo_parts_ofOut.ret_parts_of (KayoProg.run (__kayo_body_parts_of th seen s) (runFuel kayo_parts_of_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parts_of th seen s) (runFuel kayo_parts_of_step __k) kayo_parts_ofOut.ret_parts_of

theorem parts_of_succ (__k : Nat) (th : Theory) (seen : (List KoreSort)) (s : KoreSort) :
    __kayo_fn_parts_of_fuel (__k + 1) th seen s = KayoProg.run (__kayo_body_parts_of th seen s) (runFuel kayo_parts_of_step __k) := by
  unfold __kayo_fn_parts_of_fuel
  rw [parts_of_raw_succ]
  cases KayoProg.run (__kayo_body_parts_of th seen s) (runFuel kayo_parts_of_step __k) <;> rfl

theorem parts_of_dispatch (__k : Nat) (th : Theory) (seen : (List KoreSort)) (s : KoreSort) :
    runFuel kayo_parts_of_step __k (.call_parts_of th seen s) = tagOutcome kayo_parts_ofOut.ret_parts_of (__kayo_fn_parts_of_fuel __k th seen s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parts_of_raw_succ, parts_of_succ]

theorem parts_of_return_tag (__k : Nat) (th : Theory) (seen : (List KoreSort)) (s : KoreSort) (__out : kayo_parts_ofOut)
    (__h : runFuel kayo_parts_of_step __k (.call_parts_of th seen s) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_parts_of __v ∧ __kayo_fn_parts_of_fuel __k th seen s = .ok __v := by
  rw [parts_of_dispatch] at __h
  cases __r : __kayo_fn_parts_of_fuel __k th seen s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parts_of_request_eval {ε : Type} (__k : Nat) (th : Theory) (seen : (List KoreSort)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_parts_of (ε := ε) th seen s) (runFuel kayo_parts_of_step __k) =
      match __kayo_fn_parts_of_fuel __k th seen s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parts_of KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parts_of_dispatch]
  cases __kayo_fn_parts_of_fuel __k th seen s <;> rfl

theorem parts_of_request_run (__k : Nat) (th : Theory) (seen : (List KoreSort)) (s : KoreSort) :
    KayoProg.run (__kayo_req_parts_of (ε := Empty) th seen s) (runFuel kayo_parts_of_step __k) = __kayo_fn_parts_of_fuel __k th seen s := by
  unfold KayoProg.run
  rw [parts_of_request_eval]
  cases __kayo_fn_parts_of_fuel __k th seen s <;> rfl


theorem cd_below_pow2_zero (n : Int) (w : Int) :
    __kayo_fn_cd_below_pow2_fuel 0 n w = .timeout := rfl

theorem cd_below_pow2_raw_succ (__k : Nat) (n : Int) (w : Int) :
    runFuel kayo_cd_below_pow2_step (__k + 1) (.call_cd_below_pow2 n w) =
      tagOutcome kayo_cd_below_pow2Out.ret_cd_below_pow2 (KayoProg.run (__kayo_body_cd_below_pow2 n w) (runFuel kayo_cd_below_pow2_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cd_below_pow2 n w) (runFuel kayo_cd_below_pow2_step __k) kayo_cd_below_pow2Out.ret_cd_below_pow2

theorem cd_below_pow2_succ (__k : Nat) (n : Int) (w : Int) :
    __kayo_fn_cd_below_pow2_fuel (__k + 1) n w = KayoProg.run (__kayo_body_cd_below_pow2 n w) (runFuel kayo_cd_below_pow2_step __k) := by
  unfold __kayo_fn_cd_below_pow2_fuel
  rw [cd_below_pow2_raw_succ]
  cases KayoProg.run (__kayo_body_cd_below_pow2 n w) (runFuel kayo_cd_below_pow2_step __k) <;> rfl

theorem cd_below_pow2_dispatch (__k : Nat) (n : Int) (w : Int) :
    runFuel kayo_cd_below_pow2_step __k (.call_cd_below_pow2 n w) = tagOutcome kayo_cd_below_pow2Out.ret_cd_below_pow2 (__kayo_fn_cd_below_pow2_fuel __k n w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cd_below_pow2_raw_succ, cd_below_pow2_succ]

theorem cd_below_pow2_return_tag (__k : Nat) (n : Int) (w : Int) (__out : kayo_cd_below_pow2Out)
    (__h : runFuel kayo_cd_below_pow2_step __k (.call_cd_below_pow2 n w) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cd_below_pow2 __v ∧ __kayo_fn_cd_below_pow2_fuel __k n w = .ok __v := by
  rw [cd_below_pow2_dispatch] at __h
  cases __r : __kayo_fn_cd_below_pow2_fuel __k n w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cd_below_pow2_request_eval {ε : Type} (__k : Nat) (n : Int) (w : Int) :
    KayoProg.eval (__kayo_req_cd_below_pow2 (ε := ε) n w) (runFuel kayo_cd_below_pow2_step __k) =
      match __kayo_fn_cd_below_pow2_fuel __k n w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cd_below_pow2 KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cd_below_pow2_dispatch]
  cases __kayo_fn_cd_below_pow2_fuel __k n w <;> rfl

theorem cd_below_pow2_request_run (__k : Nat) (n : Int) (w : Int) :
    KayoProg.run (__kayo_req_cd_below_pow2 (ε := Empty) n w) (runFuel kayo_cd_below_pow2_step __k) = __kayo_fn_cd_below_pow2_fuel __k n w := by
  unfold KayoProg.run
  rw [cd_below_pow2_request_eval]
  cases __kayo_fn_cd_below_pow2_fuel __k n w <;> rfl


end KayoSpec
