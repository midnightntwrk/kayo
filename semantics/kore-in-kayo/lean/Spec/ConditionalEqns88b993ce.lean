module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem calls_function_m11conditional_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_function_m11conditional_fuel 0 th p = .timeout := rfl

theorem calls_function_m11conditional_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_function_m11conditional_step (__k + 1) (.call_calls_function_m11conditional th p) =
      tagOutcome kayo_calls_function_m11conditionalOut.ret_calls_function_m11conditional (KayoProg.run (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k) kayo_calls_function_m11conditionalOut.ret_calls_function_m11conditional

theorem calls_function_m11conditional_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_function_m11conditional_fuel (__k + 1) th p = KayoProg.run (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k) := by
  unfold __kayo_fn_calls_function_m11conditional_fuel
  rw [calls_function_m11conditional_raw_succ]
  cases KayoProg.run (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k) <;> rfl

theorem calls_function_m11conditional_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_function_m11conditional_step __k (.call_calls_function_m11conditional th p) = tagOutcome kayo_calls_function_m11conditionalOut.ret_calls_function_m11conditional (__kayo_fn_calls_function_m11conditional_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_function_m11conditional_raw_succ, calls_function_m11conditional_succ]

theorem calls_function_m11conditional_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_calls_function_m11conditionalOut)
    (__h : runFuel kayo_calls_function_m11conditional_step __k (.call_calls_function_m11conditional th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_function_m11conditional __v ∧ __kayo_fn_calls_function_m11conditional_fuel __k th p = .ok __v := by
  rw [calls_function_m11conditional_dispatch] at __h
  cases __r : __kayo_fn_calls_function_m11conditional_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_function_m11conditional_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls_function_m11conditional (ε := ε) th p) (runFuel kayo_calls_function_m11conditional_step __k) =
      match __kayo_fn_calls_function_m11conditional_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_function_m11conditional KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_function_m11conditional_dispatch]
  cases __kayo_fn_calls_function_m11conditional_fuel __k th p <;> rfl

theorem calls_function_m11conditional_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls_function_m11conditional (ε := Empty) th p) (runFuel kayo_calls_function_m11conditional_step __k) = __kayo_fn_calls_function_m11conditional_fuel __k th p := by
  unfold KayoProg.run
  rw [calls_function_m11conditional_request_eval]
  cases __kayo_fn_calls_function_m11conditional_fuel __k th p <;> rfl


theorem cn_chain_zero (s : KoreSort) (xs : (List KorePattern)) :
    __kayo_fn_cn_chain_fuel 0 s xs = .timeout := rfl

theorem cn_chain_raw_succ (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    runFuel kayo_cn_chain_step (__k + 1) (.call_cn_chain s xs) =
      tagOutcome kayo_cn_chainOut.ret_cn_chain (KayoProg.run (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k) kayo_cn_chainOut.ret_cn_chain

theorem cn_chain_succ (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    __kayo_fn_cn_chain_fuel (__k + 1) s xs = KayoProg.run (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k) := by
  unfold __kayo_fn_cn_chain_fuel
  rw [cn_chain_raw_succ]
  cases KayoProg.run (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k) <;> rfl

theorem cn_chain_dispatch (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    runFuel kayo_cn_chain_step __k (.call_cn_chain s xs) = tagOutcome kayo_cn_chainOut.ret_cn_chain (__kayo_fn_cn_chain_fuel __k s xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_chain_raw_succ, cn_chain_succ]

theorem cn_chain_return_tag (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) (__out : kayo_cn_chainOut)
    (__h : runFuel kayo_cn_chain_step __k (.call_cn_chain s xs) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_cn_chain __v ∧ __kayo_fn_cn_chain_fuel __k s xs = .ok __v := by
  rw [cn_chain_dispatch] at __h
  cases __r : __kayo_fn_cn_chain_fuel __k s xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_chain_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_cn_chain (ε := ε) s xs) (runFuel kayo_cn_chain_step __k) =
      match __kayo_fn_cn_chain_fuel __k s xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_chain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_chain_dispatch]
  cases __kayo_fn_cn_chain_fuel __k s xs <;> rfl

theorem cn_chain_request_run (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_cn_chain (ε := Empty) s xs) (runFuel kayo_cn_chain_step __k) = __kayo_fn_cn_chain_fuel __k s xs := by
  unfold KayoProg.run
  rw [cn_chain_request_eval]
  cases __kayo_fn_cn_chain_fuel __k s xs <;> rfl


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
