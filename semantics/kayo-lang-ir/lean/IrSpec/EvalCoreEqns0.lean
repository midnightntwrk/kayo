module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem bytes_before_zero (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    __kayo_fn_bytes_before_fuel 0 a b i = .timeout := rfl

theorem bytes_before_raw_succ (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    runFuel kayo_bytes_before_step (__k + 1) (.call_bytes_before a b i) =
      tagOutcome kayo_bytes_beforeOut.ret_bytes_before (KayoProg.run (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k) kayo_bytes_beforeOut.ret_bytes_before

theorem bytes_before_succ (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    __kayo_fn_bytes_before_fuel (__k + 1) a b i = KayoProg.run (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k) := by
  unfold __kayo_fn_bytes_before_fuel
  rw [bytes_before_raw_succ]
  cases KayoProg.run (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k) <;> rfl

theorem bytes_before_dispatch (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    runFuel kayo_bytes_before_step __k (.call_bytes_before a b i) = tagOutcome kayo_bytes_beforeOut.ret_bytes_before (__kayo_fn_bytes_before_fuel __k a b i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bytes_before_raw_succ, bytes_before_succ]

theorem bytes_before_return_tag (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) (__out : kayo_bytes_beforeOut)
    (__h : runFuel kayo_bytes_before_step __k (.call_bytes_before a b i) = .ok __out) :
    ∃ __v : Bool, __out = .ret_bytes_before __v ∧ __kayo_fn_bytes_before_fuel __k a b i = .ok __v := by
  rw [bytes_before_dispatch] at __h
  cases __r : __kayo_fn_bytes_before_fuel __k a b i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bytes_before_request_eval {ε : Type} (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    KayoProg.eval (__kayo_req_bytes_before (ε := ε) a b i) (runFuel kayo_bytes_before_step __k) =
      match __kayo_fn_bytes_before_fuel __k a b i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bytes_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bytes_before_dispatch]
  cases __kayo_fn_bytes_before_fuel __k a b i <;> rfl

theorem bytes_before_request_run (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    KayoProg.run (__kayo_req_bytes_before (ε := Empty) a b i) (runFuel kayo_bytes_before_step __k) = __kayo_fn_bytes_before_fuel __k a b i := by
  unfold KayoProg.run
  rw [bytes_before_request_eval]
  cases __kayo_fn_bytes_before_fuel __k a b i <;> rfl


theorem fw_ctz_loop_zero (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel 0 a = .timeout := rfl

theorem fw_ctz_loop_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step (__k + 1) (.call_fw_ctz_loop a) =
      tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) kayo_fw_ctz_loopOut.ret_fw_ctz_loop

theorem fw_ctz_loop_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) := by
  unfold __kayo_fn_fw_ctz_loop_fuel
  rw [fw_ctz_loop_raw_succ]
  cases KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) <;> rfl

theorem fw_ctz_loop_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (__kayo_fn_fw_ctz_loop_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_ctz_loop_raw_succ, fw_ctz_loop_succ]

theorem fw_ctz_loop_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_ctz_loopOut)
    (__h : runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_ctz_loop __v ∧ __kayo_fn_fw_ctz_loop_fuel __k a = .ok __v := by
  rw [fw_ctz_loop_dispatch] at __h
  cases __r : __kayo_fn_fw_ctz_loop_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_ctz_loop_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_ctz_loop (ε := ε) a) (runFuel kayo_fw_ctz_loop_step __k) =
      match __kayo_fn_fw_ctz_loop_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_ctz_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_ctz_loop_dispatch]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl

theorem fw_ctz_loop_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_ctz_loop (ε := Empty) a) (runFuel kayo_fw_ctz_loop_step __k) = __kayo_fn_fw_ctz_loop_fuel __k a := by
  unfold KayoProg.run
  rw [fw_ctz_loop_request_eval]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl


end KayoSpec.IrSpec
