module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem fw_bit_len_zero (a : Int) :
    __kayo_fn_fw_bit_len_fuel 0 a = .timeout := rfl

theorem fw_bit_len_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step (__k + 1) (.call_fw_bit_len a) =
      tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) kayo_fw_bit_lenOut.ret_fw_bit_len

theorem fw_bit_len_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_bit_len_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) := by
  unfold __kayo_fn_fw_bit_len_fuel
  rw [fw_bit_len_raw_succ]
  cases KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) <;> rfl

theorem fw_bit_len_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (__kayo_fn_fw_bit_len_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_bit_len_raw_succ, fw_bit_len_succ]

theorem fw_bit_len_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_bit_lenOut)
    (__h : runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_bit_len __v ∧ __kayo_fn_fw_bit_len_fuel __k a = .ok __v := by
  rw [fw_bit_len_dispatch] at __h
  cases __r : __kayo_fn_fw_bit_len_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_bit_len_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_bit_len (ε := ε) a) (runFuel kayo_fw_bit_len_step __k) =
      match __kayo_fn_fw_bit_len_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_bit_len KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_bit_len_dispatch]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl

theorem fw_bit_len_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_bit_len (ε := Empty) a) (runFuel kayo_fw_bit_len_step __k) = __kayo_fn_fw_bit_len_fuel __k a := by
  unfold KayoProg.run
  rw [fw_bit_len_request_eval]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl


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


theorem fw_popcnt_zero (a : Int) :
    __kayo_fn_fw_popcnt_fuel 0 a = .timeout := rfl

theorem fw_popcnt_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step (__k + 1) (.call_fw_popcnt a) =
      tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) kayo_fw_popcntOut.ret_fw_popcnt

theorem fw_popcnt_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_popcnt_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) := by
  unfold __kayo_fn_fw_popcnt_fuel
  rw [fw_popcnt_raw_succ]
  cases KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) <;> rfl

theorem fw_popcnt_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (__kayo_fn_fw_popcnt_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_popcnt_raw_succ, fw_popcnt_succ]

theorem fw_popcnt_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_popcntOut)
    (__h : runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_popcnt __v ∧ __kayo_fn_fw_popcnt_fuel __k a = .ok __v := by
  rw [fw_popcnt_dispatch] at __h
  cases __r : __kayo_fn_fw_popcnt_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_popcnt_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_popcnt (ε := ε) a) (runFuel kayo_fw_popcnt_step __k) =
      match __kayo_fn_fw_popcnt_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_popcnt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_popcnt_dispatch]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl

theorem fw_popcnt_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_popcnt (ε := Empty) a) (runFuel kayo_fw_popcnt_step __k) = __kayo_fn_fw_popcnt_fuel __k a := by
  unfold KayoProg.run
  rw [fw_popcnt_request_eval]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl


theorem params_zero (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    __kayo_fn_params_fuel 0 ps args env = .timeout := rfl

theorem params_raw_succ (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    runFuel kayo_params_step (__k + 1) (.call_params ps args env) =
      tagOutcome kayo_paramsOut.ret_params (KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_params ps args env) (runFuel kayo_params_step __k) kayo_paramsOut.ret_params

theorem params_succ (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    __kayo_fn_params_fuel (__k + 1) ps args env = KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k) := by
  unfold __kayo_fn_params_fuel
  rw [params_raw_succ]
  cases KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k) <;> rfl

theorem params_dispatch (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    runFuel kayo_params_step __k (.call_params ps args env) = tagOutcome kayo_paramsOut.ret_params (__kayo_fn_params_fuel __k ps args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [params_raw_succ, params_succ]

theorem params_return_tag (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) (__out : kayo_paramsOut)
    (__h : runFuel kayo_params_step __k (.call_params ps args env) = .ok __out) :
    ∃ __v : (Except Exit Env), __out = .ret_params __v ∧ __kayo_fn_params_fuel __k ps args env = .ok __v := by
  rw [params_dispatch] at __h
  cases __r : __kayo_fn_params_fuel __k ps args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem params_request_eval {ε : Type} (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    KayoProg.eval (__kayo_req_params (ε := ε) ps args env) (runFuel kayo_params_step __k) =
      match __kayo_fn_params_fuel __k ps args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, params_dispatch]
  cases __kayo_fn_params_fuel __k ps args env <;> rfl

theorem params_request_run (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    KayoProg.run (__kayo_req_params (ε := Empty) ps args env) (runFuel kayo_params_step __k) = __kayo_fn_params_fuel __k ps args env := by
  unfold KayoProg.run
  rw [params_request_eval]
  cases __kayo_fn_params_fuel __k ps args env <;> rfl


end KayoSpec.IrSpec
