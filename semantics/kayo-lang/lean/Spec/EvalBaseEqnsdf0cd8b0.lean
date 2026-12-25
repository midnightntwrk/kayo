module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem compute_follow_sets_zero (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    __kayo_fn_compute_follow_sets_fuel 0 rules nullable firsts rounds follows = .timeout := rfl

theorem compute_follow_sets_raw_succ (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    runFuel kayo_compute_follow_sets_step (__k + 1) (.call_compute_follow_sets rules nullable firsts rounds follows) =
      tagOutcome kayo_compute_follow_setsOut.ret_compute_follow_sets (KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) kayo_compute_follow_setsOut.ret_compute_follow_sets

theorem compute_follow_sets_succ (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    __kayo_fn_compute_follow_sets_fuel (__k + 1) rules nullable firsts rounds follows = KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) := by
  unfold __kayo_fn_compute_follow_sets_fuel
  rw [compute_follow_sets_raw_succ]
  cases KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) <;> rfl

theorem compute_follow_sets_dispatch (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    runFuel kayo_compute_follow_sets_step __k (.call_compute_follow_sets rules nullable firsts rounds follows) = tagOutcome kayo_compute_follow_setsOut.ret_compute_follow_sets (__kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows) := by
  cases __k with
  | zero => rfl
  | succ k => rw [compute_follow_sets_raw_succ, compute_follow_sets_succ]

theorem compute_follow_sets_return_tag (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) (__out : kayo_compute_follow_setsOut)
    (__h : runFuel kayo_compute_follow_sets_step __k (.call_compute_follow_sets rules nullable firsts rounds follows) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (List String))), __out = .ret_compute_follow_sets __v ∧ __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows = .ok __v := by
  rw [compute_follow_sets_dispatch] at __h
  cases __r : __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem compute_follow_sets_request_eval {ε : Type} (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    KayoProg.eval (__kayo_req_compute_follow_sets (ε := ε) rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) =
      match __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_compute_follow_sets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, compute_follow_sets_dispatch]
  cases __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rfl

theorem compute_follow_sets_request_run (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    KayoProg.run (__kayo_req_compute_follow_sets (ε := Empty) rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) = __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows := by
  unfold KayoProg.run
  rw [compute_follow_sets_request_eval]
  cases __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rfl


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


end KayoSpec
