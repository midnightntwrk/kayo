module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem check_block_res_inner_zero (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_res_inner_fuel 0 b env res var_tys cur_tapes = .timeout := rfl

theorem check_block_res_inner_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_check_block_res_inner b env res var_tys cur_tapes) =
      tagOutcome kayo_check_block_res_innerOut.ret_check_block_res_inner (KayoProg.run (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_check_block_res_inner

theorem check_block_res_inner_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_res_inner_fuel (__k + 1) b env res var_tys cur_tapes = KayoProg.run (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_check_block_res_inner_fuel
  rw [check_block_res_inner_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem check_block_res_inner_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_check_block_res_inner_step __k (.call_check_block_res_inner b env res var_tys cur_tapes) = tagOutcome kayo_check_block_res_innerOut.ret_check_block_res_inner (__kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_res_inner_raw_succ, check_block_res_inner_succ]

theorem check_block_res_inner_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_check_block_res_inner b env res var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_block_res_inner __v ∧ __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes = .ok __v := by
  rw [check_block_res_inner_dispatch] at __h
  cases __r : __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_res_inner_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_check_block_res_inner (ε := ε) b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_res_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_res_inner_dispatch]
  cases __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes <;> rfl

theorem check_block_res_inner_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_check_block_res_inner (ε := Empty) b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes := by
  unfold KayoProg.run
  rw [check_block_res_inner_request_eval]
  cases __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes <;> rfl


theorem check_block_resources_zero (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_resources_fuel 0 b env res var_tys cur_tapes = .timeout := rfl

theorem check_block_resources_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_check_block_resources b env res var_tys cur_tapes) =
      tagOutcome kayo_check_block_res_innerOut.ret_check_block_resources (KayoProg.run (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_check_block_resources

theorem check_block_resources_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_resources_fuel (__k + 1) b env res var_tys cur_tapes = KayoProg.run (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_check_block_resources_fuel
  rw [check_block_resources_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem check_block_resources_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_check_block_res_inner_step __k (.call_check_block_resources b env res var_tys cur_tapes) = tagOutcome kayo_check_block_res_innerOut.ret_check_block_resources (__kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_resources_raw_succ, check_block_resources_succ]

theorem check_block_resources_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_check_block_resources b env res var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_block_resources __v ∧ __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes = .ok __v := by
  rw [check_block_resources_dispatch] at __h
  cases __r : __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_resources_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_check_block_resources (ε := ε) b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_resources KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_resources_dispatch]
  cases __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes <;> rfl

theorem check_block_resources_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_check_block_resources (ε := Empty) b env res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes := by
  unfold KayoProg.run
  rw [check_block_resources_request_eval]
  cases __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes <;> rfl


theorem check_match_arms_res_loop_zero (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    __kayo_fn_check_match_arms_res_loop_fuel 0 arms scr_ty moved env base_res var_tys cur_tapes acc_res = .timeout := rfl

theorem check_match_arms_res_loop_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) =
      tagOutcome kayo_check_block_res_innerOut.ret_check_match_arms_res_loop (KayoProg.run (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_check_match_arms_res_loop

theorem check_match_arms_res_loop_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    __kayo_fn_check_match_arms_res_loop_fuel (__k + 1) arms scr_ty moved env base_res var_tys cur_tapes acc_res = KayoProg.run (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_check_match_arms_res_loop_fuel
  rw [check_match_arms_res_loop_raw_succ]
  cases KayoProg.run (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem check_match_arms_res_loop_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    runFuel kayo_check_block_res_inner_step __k (.call_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) = tagOutcome kayo_check_block_res_innerOut.ret_check_match_arms_res_loop (__kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_match_arms_res_loop_raw_succ, check_match_arms_res_loop_succ]

theorem check_match_arms_res_loop_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_match_arms_res_loop __v ∧ __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res = .ok __v := by
  rw [check_match_arms_res_loop_dispatch] at __h
  cases __r : __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_match_arms_res_loop_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    KayoProg.eval (__kayo_req_check_match_arms_res_loop (ε := ε) arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_match_arms_res_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_match_arms_res_loop_dispatch]
  cases __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res <;> rfl

theorem check_match_arms_res_loop_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    KayoProg.run (__kayo_req_check_match_arms_res_loop (ε := Empty) arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res := by
  unfold KayoProg.run
  rw [check_match_arms_res_loop_request_eval]
  cases __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res <;> rfl


theorem check_match_arms_resources_zero (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_match_arms_resources_fuel 0 arms scr_ty moved env base_res var_tys cur_tapes = .timeout := rfl

theorem check_match_arms_resources_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) =
      tagOutcome kayo_check_block_res_innerOut.ret_check_match_arms_resources (KayoProg.run (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_check_match_arms_resources

theorem check_match_arms_resources_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_match_arms_resources_fuel (__k + 1) arms scr_ty moved env base_res var_tys cur_tapes = KayoProg.run (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_check_match_arms_resources_fuel
  rw [check_match_arms_resources_raw_succ]
  cases KayoProg.run (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem check_match_arms_resources_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_check_block_res_inner_step __k (.call_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) = tagOutcome kayo_check_block_res_innerOut.ret_check_match_arms_resources (__kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_match_arms_resources_raw_succ, check_match_arms_resources_succ]

theorem check_match_arms_resources_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_match_arms_resources __v ∧ __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes = .ok __v := by
  rw [check_match_arms_resources_dispatch] at __h
  cases __r : __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_match_arms_resources_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_check_match_arms_resources (ε := ε) arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_match_arms_resources KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_match_arms_resources_dispatch]
  cases __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes <;> rfl

theorem check_match_arms_resources_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_check_match_arms_resources (ε := Empty) arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes := by
  unfold KayoProg.run
  rw [check_match_arms_resources_request_eval]
  cases __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes <;> rfl


theorem consume_call_zero (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_fuel 0 n op args res locals env = .timeout := rfl

theorem consume_call_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_consume_call n op args res locals env) =
      tagOutcome kayo_check_block_res_innerOut.ret_consume_call (KayoProg.run (__kayo_body_consume_call n op args res locals env) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_call n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_consume_call

theorem consume_call_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_fuel (__k + 1) n op args res locals env = KayoProg.run (__kayo_body_consume_call n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_consume_call_fuel
  rw [consume_call_raw_succ]
  cases KayoProg.run (__kayo_body_consume_call n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem consume_call_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step __k (.call_consume_call n op args res locals env) = tagOutcome kayo_check_block_res_innerOut.ret_consume_call (__kayo_fn_consume_call_fuel __k n op args res locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_call_raw_succ, consume_call_succ]

theorem consume_call_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_consume_call n op args res locals env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_call __v ∧ __kayo_fn_consume_call_fuel __k n op args res locals env = .ok __v := by
  rw [consume_call_dispatch] at __h
  cases __r : __kayo_fn_consume_call_fuel __k n op args res locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_call_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_call (ε := ε) n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_consume_call_fuel __k n op args res locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_call_dispatch]
  cases __kayo_fn_consume_call_fuel __k n op args res locals env <;> rfl

theorem consume_call_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_call (ε := Empty) n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_consume_call_fuel __k n op args res locals env := by
  unfold KayoProg.run
  rw [consume_call_request_eval]
  cases __kayo_fn_consume_call_fuel __k n op args res locals env <;> rfl


theorem consume_call_args_zero (n : String) (op : String) (args : (List KExpr)) (moved : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_args_fuel 0 n op args moved res locals env = .timeout := rfl

theorem consume_call_args_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (moved : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_consume_call_args n op args moved res locals env) =
      tagOutcome kayo_check_block_res_innerOut.ret_consume_call_args (KayoProg.run (__kayo_body_consume_call_args n op args moved res locals env) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_call_args n op args moved res locals env) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_consume_call_args

theorem consume_call_args_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (moved : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_args_fuel (__k + 1) n op args moved res locals env = KayoProg.run (__kayo_body_consume_call_args n op args moved res locals env) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_consume_call_args_fuel
  rw [consume_call_args_raw_succ]
  cases KayoProg.run (__kayo_body_consume_call_args n op args moved res locals env) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem consume_call_args_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (moved : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step __k (.call_consume_call_args n op args moved res locals env) = tagOutcome kayo_check_block_res_innerOut.ret_consume_call_args (__kayo_fn_consume_call_args_fuel __k n op args moved res locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_call_args_raw_succ, consume_call_args_succ]

theorem consume_call_args_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (moved : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_consume_call_args n op args moved res locals env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_call_args __v ∧ __kayo_fn_consume_call_args_fuel __k n op args moved res locals env = .ok __v := by
  rw [consume_call_args_dispatch] at __h
  cases __r : __kayo_fn_consume_call_args_fuel __k n op args moved res locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_call_args_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (moved : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_call_args (ε := ε) n op args moved res locals env) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_consume_call_args_fuel __k n op args moved res locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_call_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_call_args_dispatch]
  cases __kayo_fn_consume_call_args_fuel __k n op args moved res locals env <;> rfl

theorem consume_call_args_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (moved : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_call_args (ε := Empty) n op args moved res locals env) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_consume_call_args_fuel __k n op args moved res locals env := by
  unfold KayoProg.run
  rw [consume_call_args_request_eval]
  cases __kayo_fn_consume_call_args_fuel __k n op args moved res locals env <;> rfl


theorem consume_call_owned_zero (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_owned_fuel 0 n op args res locals env = .timeout := rfl

theorem consume_call_owned_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_consume_call_owned n op args res locals env) =
      tagOutcome kayo_check_block_res_innerOut.ret_consume_call_owned (KayoProg.run (__kayo_body_consume_call_owned n op args res locals env) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_call_owned n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_consume_call_owned

theorem consume_call_owned_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_owned_fuel (__k + 1) n op args res locals env = KayoProg.run (__kayo_body_consume_call_owned n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_consume_call_owned_fuel
  rw [consume_call_owned_raw_succ]
  cases KayoProg.run (__kayo_body_consume_call_owned n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem consume_call_owned_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step __k (.call_consume_call_owned n op args res locals env) = tagOutcome kayo_check_block_res_innerOut.ret_consume_call_owned (__kayo_fn_consume_call_owned_fuel __k n op args res locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_call_owned_raw_succ, consume_call_owned_succ]

theorem consume_call_owned_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_consume_call_owned n op args res locals env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_call_owned __v ∧ __kayo_fn_consume_call_owned_fuel __k n op args res locals env = .ok __v := by
  rw [consume_call_owned_dispatch] at __h
  cases __r : __kayo_fn_consume_call_owned_fuel __k n op args res locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_call_owned_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_call_owned (ε := ε) n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_consume_call_owned_fuel __k n op args res locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_call_owned KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_call_owned_dispatch]
  cases __kayo_fn_consume_call_owned_fuel __k n op args res locals env <;> rfl

theorem consume_call_owned_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_call_owned (ε := Empty) n op args res locals env) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_consume_call_owned_fuel __k n op args res locals env := by
  unfold KayoProg.run
  rw [consume_call_owned_request_eval]
  cases __kayo_fn_consume_call_owned_fuel __k n op args res locals env <;> rfl


theorem consume_callback_zero (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    __kayo_fn_consume_callback_fuel 0 pats types body res locals env moved = .timeout := rfl

theorem consume_callback_raw_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_consume_callback pats types body res locals env moved) =
      tagOutcome kayo_check_block_res_innerOut.ret_consume_callback (KayoProg.run (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_consume_callback

theorem consume_callback_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    __kayo_fn_consume_callback_fuel (__k + 1) pats types body res locals env moved = KayoProg.run (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_consume_callback_fuel
  rw [consume_callback_raw_succ]
  cases KayoProg.run (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem consume_callback_dispatch (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    runFuel kayo_check_block_res_inner_step __k (.call_consume_callback pats types body res locals env moved) = tagOutcome kayo_check_block_res_innerOut.ret_consume_callback (__kayo_fn_consume_callback_fuel __k pats types body res locals env moved) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_callback_raw_succ, consume_callback_succ]

theorem consume_callback_return_tag (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_consume_callback pats types body res locals env moved) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_callback __v ∧ __kayo_fn_consume_callback_fuel __k pats types body res locals env moved = .ok __v := by
  rw [consume_callback_dispatch] at __h
  cases __r : __kayo_fn_consume_callback_fuel __k pats types body res locals env moved <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_callback_request_eval {ε : Type} (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    KayoProg.eval (__kayo_req_consume_callback (ε := ε) pats types body res locals env moved) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_consume_callback_fuel __k pats types body res locals env moved with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_callback KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_callback_dispatch]
  cases __kayo_fn_consume_callback_fuel __k pats types body res locals env moved <;> rfl

theorem consume_callback_request_run (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    KayoProg.run (__kayo_req_consume_callback (ε := Empty) pats types body res locals env moved) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_consume_callback_fuel __k pats types body res locals env moved := by
  unfold KayoProg.run
  rw [consume_callback_request_eval]
  cases __kayo_fn_consume_callback_fuel __k pats types body res locals env moved <;> rfl


theorem consume_expr_list_zero (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_list_fuel 0 es res var_tys env = .timeout := rfl

theorem consume_expr_list_raw_succ (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_consume_expr_list es res var_tys env) =
      tagOutcome kayo_check_block_res_innerOut.ret_consume_expr_list (KayoProg.run (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_consume_expr_list

theorem consume_expr_list_succ (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_list_fuel (__k + 1) es res var_tys env = KayoProg.run (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_consume_expr_list_fuel
  rw [consume_expr_list_raw_succ]
  cases KayoProg.run (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem consume_expr_list_dispatch (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step __k (.call_consume_expr_list es res var_tys env) = tagOutcome kayo_check_block_res_innerOut.ret_consume_expr_list (__kayo_fn_consume_expr_list_fuel __k es res var_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_expr_list_raw_succ, consume_expr_list_succ]

theorem consume_expr_list_return_tag (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_consume_expr_list es res var_tys env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_expr_list __v ∧ __kayo_fn_consume_expr_list_fuel __k es res var_tys env = .ok __v := by
  rw [consume_expr_list_dispatch] at __h
  cases __r : __kayo_fn_consume_expr_list_fuel __k es res var_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_expr_list_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_expr_list (ε := ε) es res var_tys env) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_consume_expr_list_fuel __k es res var_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_expr_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_expr_list_dispatch]
  cases __kayo_fn_consume_expr_list_fuel __k es res var_tys env <;> rfl

theorem consume_expr_list_request_run (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_expr_list (ε := Empty) es res var_tys env) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_consume_expr_list_fuel __k es res var_tys env := by
  unfold KayoProg.run
  rw [consume_expr_list_request_eval]
  cases __kayo_fn_consume_expr_list_fuel __k es res var_tys env <;> rfl


theorem consume_expr_moves_zero (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_moves_fuel 0 e res var_tys env = .timeout := rfl

theorem consume_expr_moves_raw_succ (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_consume_expr_moves e res var_tys env) =
      tagOutcome kayo_check_block_res_innerOut.ret_consume_expr_moves (KayoProg.run (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_consume_expr_moves

theorem consume_expr_moves_succ (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_moves_fuel (__k + 1) e res var_tys env = KayoProg.run (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_consume_expr_moves_fuel
  rw [consume_expr_moves_raw_succ]
  cases KayoProg.run (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem consume_expr_moves_dispatch (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step __k (.call_consume_expr_moves e res var_tys env) = tagOutcome kayo_check_block_res_innerOut.ret_consume_expr_moves (__kayo_fn_consume_expr_moves_fuel __k e res var_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_expr_moves_raw_succ, consume_expr_moves_succ]

theorem consume_expr_moves_return_tag (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_consume_expr_moves e res var_tys env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_expr_moves __v ∧ __kayo_fn_consume_expr_moves_fuel __k e res var_tys env = .ok __v := by
  rw [consume_expr_moves_dispatch] at __h
  cases __r : __kayo_fn_consume_expr_moves_fuel __k e res var_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_expr_moves_request_eval {ε : Type} (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_expr_moves (ε := ε) e res var_tys env) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_consume_expr_moves_fuel __k e res var_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_expr_moves KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_expr_moves_dispatch]
  cases __kayo_fn_consume_expr_moves_fuel __k e res var_tys env <;> rfl

theorem consume_expr_moves_request_run (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_expr_moves (ε := Empty) e res var_tys env) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_consume_expr_moves_fuel __k e res var_tys env := by
  unfold KayoProg.run
  rw [consume_expr_moves_request_eval]
  cases __kayo_fn_consume_expr_moves_fuel __k e res var_tys env <;> rfl


theorem consume_field_inits_zero (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_field_inits_fuel 0 fs res var_tys env = .timeout := rfl

theorem consume_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step (__k + 1) (.call_consume_field_inits fs res var_tys env) =
      tagOutcome kayo_check_block_res_innerOut.ret_consume_field_inits (KayoProg.run (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_check_block_res_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_check_block_res_inner_step __k) kayo_check_block_res_innerOut.ret_consume_field_inits

theorem consume_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_field_inits_fuel (__k + 1) fs res var_tys env = KayoProg.run (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_check_block_res_inner_step __k) := by
  unfold __kayo_fn_consume_field_inits_fuel
  rw [consume_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_check_block_res_inner_step __k) <;> rfl

theorem consume_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_block_res_inner_step __k (.call_consume_field_inits fs res var_tys env) = tagOutcome kayo_check_block_res_innerOut.ret_consume_field_inits (__kayo_fn_consume_field_inits_fuel __k fs res var_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_field_inits_raw_succ, consume_field_inits_succ]

theorem consume_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_block_res_innerOut)
    (__h : runFuel kayo_check_block_res_inner_step __k (.call_consume_field_inits fs res var_tys env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_field_inits __v ∧ __kayo_fn_consume_field_inits_fuel __k fs res var_tys env = .ok __v := by
  rw [consume_field_inits_dispatch] at __h
  cases __r : __kayo_fn_consume_field_inits_fuel __k fs res var_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_field_inits (ε := ε) fs res var_tys env) (runFuel kayo_check_block_res_inner_step __k) =
      match __kayo_fn_consume_field_inits_fuel __k fs res var_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_field_inits_dispatch]
  cases __kayo_fn_consume_field_inits_fuel __k fs res var_tys env <;> rfl

theorem consume_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_field_inits (ε := Empty) fs res var_tys env) (runFuel kayo_check_block_res_inner_step __k) = __kayo_fn_consume_field_inits_fuel __k fs res var_tys env := by
  unfold KayoProg.run
  rw [consume_field_inits_request_eval]
  cases __kayo_fn_consume_field_inits_fuel __k fs res var_tys env <;> rfl


end KayoSpec
