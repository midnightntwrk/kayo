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

theorem resource_args_zero (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_resource_args_fuel 0 names ts env = .timeout := rfl

theorem resource_args_raw_succ (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_resource_args_step (__k + 1) (.call_resource_args names ts env) =
      tagOutcome kayo_resource_argsOut.ret_resource_args (KayoProg.run (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k) kayo_resource_argsOut.ret_resource_args

theorem resource_args_succ (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_resource_args_fuel (__k + 1) names ts env = KayoProg.run (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k) := by
  unfold __kayo_fn_resource_args_fuel
  rw [resource_args_raw_succ]
  cases KayoProg.run (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k) <;> rfl

theorem resource_args_dispatch (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_resource_args_step __k (.call_resource_args names ts env) = tagOutcome kayo_resource_argsOut.ret_resource_args (__kayo_fn_resource_args_fuel __k names ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resource_args_raw_succ, resource_args_succ]

theorem resource_args_return_tag (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) (__out : kayo_resource_argsOut)
    (__h : runFuel kayo_resource_args_step __k (.call_resource_args names ts env) = .ok __out) :
    ∃ __v : (List (String × String)), __out = .ret_resource_args __v ∧ __kayo_fn_resource_args_fuel __k names ts env = .ok __v := by
  rw [resource_args_dispatch] at __h
  cases __r : __kayo_fn_resource_args_fuel __k names ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resource_args_request_eval {ε : Type} (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resource_args (ε := ε) names ts env) (runFuel kayo_resource_args_step __k) =
      match __kayo_fn_resource_args_fuel __k names ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resource_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resource_args_dispatch]
  cases __kayo_fn_resource_args_fuel __k names ts env <;> rfl

theorem resource_args_request_run (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resource_args (ε := Empty) names ts env) (runFuel kayo_resource_args_step __k) = __kayo_fn_resource_args_fuel __k names ts env := by
  unfold KayoProg.run
  rw [resource_args_request_eval]
  cases __kayo_fn_resource_args_fuel __k names ts env <;> rfl


theorem try_ok_opt_block_zero (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel 0 b t = .timeout := rfl

theorem try_ok_opt_block_raw_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step (__k + 1) (.call_try_ok_opt_block b t) =
      tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) kayo_try_ok_opt_blockOut.ret_try_ok_opt_block

theorem try_ok_opt_block_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel (__k + 1) b t = KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) := by
  unfold __kayo_fn_try_ok_opt_block_fuel
  rw [try_ok_opt_block_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) <;> rfl

theorem try_ok_opt_block_dispatch (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (__kayo_fn_try_ok_opt_block_fuel __k b t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_opt_block_raw_succ, try_ok_opt_block_succ]

theorem try_ok_opt_block_return_tag (__k : Nat) (b : (Option KBlock)) (t : Bool) (__out : kayo_try_ok_opt_blockOut)
    (__h : runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_opt_block __v ∧ __kayo_fn_try_ok_opt_block_fuel __k b t = .ok __v := by
  rw [try_ok_opt_block_dispatch] at __h
  cases __r : __kayo_fn_try_ok_opt_block_fuel __k b t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_opt_block_request_eval {ε : Type} (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_opt_block (ε := ε) b t) (runFuel kayo_try_ok_opt_block_step __k) =
      match __kayo_fn_try_ok_opt_block_fuel __k b t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_opt_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_opt_block_dispatch]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl

theorem try_ok_opt_block_request_run (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_opt_block (ε := Empty) b t) (runFuel kayo_try_ok_opt_block_step __k) = __kayo_fn_try_ok_opt_block_fuel __k b t := by
  unfold KayoProg.run
  rw [try_ok_opt_block_request_eval]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl


theorem resolve_inst_args_zero (ts : (List KType)) (target : KExpr) (cs : NatScope) :
    __kayo_fn_resolve_inst_args_fuel 0 ts target cs = .timeout := rfl

theorem resolve_inst_args_raw_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (cs : NatScope) :
    runFuel kayo_resolve_inst_args_step (__k + 1) (.call_resolve_inst_args ts target cs) =
      tagOutcome kayo_resolve_inst_argsOut.ret_resolve_inst_args (KayoProg.run (__kayo_body_resolve_inst_args ts target cs) (runFuel kayo_resolve_inst_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_inst_args ts target cs) (runFuel kayo_resolve_inst_args_step __k) kayo_resolve_inst_argsOut.ret_resolve_inst_args

theorem resolve_inst_args_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (cs : NatScope) :
    __kayo_fn_resolve_inst_args_fuel (__k + 1) ts target cs = KayoProg.run (__kayo_body_resolve_inst_args ts target cs) (runFuel kayo_resolve_inst_args_step __k) := by
  unfold __kayo_fn_resolve_inst_args_fuel
  rw [resolve_inst_args_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_inst_args ts target cs) (runFuel kayo_resolve_inst_args_step __k) <;> rfl

theorem resolve_inst_args_dispatch (__k : Nat) (ts : (List KType)) (target : KExpr) (cs : NatScope) :
    runFuel kayo_resolve_inst_args_step __k (.call_resolve_inst_args ts target cs) = tagOutcome kayo_resolve_inst_argsOut.ret_resolve_inst_args (__kayo_fn_resolve_inst_args_fuel __k ts target cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_inst_args_raw_succ, resolve_inst_args_succ]

theorem resolve_inst_args_return_tag (__k : Nat) (ts : (List KType)) (target : KExpr) (cs : NatScope) (__out : kayo_resolve_inst_argsOut)
    (__h : runFuel kayo_resolve_inst_args_step __k (.call_resolve_inst_args ts target cs) = .ok __out) :
    ∃ __v : (Except String (List KType)), __out = .ret_resolve_inst_args __v ∧ __kayo_fn_resolve_inst_args_fuel __k ts target cs = .ok __v := by
  rw [resolve_inst_args_dispatch] at __h
  cases __r : __kayo_fn_resolve_inst_args_fuel __k ts target cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_inst_args_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (target : KExpr) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_inst_args (ε := ε) ts target cs) (runFuel kayo_resolve_inst_args_step __k) =
      match __kayo_fn_resolve_inst_args_fuel __k ts target cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_inst_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_inst_args_dispatch]
  cases __kayo_fn_resolve_inst_args_fuel __k ts target cs <;> rfl

theorem resolve_inst_args_request_run (__k : Nat) (ts : (List KType)) (target : KExpr) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_inst_args (ε := Empty) ts target cs) (runFuel kayo_resolve_inst_args_step __k) = __kayo_fn_resolve_inst_args_fuel __k ts target cs := by
  unfold KayoProg.run
  rw [resolve_inst_args_request_eval]
  cases __kayo_fn_resolve_inst_args_fuel __k ts target cs <;> rfl


theorem v2_check_nats_zero (ts : (List KType)) :
    __kayo_fn_v2_check_nats_fuel 0 ts = .timeout := rfl

theorem v2_check_nats_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_v2_check_nats_step (__k + 1) (.call_v2_check_nats ts) =
      tagOutcome kayo_v2_check_natsOut.ret_v2_check_nats (KayoProg.run (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k) kayo_v2_check_natsOut.ret_v2_check_nats

theorem v2_check_nats_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_v2_check_nats_fuel (__k + 1) ts = KayoProg.run (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k) := by
  unfold __kayo_fn_v2_check_nats_fuel
  rw [v2_check_nats_raw_succ]
  cases KayoProg.run (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k) <;> rfl

theorem v2_check_nats_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_v2_check_nats_step __k (.call_v2_check_nats ts) = tagOutcome kayo_v2_check_natsOut.ret_v2_check_nats (__kayo_fn_v2_check_nats_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_check_nats_raw_succ, v2_check_nats_succ]

theorem v2_check_nats_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_v2_check_natsOut)
    (__h : runFuel kayo_v2_check_nats_step __k (.call_v2_check_nats ts) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_check_nats __v ∧ __kayo_fn_v2_check_nats_fuel __k ts = .ok __v := by
  rw [v2_check_nats_dispatch] at __h
  cases __r : __kayo_fn_v2_check_nats_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_check_nats_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_v2_check_nats (ε := ε) ts) (runFuel kayo_v2_check_nats_step __k) =
      match __kayo_fn_v2_check_nats_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_check_nats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_check_nats_dispatch]
  cases __kayo_fn_v2_check_nats_fuel __k ts <;> rfl

theorem v2_check_nats_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_v2_check_nats (ε := Empty) ts) (runFuel kayo_v2_check_nats_step __k) = __kayo_fn_v2_check_nats_fuel __k ts := by
  unfold KayoProg.run
  rw [v2_check_nats_request_eval]
  cases __kayo_fn_v2_check_nats_fuel __k ts <;> rfl


theorem try_ok_refine_fields_zero (fs : (List KRefineField)) :
    __kayo_fn_try_ok_refine_fields_fuel 0 fs = .timeout := rfl

theorem try_ok_refine_fields_raw_succ (__k : Nat) (fs : (List KRefineField)) :
    runFuel kayo_try_ok_refine_fields_step (__k + 1) (.call_try_ok_refine_fields fs) =
      tagOutcome kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields (KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields

theorem try_ok_refine_fields_succ (__k : Nat) (fs : (List KRefineField)) :
    __kayo_fn_try_ok_refine_fields_fuel (__k + 1) fs = KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) := by
  unfold __kayo_fn_try_ok_refine_fields_fuel
  rw [try_ok_refine_fields_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) <;> rfl

theorem try_ok_refine_fields_dispatch (__k : Nat) (fs : (List KRefineField)) :
    runFuel kayo_try_ok_refine_fields_step __k (.call_try_ok_refine_fields fs) = tagOutcome kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields (__kayo_fn_try_ok_refine_fields_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_refine_fields_raw_succ, try_ok_refine_fields_succ]

theorem try_ok_refine_fields_return_tag (__k : Nat) (fs : (List KRefineField)) (__out : kayo_try_ok_refine_fieldsOut)
    (__h : runFuel kayo_try_ok_refine_fields_step __k (.call_try_ok_refine_fields fs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_refine_fields __v ∧ __kayo_fn_try_ok_refine_fields_fuel __k fs = .ok __v := by
  rw [try_ok_refine_fields_dispatch] at __h
  cases __r : __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_refine_fields_request_eval {ε : Type} (__k : Nat) (fs : (List KRefineField)) :
    KayoProg.eval (__kayo_req_try_ok_refine_fields (ε := ε) fs) (runFuel kayo_try_ok_refine_fields_step __k) =
      match __kayo_fn_try_ok_refine_fields_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_refine_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_refine_fields_dispatch]
  cases __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rfl

theorem try_ok_refine_fields_request_run (__k : Nat) (fs : (List KRefineField)) :
    KayoProg.run (__kayo_req_try_ok_refine_fields (ε := Empty) fs) (runFuel kayo_try_ok_refine_fields_step __k) = __kayo_fn_try_ok_refine_fields_fuel __k fs := by
  unfold KayoProg.run
  rw [try_ok_refine_fields_request_eval]
  cases __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rfl


end KayoSpec
