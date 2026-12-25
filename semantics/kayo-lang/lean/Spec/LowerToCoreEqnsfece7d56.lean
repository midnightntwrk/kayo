module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_infer_args_zero (args : (List KExpr)) (tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KExpr)) :
    __kayo_fn_hm_infer_args_fuel 0 args tys locals st acc = .timeout := rfl

theorem hm_infer_args_raw_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KExpr)) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_args args tys locals st acc) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_args (KayoProg.run (__kayo_body_hm_infer_args args tys locals st acc) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_args args tys locals st acc) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_args

theorem hm_infer_args_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KExpr)) :
    __kayo_fn_hm_infer_args_fuel (__k + 1) args tys locals st acc = KayoProg.run (__kayo_body_hm_infer_args args tys locals st acc) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_args_fuel
  rw [hm_infer_args_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_args args tys locals st acc) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_args_dispatch (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KExpr)) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_args args tys locals st acc) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_args (__kayo_fn_hm_infer_args_fuel __k args tys locals st acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_args_raw_succ, hm_infer_args_succ]

theorem hm_infer_args_return_tag (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KExpr)) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_args args tys locals st acc) = .ok __out) :
    ∃ __v : ((List KExpr) × HmState), __out = .ret_hm_infer_args __v ∧ __kayo_fn_hm_infer_args_fuel __k args tys locals st acc = .ok __v := by
  rw [hm_infer_args_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_args_fuel __k args tys locals st acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_args_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KExpr)) :
    KayoProg.eval (__kayo_req_hm_infer_args (ε := ε) args tys locals st acc) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_args_fuel __k args tys locals st acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_args_dispatch]
  cases __kayo_fn_hm_infer_args_fuel __k args tys locals st acc <;> rfl

theorem hm_infer_args_request_run (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KExpr)) :
    KayoProg.run (__kayo_req_hm_infer_args (ε := Empty) args tys locals st acc) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_args_fuel __k args tys locals st acc := by
  unfold KayoProg.run
  rw [hm_infer_args_request_eval]
  cases __kayo_fn_hm_infer_args_fuel __k args tys locals st acc <;> rfl


theorem hm_infer_arms_zero (arms : (List KMatchArm)) (scrut_ty : KType) (ret_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KMatchArm)) :
    __kayo_fn_hm_infer_arms_fuel 0 arms scrut_ty ret_ty locals st acc = .timeout := rfl

theorem hm_infer_arms_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scrut_ty : KType) (ret_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KMatchArm)) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_arms arms scrut_ty ret_ty locals st acc) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_arms (KayoProg.run (__kayo_body_hm_infer_arms arms scrut_ty ret_ty locals st acc) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_arms arms scrut_ty ret_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_arms

theorem hm_infer_arms_succ (__k : Nat) (arms : (List KMatchArm)) (scrut_ty : KType) (ret_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KMatchArm)) :
    __kayo_fn_hm_infer_arms_fuel (__k + 1) arms scrut_ty ret_ty locals st acc = KayoProg.run (__kayo_body_hm_infer_arms arms scrut_ty ret_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_arms_fuel
  rw [hm_infer_arms_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_arms arms scrut_ty ret_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_arms_dispatch (__k : Nat) (arms : (List KMatchArm)) (scrut_ty : KType) (ret_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KMatchArm)) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_arms arms scrut_ty ret_ty locals st acc) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_arms (__kayo_fn_hm_infer_arms_fuel __k arms scrut_ty ret_ty locals st acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_arms_raw_succ, hm_infer_arms_succ]

theorem hm_infer_arms_return_tag (__k : Nat) (arms : (List KMatchArm)) (scrut_ty : KType) (ret_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KMatchArm)) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_arms arms scrut_ty ret_ty locals st acc) = .ok __out) :
    ∃ __v : ((List KMatchArm) × HmState), __out = .ret_hm_infer_arms __v ∧ __kayo_fn_hm_infer_arms_fuel __k arms scrut_ty ret_ty locals st acc = .ok __v := by
  rw [hm_infer_arms_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_arms_fuel __k arms scrut_ty ret_ty locals st acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scrut_ty : KType) (ret_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KMatchArm)) :
    KayoProg.eval (__kayo_req_hm_infer_arms (ε := ε) arms scrut_ty ret_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_arms_fuel __k arms scrut_ty ret_ty locals st acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_arms_dispatch]
  cases __kayo_fn_hm_infer_arms_fuel __k arms scrut_ty ret_ty locals st acc <;> rfl

theorem hm_infer_arms_request_run (__k : Nat) (arms : (List KMatchArm)) (scrut_ty : KType) (ret_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KMatchArm)) :
    KayoProg.run (__kayo_req_hm_infer_arms (ε := Empty) arms scrut_ty ret_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_arms_fuel __k arms scrut_ty ret_ty locals st acc := by
  unfold KayoProg.run
  rw [hm_infer_arms_request_eval]
  cases __kayo_fn_hm_infer_arms_fuel __k arms scrut_ty ret_ty locals st acc <;> rfl


theorem hm_infer_bin_same_zero (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_bin_same_fuel 0 a b exp locals st = .timeout := rfl

theorem hm_infer_bin_same_raw_succ (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_bin_same a b exp locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_bin_same (KayoProg.run (__kayo_body_hm_infer_bin_same a b exp locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_bin_same a b exp locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_bin_same

theorem hm_infer_bin_same_succ (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_bin_same_fuel (__k + 1) a b exp locals st = KayoProg.run (__kayo_body_hm_infer_bin_same a b exp locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_bin_same_fuel
  rw [hm_infer_bin_same_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_bin_same a b exp locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_bin_same_dispatch (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_bin_same a b exp locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_bin_same (__kayo_fn_hm_infer_bin_same_fuel __k a b exp locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_bin_same_raw_succ, hm_infer_bin_same_succ]

theorem hm_infer_bin_same_return_tag (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_bin_same a b exp locals st) = .ok __out) :
    ∃ __v : (KExpr × (KExpr × (KType × HmState))), __out = .ret_hm_infer_bin_same __v ∧ __kayo_fn_hm_infer_bin_same_fuel __k a b exp locals st = .ok __v := by
  rw [hm_infer_bin_same_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_bin_same_fuel __k a b exp locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_bin_same_request_eval {ε : Type} (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_bin_same (ε := ε) a b exp locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_bin_same_fuel __k a b exp locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_bin_same KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_bin_same_dispatch]
  cases __kayo_fn_hm_infer_bin_same_fuel __k a b exp locals st <;> rfl

theorem hm_infer_bin_same_request_run (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_bin_same (ε := Empty) a b exp locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_bin_same_fuel __k a b exp locals st := by
  unfold KayoProg.run
  rw [hm_infer_bin_same_request_eval]
  cases __kayo_fn_hm_infer_bin_same_fuel __k a b exp locals st <;> rfl


theorem hm_infer_block_zero (b : KBlock) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_block_fuel 0 b exp locals st = .timeout := rfl

theorem hm_infer_block_raw_succ (__k : Nat) (b : KBlock) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_block b exp locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_block (KayoProg.run (__kayo_body_hm_infer_block b exp locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_block b exp locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_block

theorem hm_infer_block_succ (__k : Nat) (b : KBlock) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_block_fuel (__k + 1) b exp locals st = KayoProg.run (__kayo_body_hm_infer_block b exp locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_block_fuel
  rw [hm_infer_block_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_block b exp locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_block_dispatch (__k : Nat) (b : KBlock) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_block b exp locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_block (__kayo_fn_hm_infer_block_fuel __k b exp locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_block_raw_succ, hm_infer_block_succ]

theorem hm_infer_block_return_tag (__k : Nat) (b : KBlock) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_block b exp locals st) = .ok __out) :
    ∃ __v : (KBlock × (KType × HmState)), __out = .ret_hm_infer_block __v ∧ __kayo_fn_hm_infer_block_fuel __k b exp locals st = .ok __v := by
  rw [hm_infer_block_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_block_fuel __k b exp locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_block (ε := ε) b exp locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_block_fuel __k b exp locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_block_dispatch]
  cases __kayo_fn_hm_infer_block_fuel __k b exp locals st <;> rfl

theorem hm_infer_block_request_run (__k : Nat) (b : KBlock) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_block (ε := Empty) b exp locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_block_fuel __k b exp locals st := by
  unfold KayoProg.run
  rw [hm_infer_block_request_eval]
  cases __kayo_fn_hm_infer_block_fuel __k b exp locals st <;> rfl


theorem hm_infer_bool_bin_zero (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_bool_bin_fuel 0 a b exp locals st = .timeout := rfl

theorem hm_infer_bool_bin_raw_succ (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_bool_bin a b exp locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_bool_bin (KayoProg.run (__kayo_body_hm_infer_bool_bin a b exp locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_bool_bin a b exp locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_bool_bin

theorem hm_infer_bool_bin_succ (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_bool_bin_fuel (__k + 1) a b exp locals st = KayoProg.run (__kayo_body_hm_infer_bool_bin a b exp locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_bool_bin_fuel
  rw [hm_infer_bool_bin_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_bool_bin a b exp locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_bool_bin_dispatch (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_bool_bin a b exp locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_bool_bin (__kayo_fn_hm_infer_bool_bin_fuel __k a b exp locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_bool_bin_raw_succ, hm_infer_bool_bin_succ]

theorem hm_infer_bool_bin_return_tag (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_bool_bin a b exp locals st) = .ok __out) :
    ∃ __v : (KExpr × (KExpr × (KType × HmState))), __out = .ret_hm_infer_bool_bin __v ∧ __kayo_fn_hm_infer_bool_bin_fuel __k a b exp locals st = .ok __v := by
  rw [hm_infer_bool_bin_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_bool_bin_fuel __k a b exp locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_bool_bin_request_eval {ε : Type} (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_bool_bin (ε := ε) a b exp locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_bool_bin_fuel __k a b exp locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_bool_bin KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_bool_bin_dispatch]
  cases __kayo_fn_hm_infer_bool_bin_fuel __k a b exp locals st <;> rfl

theorem hm_infer_bool_bin_request_run (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_bool_bin (ε := Empty) a b exp locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_bool_bin_fuel __k a b exp locals st := by
  unfold KayoProg.run
  rw [hm_infer_bool_bin_request_eval]
  cases __kayo_fn_hm_infer_bool_bin_fuel __k a b exp locals st <;> rfl


theorem hm_infer_call_zero (name : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_call_fuel 0 name args exp locals st = .timeout := rfl

theorem hm_infer_call_raw_succ (__k : Nat) (name : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_call name args exp locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_call (KayoProg.run (__kayo_body_hm_infer_call name args exp locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_call name args exp locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_call

theorem hm_infer_call_succ (__k : Nat) (name : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_call_fuel (__k + 1) name args exp locals st = KayoProg.run (__kayo_body_hm_infer_call name args exp locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_call_fuel
  rw [hm_infer_call_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_call name args exp locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_call_dispatch (__k : Nat) (name : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_call name args exp locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_call (__kayo_fn_hm_infer_call_fuel __k name args exp locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_call_raw_succ, hm_infer_call_succ]

theorem hm_infer_call_return_tag (__k : Nat) (name : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_call name args exp locals st) = .ok __out) :
    ∃ __v : ((List KExpr) × (KType × HmState)), __out = .ret_hm_infer_call __v ∧ __kayo_fn_hm_infer_call_fuel __k name args exp locals st = .ok __v := by
  rw [hm_infer_call_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_call_fuel __k name args exp locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_call_request_eval {ε : Type} (__k : Nat) (name : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_call (ε := ε) name args exp locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_call_fuel __k name args exp locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_call_dispatch]
  cases __kayo_fn_hm_infer_call_fuel __k name args exp locals st <;> rfl

theorem hm_infer_call_request_run (__k : Nat) (name : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_call (ε := Empty) name args exp locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_call_fuel __k name args exp locals st := by
  unfold KayoProg.run
  rw [hm_infer_call_request_eval]
  cases __kayo_fn_hm_infer_call_fuel __k name args exp locals st <;> rfl


theorem hm_infer_cmp_zero (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_cmp_fuel 0 a b exp locals st = .timeout := rfl

theorem hm_infer_cmp_raw_succ (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_cmp a b exp locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_cmp (KayoProg.run (__kayo_body_hm_infer_cmp a b exp locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_cmp a b exp locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_cmp

theorem hm_infer_cmp_succ (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_cmp_fuel (__k + 1) a b exp locals st = KayoProg.run (__kayo_body_hm_infer_cmp a b exp locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_cmp_fuel
  rw [hm_infer_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_cmp a b exp locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_cmp_dispatch (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_cmp a b exp locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_cmp (__kayo_fn_hm_infer_cmp_fuel __k a b exp locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_cmp_raw_succ, hm_infer_cmp_succ]

theorem hm_infer_cmp_return_tag (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_cmp a b exp locals st) = .ok __out) :
    ∃ __v : (KExpr × (KExpr × (KType × HmState))), __out = .ret_hm_infer_cmp __v ∧ __kayo_fn_hm_infer_cmp_fuel __k a b exp locals st = .ok __v := by
  rw [hm_infer_cmp_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_cmp_fuel __k a b exp locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_cmp_request_eval {ε : Type} (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_cmp (ε := ε) a b exp locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_cmp_fuel __k a b exp locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_cmp_dispatch]
  cases __kayo_fn_hm_infer_cmp_fuel __k a b exp locals st <;> rfl

theorem hm_infer_cmp_request_run (__k : Nat) (a : KExpr) (b : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_cmp (ε := Empty) a b exp locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_cmp_fuel __k a b exp locals st := by
  unfold KayoProg.run
  rw [hm_infer_cmp_request_eval]
  cases __kayo_fn_hm_infer_cmp_fuel __k a b exp locals st <;> rfl


theorem hm_infer_expr_zero (e : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_expr_fuel 0 e exp locals st = .timeout := rfl

theorem hm_infer_expr_raw_succ (__k : Nat) (e : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_expr e exp locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_expr (KayoProg.run (__kayo_body_hm_infer_expr e exp locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_expr e exp locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_expr

theorem hm_infer_expr_succ (__k : Nat) (e : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_expr_fuel (__k + 1) e exp locals st = KayoProg.run (__kayo_body_hm_infer_expr e exp locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_expr_fuel
  rw [hm_infer_expr_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_expr e exp locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_expr_dispatch (__k : Nat) (e : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_expr e exp locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_expr (__kayo_fn_hm_infer_expr_fuel __k e exp locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_expr_raw_succ, hm_infer_expr_succ]

theorem hm_infer_expr_return_tag (__k : Nat) (e : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_expr e exp locals st) = .ok __out) :
    ∃ __v : (KExpr × (KType × HmState)), __out = .ret_hm_infer_expr __v ∧ __kayo_fn_hm_infer_expr_fuel __k e exp locals st = .ok __v := by
  rw [hm_infer_expr_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_expr_fuel __k e exp locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_expr (ε := ε) e exp locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_expr_fuel __k e exp locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_expr_dispatch]
  cases __kayo_fn_hm_infer_expr_fuel __k e exp locals st <;> rfl

theorem hm_infer_expr_request_run (__k : Nat) (e : KExpr) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_expr (ε := Empty) e exp locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_expr_fuel __k e exp locals st := by
  unfold KayoProg.run
  rw [hm_infer_expr_request_eval]
  cases __kayo_fn_hm_infer_expr_fuel __k e exp locals st <;> rfl


theorem hm_infer_field_inits_zero (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (spread_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KFieldInit)) :
    __kayo_fn_hm_infer_field_inits_fuel 0 fs decls spread_ty locals st acc = .timeout := rfl

theorem hm_infer_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (spread_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KFieldInit)) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_field_inits fs decls spread_ty locals st acc) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_field_inits (KayoProg.run (__kayo_body_hm_infer_field_inits fs decls spread_ty locals st acc) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_field_inits fs decls spread_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_field_inits

theorem hm_infer_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (spread_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KFieldInit)) :
    __kayo_fn_hm_infer_field_inits_fuel (__k + 1) fs decls spread_ty locals st acc = KayoProg.run (__kayo_body_hm_infer_field_inits fs decls spread_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_field_inits_fuel
  rw [hm_infer_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_field_inits fs decls spread_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (spread_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KFieldInit)) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_field_inits fs decls spread_ty locals st acc) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_field_inits (__kayo_fn_hm_infer_field_inits_fuel __k fs decls spread_ty locals st acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_field_inits_raw_succ, hm_infer_field_inits_succ]

theorem hm_infer_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (spread_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KFieldInit)) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_field_inits fs decls spread_ty locals st acc) = .ok __out) :
    ∃ __v : ((List KFieldInit) × HmState), __out = .ret_hm_infer_field_inits __v ∧ __kayo_fn_hm_infer_field_inits_fuel __k fs decls spread_ty locals st acc = .ok __v := by
  rw [hm_infer_field_inits_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_field_inits_fuel __k fs decls spread_ty locals st acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (spread_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KFieldInit)) :
    KayoProg.eval (__kayo_req_hm_infer_field_inits (ε := ε) fs decls spread_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_field_inits_fuel __k fs decls spread_ty locals st acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_field_inits_dispatch]
  cases __kayo_fn_hm_infer_field_inits_fuel __k fs decls spread_ty locals st acc <;> rfl

theorem hm_infer_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (spread_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KFieldInit)) :
    KayoProg.run (__kayo_req_hm_infer_field_inits (ε := Empty) fs decls spread_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_field_inits_fuel __k fs decls spread_ty locals st acc := by
  unfold KayoProg.run
  rw [hm_infer_field_inits_request_eval]
  cases __kayo_fn_hm_infer_field_inits_fuel __k fs decls spread_ty locals st acc <;> rfl


theorem hm_infer_guard_block_zero (b : KBlock) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_guard_block_fuel 0 b locals st = .timeout := rfl

theorem hm_infer_guard_block_raw_succ (__k : Nat) (b : KBlock) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_guard_block b locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_guard_block (KayoProg.run (__kayo_body_hm_infer_guard_block b locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_guard_block b locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_guard_block

theorem hm_infer_guard_block_succ (__k : Nat) (b : KBlock) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_guard_block_fuel (__k + 1) b locals st = KayoProg.run (__kayo_body_hm_infer_guard_block b locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_guard_block_fuel
  rw [hm_infer_guard_block_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_guard_block b locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_guard_block_dispatch (__k : Nat) (b : KBlock) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_guard_block b locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_guard_block (__kayo_fn_hm_infer_guard_block_fuel __k b locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_guard_block_raw_succ, hm_infer_guard_block_succ]

theorem hm_infer_guard_block_return_tag (__k : Nat) (b : KBlock) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_guard_block b locals st) = .ok __out) :
    ∃ __v : (KBlock × ((KayoMap String KType) × HmState)), __out = .ret_hm_infer_guard_block __v ∧ __kayo_fn_hm_infer_guard_block_fuel __k b locals st = .ok __v := by
  rw [hm_infer_guard_block_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_guard_block_fuel __k b locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_guard_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_guard_block (ε := ε) b locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_guard_block_fuel __k b locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_guard_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_guard_block_dispatch]
  cases __kayo_fn_hm_infer_guard_block_fuel __k b locals st <;> rfl

theorem hm_infer_guard_block_request_run (__k : Nat) (b : KBlock) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_guard_block (ε := Empty) b locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_guard_block_fuel __k b locals st := by
  unfold KayoProg.run
  rw [hm_infer_guard_block_request_eval]
  cases __kayo_fn_hm_infer_guard_block_fuel __k b locals st <;> rfl


theorem hm_infer_list_elems_zero (es : (List KListElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KListElem)) :
    __kayo_fn_hm_infer_list_elems_fuel 0 es elem_ty list_ty locals st acc = .timeout := rfl

theorem hm_infer_list_elems_raw_succ (__k : Nat) (es : (List KListElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KListElem)) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_list_elems es elem_ty list_ty locals st acc) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_list_elems (KayoProg.run (__kayo_body_hm_infer_list_elems es elem_ty list_ty locals st acc) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_list_elems es elem_ty list_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_list_elems

theorem hm_infer_list_elems_succ (__k : Nat) (es : (List KListElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KListElem)) :
    __kayo_fn_hm_infer_list_elems_fuel (__k + 1) es elem_ty list_ty locals st acc = KayoProg.run (__kayo_body_hm_infer_list_elems es elem_ty list_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_list_elems_fuel
  rw [hm_infer_list_elems_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_list_elems es elem_ty list_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_list_elems_dispatch (__k : Nat) (es : (List KListElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KListElem)) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_list_elems es elem_ty list_ty locals st acc) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_list_elems (__kayo_fn_hm_infer_list_elems_fuel __k es elem_ty list_ty locals st acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_list_elems_raw_succ, hm_infer_list_elems_succ]

theorem hm_infer_list_elems_return_tag (__k : Nat) (es : (List KListElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KListElem)) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_list_elems es elem_ty list_ty locals st acc) = .ok __out) :
    ∃ __v : ((List KListElem) × HmState), __out = .ret_hm_infer_list_elems __v ∧ __kayo_fn_hm_infer_list_elems_fuel __k es elem_ty list_ty locals st acc = .ok __v := by
  rw [hm_infer_list_elems_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_list_elems_fuel __k es elem_ty list_ty locals st acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_list_elems_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KListElem)) :
    KayoProg.eval (__kayo_req_hm_infer_list_elems (ε := ε) es elem_ty list_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_list_elems_fuel __k es elem_ty list_ty locals st acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_list_elems KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_list_elems_dispatch]
  cases __kayo_fn_hm_infer_list_elems_fuel __k es elem_ty list_ty locals st acc <;> rfl

theorem hm_infer_list_elems_request_run (__k : Nat) (es : (List KListElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (st : HmState) (acc : (List KListElem)) :
    KayoProg.run (__kayo_req_hm_infer_list_elems (ε := Empty) es elem_ty list_ty locals st acc) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_list_elems_fuel __k es elem_ty list_ty locals st acc := by
  unfold KayoProg.run
  rw [hm_infer_list_elems_request_eval]
  cases __kayo_fn_hm_infer_list_elems_fuel __k es elem_ty list_ty locals st acc <;> rfl


theorem hm_infer_qual_call_zero (ns : String) (op : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_qual_call_fuel 0 ns op args exp locals st = .timeout := rfl

theorem hm_infer_qual_call_raw_succ (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_qual_call ns op args exp locals st) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_qual_call (KayoProg.run (__kayo_body_hm_infer_qual_call ns op args exp locals st) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_qual_call ns op args exp locals st) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_qual_call

theorem hm_infer_qual_call_succ (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_infer_qual_call_fuel (__k + 1) ns op args exp locals st = KayoProg.run (__kayo_body_hm_infer_qual_call ns op args exp locals st) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_qual_call_fuel
  rw [hm_infer_qual_call_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_qual_call ns op args exp locals st) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_qual_call_dispatch (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_qual_call ns op args exp locals st) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_qual_call (__kayo_fn_hm_infer_qual_call_fuel __k ns op args exp locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_qual_call_raw_succ, hm_infer_qual_call_succ]

theorem hm_infer_qual_call_return_tag (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_qual_call ns op args exp locals st) = .ok __out) :
    ∃ __v : ((List KExpr) × (KType × HmState)), __out = .ret_hm_infer_qual_call __v ∧ __kayo_fn_hm_infer_qual_call_fuel __k ns op args exp locals st = .ok __v := by
  rw [hm_infer_qual_call_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_qual_call_fuel __k ns op args exp locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_qual_call_request_eval {ε : Type} (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_infer_qual_call (ε := ε) ns op args exp locals st) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_qual_call_fuel __k ns op args exp locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_qual_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_qual_call_dispatch]
  cases __kayo_fn_hm_infer_qual_call_fuel __k ns op args exp locals st <;> rfl

theorem hm_infer_qual_call_request_run (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (exp : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_infer_qual_call (ε := Empty) ns op args exp locals st) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_qual_call_fuel __k ns op args exp locals st := by
  unfold KayoProg.run
  rw [hm_infer_qual_call_request_eval]
  cases __kayo_fn_hm_infer_qual_call_fuel __k ns op args exp locals st <;> rfl


theorem hm_infer_tuple_zero (xs : (List KExpr)) (exp_tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc_e : (List KExpr)) (acc_t : (List KType)) :
    __kayo_fn_hm_infer_tuple_fuel 0 xs exp_tys locals st acc_e acc_t = .timeout := rfl

theorem hm_infer_tuple_raw_succ (__k : Nat) (xs : (List KExpr)) (exp_tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc_e : (List KExpr)) (acc_t : (List KType)) :
    runFuel kayo_hm_infer_args_step (__k + 1) (.call_hm_infer_tuple xs exp_tys locals st acc_e acc_t) =
      tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_tuple (KayoProg.run (__kayo_body_hm_infer_tuple xs exp_tys locals st acc_e acc_t) (runFuel kayo_hm_infer_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_infer_tuple xs exp_tys locals st acc_e acc_t) (runFuel kayo_hm_infer_args_step __k) kayo_hm_infer_argsOut.ret_hm_infer_tuple

theorem hm_infer_tuple_succ (__k : Nat) (xs : (List KExpr)) (exp_tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc_e : (List KExpr)) (acc_t : (List KType)) :
    __kayo_fn_hm_infer_tuple_fuel (__k + 1) xs exp_tys locals st acc_e acc_t = KayoProg.run (__kayo_body_hm_infer_tuple xs exp_tys locals st acc_e acc_t) (runFuel kayo_hm_infer_args_step __k) := by
  unfold __kayo_fn_hm_infer_tuple_fuel
  rw [hm_infer_tuple_raw_succ]
  cases KayoProg.run (__kayo_body_hm_infer_tuple xs exp_tys locals st acc_e acc_t) (runFuel kayo_hm_infer_args_step __k) <;> rfl

theorem hm_infer_tuple_dispatch (__k : Nat) (xs : (List KExpr)) (exp_tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc_e : (List KExpr)) (acc_t : (List KType)) :
    runFuel kayo_hm_infer_args_step __k (.call_hm_infer_tuple xs exp_tys locals st acc_e acc_t) = tagOutcome kayo_hm_infer_argsOut.ret_hm_infer_tuple (__kayo_fn_hm_infer_tuple_fuel __k xs exp_tys locals st acc_e acc_t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_infer_tuple_raw_succ, hm_infer_tuple_succ]

theorem hm_infer_tuple_return_tag (__k : Nat) (xs : (List KExpr)) (exp_tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc_e : (List KExpr)) (acc_t : (List KType)) (__out : kayo_hm_infer_argsOut)
    (__h : runFuel kayo_hm_infer_args_step __k (.call_hm_infer_tuple xs exp_tys locals st acc_e acc_t) = .ok __out) :
    ∃ __v : ((List KExpr) × ((List KType) × HmState)), __out = .ret_hm_infer_tuple __v ∧ __kayo_fn_hm_infer_tuple_fuel __k xs exp_tys locals st acc_e acc_t = .ok __v := by
  rw [hm_infer_tuple_dispatch] at __h
  cases __r : __kayo_fn_hm_infer_tuple_fuel __k xs exp_tys locals st acc_e acc_t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_infer_tuple_request_eval {ε : Type} (__k : Nat) (xs : (List KExpr)) (exp_tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc_e : (List KExpr)) (acc_t : (List KType)) :
    KayoProg.eval (__kayo_req_hm_infer_tuple (ε := ε) xs exp_tys locals st acc_e acc_t) (runFuel kayo_hm_infer_args_step __k) =
      match __kayo_fn_hm_infer_tuple_fuel __k xs exp_tys locals st acc_e acc_t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_infer_tuple KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_infer_tuple_dispatch]
  cases __kayo_fn_hm_infer_tuple_fuel __k xs exp_tys locals st acc_e acc_t <;> rfl

theorem hm_infer_tuple_request_run (__k : Nat) (xs : (List KExpr)) (exp_tys : (List KType)) (locals : (KayoMap String KType)) (st : HmState) (acc_e : (List KExpr)) (acc_t : (List KType)) :
    KayoProg.run (__kayo_req_hm_infer_tuple (ε := Empty) xs exp_tys locals st acc_e acc_t) (runFuel kayo_hm_infer_args_step __k) = __kayo_fn_hm_infer_tuple_fuel __k xs exp_tys locals st acc_e acc_t := by
  unfold KayoProg.run
  rw [hm_infer_tuple_request_eval]
  cases __kayo_fn_hm_infer_tuple_fuel __k xs exp_tys locals st acc_e acc_t <;> rfl


end KayoSpec
