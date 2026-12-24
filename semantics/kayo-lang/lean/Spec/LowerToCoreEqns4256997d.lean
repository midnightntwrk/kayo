module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

<<<<<<<< HEAD:semantics/kayo-lang/lean/Spec/LowerToCoreEqns4256997d.lean
theorem lower_fn_parts_zero (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel 0 is_partial attrs name tps ps ret_ty req_opt body base = .timeout := rfl

theorem lower_fn_parts_raw_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step (__k + 1) (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) =
      tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) kayo_lower_fn_partsOut.ret_lower_fn_parts

theorem lower_fn_parts_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel (__k + 1) is_partial attrs name tps ps ret_ty req_opt body base = KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) := by
  unfold __kayo_fn_lower_fn_parts_fuel
  rw [lower_fn_parts_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) <;> rfl

theorem lower_fn_parts_dispatch (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (__kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_parts_raw_succ, lower_fn_parts_succ]

theorem lower_fn_parts_return_tag (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) (__out : kayo_lower_fn_partsOut)
    (__h : runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_fn_parts __v ∧ __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base = .ok __v := by
  rw [lower_fn_parts_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_parts_request_eval {ε : Type} (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_parts (ε := ε) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) =
      match __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_parts_dispatch]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl

theorem lower_fn_parts_request_run (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_parts (ε := Empty) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) = __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base := by
  unfold KayoProg.run
  rw [lower_fn_parts_request_eval]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl


theorem settled_zero (ts : (List KType)) :
    __kayo_fn_settled_fuel 0 ts = .timeout := rfl

theorem settled_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_settled_step (__k + 1) (.call_settled ts) =
      tagOutcome kayo_settledOut.ret_settled (KayoProg.run (__kayo_body_settled ts) (runFuel kayo_settled_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settled ts) (runFuel kayo_settled_step __k) kayo_settledOut.ret_settled

theorem settled_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_settled_fuel (__k + 1) ts = KayoProg.run (__kayo_body_settled ts) (runFuel kayo_settled_step __k) := by
  unfold __kayo_fn_settled_fuel
  rw [settled_raw_succ]
  cases KayoProg.run (__kayo_body_settled ts) (runFuel kayo_settled_step __k) <;> rfl

theorem settled_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_settled_step __k (.call_settled ts) = tagOutcome kayo_settledOut.ret_settled (__kayo_fn_settled_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settled_raw_succ, settled_succ]

theorem settled_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_settledOut)
    (__h : runFuel kayo_settled_step __k (.call_settled ts) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_settled __v ∧ __kayo_fn_settled_fuel __k ts = .ok __v := by
  rw [settled_dispatch] at __h
  cases __r : __kayo_fn_settled_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settled_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_settled (ε := ε) ts) (runFuel kayo_settled_step __k) =
      match __kayo_fn_settled_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settled KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settled_dispatch]
  cases __kayo_fn_settled_fuel __k ts <;> rfl

theorem settled_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_settled (ε := Empty) ts) (runFuel kayo_settled_step __k) = __kayo_fn_settled_fuel __k ts := by
  unfold KayoProg.run
  rw [settled_request_eval]
  cases __kayo_fn_settled_fuel __k ts <;> rfl


theorem expr_ty_zero (t : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_expr_ty_fuel 0 t ctx = .timeout := rfl

theorem expr_ty_raw_succ (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_expr_ty_step (__k + 1) (.call_expr_ty t ctx) =
      tagOutcome kayo_expr_tyOut.ret_expr_ty (KayoProg.run (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k) kayo_expr_tyOut.ret_expr_ty

theorem expr_ty_succ (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_expr_ty_fuel (__k + 1) t ctx = KayoProg.run (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k) := by
  unfold __kayo_fn_expr_ty_fuel
  rw [expr_ty_raw_succ]
  cases KayoProg.run (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k) <;> rfl

theorem expr_ty_dispatch (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_expr_ty_step __k (.call_expr_ty t ctx) = tagOutcome kayo_expr_tyOut.ret_expr_ty (__kayo_fn_expr_ty_fuel __k t ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_ty_raw_succ, expr_ty_succ]

theorem expr_ty_return_tag (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) (__out : kayo_expr_tyOut)
    (__h : runFuel kayo_expr_ty_step __k (.call_expr_ty t ctx) = .ok __out) :
    ∃ __v : String, __out = .ret_expr_ty __v ∧ __kayo_fn_expr_ty_fuel __k t ctx = .ok __v := by
  rw [expr_ty_dispatch] at __h
  cases __r : __kayo_fn_expr_ty_fuel __k t ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_ty_request_eval {ε : Type} (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_expr_ty (ε := ε) t ctx) (runFuel kayo_expr_ty_step __k) =
      match __kayo_fn_expr_ty_fuel __k t ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_ty_dispatch]
  cases __kayo_fn_expr_ty_fuel __k t ctx <;> rfl

theorem expr_ty_request_run (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_expr_ty (ε := Empty) t ctx) (runFuel kayo_expr_ty_step __k) = __kayo_fn_expr_ty_fuel __k t ctx := by
  unfold KayoProg.run
  rw [expr_ty_request_eval]
  cases __kayo_fn_expr_ty_fuel __k t ctx <;> rfl


theorem lv2_ty_zero (t : KType) :
    __kayo_fn_lv2_ty_fuel 0 t = .timeout := rfl
========
theorem lower_fn_params_zero (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) :
    __kayo_fn_lower_fn_params_fuel 0 ps ctx acc = .timeout := rfl
>>>>>>>> main:semantics/kayo-lang/lean/Spec/LowerToCoreEqns65dabe10.lean

theorem lower_fn_params_raw_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) :
    runFuel kayo_lower_fn_params_step (__k + 1) (.call_lower_fn_params ps ctx acc) =
      tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) kayo_lower_fn_paramsOut.ret_lower_fn_params

theorem lower_fn_params_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) :
    __kayo_fn_lower_fn_params_fuel (__k + 1) ps ctx acc = KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) := by
  unfold __kayo_fn_lower_fn_params_fuel
  rw [lower_fn_params_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) <;> rfl

theorem lower_fn_params_dispatch (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) :
    runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (__kayo_fn_lower_fn_params_fuel __k ps ctx acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_params_raw_succ, lower_fn_params_succ]

theorem lower_fn_params_return_tag (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) (__out : kayo_lower_fn_paramsOut)
    (__h : runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = .ok __out) :
    ∃ __v : ((List Param) × LowerCtx), __out = .ret_lower_fn_params __v ∧ __kayo_fn_lower_fn_params_fuel __k ps ctx acc = .ok __v := by
  rw [lower_fn_params_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_params_request_eval {ε : Type} (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) :
    KayoProg.eval (__kayo_req_lower_fn_params (ε := ε) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) =
      match __kayo_fn_lower_fn_params_fuel __k ps ctx acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_params_dispatch]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl

theorem lower_fn_params_request_run (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) :
    KayoProg.run (__kayo_req_lower_fn_params (ε := Empty) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) = __kayo_fn_lower_fn_params_fuel __k ps ctx acc := by
  unfold KayoProg.run
  rw [lower_fn_params_request_eval]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl


<<<<<<<< HEAD:semantics/kayo-lang/lean/Spec/LowerToCoreEqns4256997d.lean
========
theorem lower_fn_parts_zero (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel 0 is_partial attrs name tps ps ret_ty req_opt body base = .timeout := rfl

theorem lower_fn_parts_raw_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step (__k + 1) (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) =
      tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) kayo_lower_fn_partsOut.ret_lower_fn_parts

theorem lower_fn_parts_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel (__k + 1) is_partial attrs name tps ps ret_ty req_opt body base = KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) := by
  unfold __kayo_fn_lower_fn_parts_fuel
  rw [lower_fn_parts_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) <;> rfl

theorem lower_fn_parts_dispatch (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (__kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_parts_raw_succ, lower_fn_parts_succ]

theorem lower_fn_parts_return_tag (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) (__out : kayo_lower_fn_partsOut)
    (__h : runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = .ok __out) :
    ∃ __v : (Except String CoreFn), __out = .ret_lower_fn_parts __v ∧ __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base = .ok __v := by
  rw [lower_fn_parts_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_parts_request_eval {ε : Type} (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_parts (ε := ε) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) =
      match __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_parts_dispatch]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl

theorem lower_fn_parts_request_run (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_parts (ε := Empty) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) = __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base := by
  unfold KayoProg.run
  rw [lower_fn_parts_request_eval]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl


>>>>>>>> main:semantics/kayo-lang/lean/Spec/LowerToCoreEqns65dabe10.lean
end KayoSpec
