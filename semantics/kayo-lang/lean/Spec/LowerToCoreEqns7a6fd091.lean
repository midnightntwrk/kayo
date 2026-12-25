module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec

theorem ones_zero (k : Int) (x : CoreExpr) :
    __kayo_fn_ones_fuel 0 k x = .timeout := rfl

theorem ones_raw_succ (__k : Nat) (k : Int) (x : CoreExpr) :
    runFuel kayo_ones_step (__k + 1) (.call_ones k x) =
      tagOutcome kayo_onesOut.ret_ones (KayoProg.run (__kayo_body_ones k x) (runFuel kayo_ones_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ones k x) (runFuel kayo_ones_step __k) kayo_onesOut.ret_ones

theorem ones_succ (__k : Nat) (k : Int) (x : CoreExpr) :
    __kayo_fn_ones_fuel (__k + 1) k x = KayoProg.run (__kayo_body_ones k x) (runFuel kayo_ones_step __k) := by
  unfold __kayo_fn_ones_fuel
  rw [ones_raw_succ]
  cases KayoProg.run (__kayo_body_ones k x) (runFuel kayo_ones_step __k) <;> rfl

theorem ones_dispatch (__k : Nat) (k : Int) (x : CoreExpr) :
    runFuel kayo_ones_step __k (.call_ones k x) = tagOutcome kayo_onesOut.ret_ones (__kayo_fn_ones_fuel __k k x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ones_raw_succ, ones_succ]

theorem ones_return_tag (__k : Nat) (k : Int) (x : CoreExpr) (__out : kayo_onesOut)
    (__h : runFuel kayo_ones_step __k (.call_ones k x) = .ok __out) :
    ∃ __v : CoreExpr, __out = .ret_ones __v ∧ __kayo_fn_ones_fuel __k k x = .ok __v := by
  rw [ones_dispatch] at __h
  cases __r : __kayo_fn_ones_fuel __k k x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ones_request_eval {ε : Type} (__k : Nat) (k : Int) (x : CoreExpr) :
    KayoProg.eval (__kayo_req_ones (ε := ε) k x) (runFuel kayo_ones_step __k) =
      match __kayo_fn_ones_fuel __k k x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ones KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ones_dispatch]
  cases __kayo_fn_ones_fuel __k k x <;> rfl

theorem ones_request_run (__k : Nat) (k : Int) (x : CoreExpr) :
    KayoProg.run (__kayo_req_ones (ε := Empty) k x) (runFuel kayo_ones_step __k) = __kayo_fn_ones_fuel __k k x := by
  unfold KayoProg.run
  rw [ones_request_eval]
  cases __kayo_fn_ones_fuel __k k x <;> rfl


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
    ∃ __v : CoreTy, __out = .ret_expr_ty __v ∧ __kayo_fn_expr_ty_fuel __k t ctx = .ok __v := by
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

theorem lv2_ty_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_lv2_ty_step (__k + 1) (.call_lv2_ty t) =
      tagOutcome kayo_lv2_tyOut.ret_lv2_ty (KayoProg.run (__kayo_body_lv2_ty t) (runFuel kayo_lv2_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lv2_ty t) (runFuel kayo_lv2_ty_step __k) kayo_lv2_tyOut.ret_lv2_ty

theorem lv2_ty_succ (__k : Nat) (t : KType) :
    __kayo_fn_lv2_ty_fuel (__k + 1) t = KayoProg.run (__kayo_body_lv2_ty t) (runFuel kayo_lv2_ty_step __k) := by
  unfold __kayo_fn_lv2_ty_fuel
  rw [lv2_ty_raw_succ]
  cases KayoProg.run (__kayo_body_lv2_ty t) (runFuel kayo_lv2_ty_step __k) <;> rfl

theorem lv2_ty_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_lv2_ty_step __k (.call_lv2_ty t) = tagOutcome kayo_lv2_tyOut.ret_lv2_ty (__kayo_fn_lv2_ty_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lv2_ty_raw_succ, lv2_ty_succ]

theorem lv2_ty_return_tag (__k : Nat) (t : KType) (__out : kayo_lv2_tyOut)
    (__h : runFuel kayo_lv2_ty_step __k (.call_lv2_ty t) = .ok __out) :
    ∃ __v : String, __out = .ret_lv2_ty __v ∧ __kayo_fn_lv2_ty_fuel __k t = .ok __v := by
  rw [lv2_ty_dispatch] at __h
  cases __r : __kayo_fn_lv2_ty_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lv2_ty_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_lv2_ty (ε := ε) t) (runFuel kayo_lv2_ty_step __k) =
      match __kayo_fn_lv2_ty_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lv2_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lv2_ty_dispatch]
  cases __kayo_fn_lv2_ty_fuel __k t <;> rfl

theorem lv2_ty_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_lv2_ty (ε := Empty) t) (runFuel kayo_lv2_ty_step __k) = __kayo_fn_lv2_ty_fuel __k t := by
  unfold KayoProg.run
  rw [lv2_ty_request_eval]
  cases __kayo_fn_lv2_ty_fuel __k t <;> rfl


theorem lower_tests_zero (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel 0 ts base = .timeout := rfl

theorem lower_tests_raw_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step (__k + 1) (.call_lower_tests ts base) =
      tagOutcome kayo_lower_testsOut.ret_lower_tests (KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) kayo_lower_testsOut.ret_lower_tests

theorem lower_tests_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel (__k + 1) ts base = KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) := by
  unfold __kayo_fn_lower_tests_fuel
  rw [lower_tests_raw_succ]
  cases KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) <;> rfl

theorem lower_tests_dispatch (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = tagOutcome kayo_lower_testsOut.ret_lower_tests (__kayo_fn_lower_tests_fuel __k ts base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_tests_raw_succ, lower_tests_succ]

theorem lower_tests_return_tag (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) (__out : kayo_lower_testsOut)
    (__h : runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = .ok __out) :
    ∃ __v : (Except String (List CoreTest)), __out = .ret_lower_tests __v ∧ __kayo_fn_lower_tests_fuel __k ts base = .ok __v := by
  rw [lower_tests_dispatch] at __h
  cases __r : __kayo_fn_lower_tests_fuel __k ts base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_tests_request_eval {ε : Type} (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_tests (ε := ε) ts base) (runFuel kayo_lower_tests_step __k) =
      match __kayo_fn_lower_tests_fuel __k ts base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_tests KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_tests_dispatch]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl

theorem lower_tests_request_run (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_tests (ε := Empty) ts base) (runFuel kayo_lower_tests_step __k) = __kayo_fn_lower_tests_fuel __k ts base := by
  unfold KayoProg.run
  rw [lower_tests_request_eval]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl


theorem lower_fn_decl_zero (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel 0 f base = .timeout := rfl

theorem lower_fn_decl_raw_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step (__k + 1) (.call_lower_fn_decl f base) =
      tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) kayo_lower_fn_declOut.ret_lower_fn_decl

theorem lower_fn_decl_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel (__k + 1) f base = KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) := by
  unfold __kayo_fn_lower_fn_decl_fuel
  rw [lower_fn_decl_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) <;> rfl

theorem lower_fn_decl_dispatch (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (__kayo_fn_lower_fn_decl_fuel __k f base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_decl_raw_succ, lower_fn_decl_succ]

theorem lower_fn_decl_return_tag (__k : Nat) (f : KFnDecl) (base : LowerCtx) (__out : kayo_lower_fn_declOut)
    (__h : runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = .ok __out) :
    ∃ __v : (Except String CoreFn), __out = .ret_lower_fn_decl __v ∧ __kayo_fn_lower_fn_decl_fuel __k f base = .ok __v := by
  rw [lower_fn_decl_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_decl_fuel __k f base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_decl_request_eval {ε : Type} (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_decl (ε := ε) f base) (runFuel kayo_lower_fn_decl_step __k) =
      match __kayo_fn_lower_fn_decl_fuel __k f base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_decl KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_decl_dispatch]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl

theorem lower_fn_decl_request_run (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_decl (ε := Empty) f base) (runFuel kayo_lower_fn_decl_step __k) = __kayo_fn_lower_fn_decl_fuel __k f base := by
  unfold KayoProg.run
  rw [lower_fn_decl_request_eval]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl


end KayoSpec
