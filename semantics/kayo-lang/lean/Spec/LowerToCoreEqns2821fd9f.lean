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

theorem variant_sig_zero (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    __kayo_fn_variant_sig_fuel 0 vd nats = .timeout := rfl

theorem variant_sig_raw_succ (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    runFuel kayo_variant_sig_step (__k + 1) (.call_variant_sig vd nats) =
      tagOutcome kayo_variant_sigOut.ret_variant_sig (KayoProg.run (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k) kayo_variant_sigOut.ret_variant_sig

theorem variant_sig_succ (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    __kayo_fn_variant_sig_fuel (__k + 1) vd nats = KayoProg.run (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k) := by
  unfold __kayo_fn_variant_sig_fuel
  rw [variant_sig_raw_succ]
  cases KayoProg.run (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k) <;> rfl

theorem variant_sig_dispatch (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    runFuel kayo_variant_sig_step __k (.call_variant_sig vd nats) = tagOutcome kayo_variant_sigOut.ret_variant_sig (__kayo_fn_variant_sig_fuel __k vd nats) := by
  cases __k with
  | zero => rfl
  | succ k => rw [variant_sig_raw_succ, variant_sig_succ]

theorem variant_sig_return_tag (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) (__out : kayo_variant_sigOut)
    (__h : runFuel kayo_variant_sig_step __k (.call_variant_sig vd nats) = .ok __out) :
    ∃ __v : Variant, __out = .ret_variant_sig __v ∧ __kayo_fn_variant_sig_fuel __k vd nats = .ok __v := by
  rw [variant_sig_dispatch] at __h
  cases __r : __kayo_fn_variant_sig_fuel __k vd nats <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem variant_sig_request_eval {ε : Type} (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_variant_sig (ε := ε) vd nats) (runFuel kayo_variant_sig_step __k) =
      match __kayo_fn_variant_sig_fuel __k vd nats with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_variant_sig KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, variant_sig_dispatch]
  cases __kayo_fn_variant_sig_fuel __k vd nats <;> rfl

theorem variant_sig_request_run (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_variant_sig (ε := Empty) vd nats) (runFuel kayo_variant_sig_step __k) = __kayo_fn_variant_sig_fuel __k vd nats := by
  unfold KayoProg.run
  rw [variant_sig_request_eval]
  cases __kayo_fn_variant_sig_fuel __k vd nats <;> rfl


theorem lower_pattern_zero (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel 0 p ty ctx = .timeout := rfl

theorem lower_pattern_raw_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step (__k + 1) (.call_lower_pattern p ty ctx) =
      tagOutcome kayo_lower_patternOut.ret_lower_pattern (KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) kayo_lower_patternOut.ret_lower_pattern

theorem lower_pattern_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel (__k + 1) p ty ctx = KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) := by
  unfold __kayo_fn_lower_pattern_fuel
  rw [lower_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) <;> rfl

theorem lower_pattern_dispatch (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = tagOutcome kayo_lower_patternOut.ret_lower_pattern (__kayo_fn_lower_pattern_fuel __k p ty ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pattern_raw_succ, lower_pattern_succ]

theorem lower_pattern_return_tag (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) (__out : kayo_lower_patternOut)
    (__h : runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = .ok __out) :
    ∃ __v : (Except String (CorePat × LowerCtx)), __out = .ret_lower_pattern __v ∧ __kayo_fn_lower_pattern_fuel __k p ty ctx = .ok __v := by
  rw [lower_pattern_dispatch] at __h
  cases __r : __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_pattern (ε := ε) p ty ctx) (runFuel kayo_lower_pattern_step __k) =
      match __kayo_fn_lower_pattern_fuel __k p ty ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pattern_dispatch]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl

theorem lower_pattern_request_run (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_pattern (ε := Empty) p ty ctx) (runFuel kayo_lower_pattern_step __k) = __kayo_fn_lower_pattern_fuel __k p ty ctx := by
  unfold KayoProg.run
  rw [lower_pattern_request_eval]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl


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


end KayoSpec
