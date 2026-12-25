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
    ∃ __v : (Except String CoreFn), __out = .ret_lower_fn_parts __v ∧ __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base = .ok __v := by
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


theorem render_field_pat_zero (f : FieldPat) :
    __kayo_fn_render_field_pat_fuel 0 f = .timeout := rfl

theorem render_field_pat_raw_succ (__k : Nat) (f : FieldPat) :
    runFuel kayo_render_field_pat_step (__k + 1) (.call_render_field_pat f) =
      tagOutcome kayo_render_field_patOut.ret_render_field_pat (KayoProg.run (__kayo_body_render_field_pat f) (runFuel kayo_render_field_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_field_pat f) (runFuel kayo_render_field_pat_step __k) kayo_render_field_patOut.ret_render_field_pat

theorem render_field_pat_succ (__k : Nat) (f : FieldPat) :
    __kayo_fn_render_field_pat_fuel (__k + 1) f = KayoProg.run (__kayo_body_render_field_pat f) (runFuel kayo_render_field_pat_step __k) := by
  unfold __kayo_fn_render_field_pat_fuel
  rw [render_field_pat_raw_succ]
  cases KayoProg.run (__kayo_body_render_field_pat f) (runFuel kayo_render_field_pat_step __k) <;> rfl

theorem render_field_pat_dispatch (__k : Nat) (f : FieldPat) :
    runFuel kayo_render_field_pat_step __k (.call_render_field_pat f) = tagOutcome kayo_render_field_patOut.ret_render_field_pat (__kayo_fn_render_field_pat_fuel __k f) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_field_pat_raw_succ, render_field_pat_succ]

theorem render_field_pat_return_tag (__k : Nat) (f : FieldPat) (__out : kayo_render_field_patOut)
    (__h : runFuel kayo_render_field_pat_step __k (.call_render_field_pat f) = .ok __out) :
    ∃ __v : String, __out = .ret_render_field_pat __v ∧ __kayo_fn_render_field_pat_fuel __k f = .ok __v := by
  rw [render_field_pat_dispatch] at __h
  cases __r : __kayo_fn_render_field_pat_fuel __k f <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_field_pat_request_eval {ε : Type} (__k : Nat) (f : FieldPat) :
    KayoProg.eval (__kayo_req_render_field_pat (ε := ε) f) (runFuel kayo_render_field_pat_step __k) =
      match __kayo_fn_render_field_pat_fuel __k f with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_field_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_field_pat_dispatch]
  cases __kayo_fn_render_field_pat_fuel __k f <;> rfl

theorem render_field_pat_request_run (__k : Nat) (f : FieldPat) :
    KayoProg.run (__kayo_req_render_field_pat (ε := Empty) f) (runFuel kayo_render_field_pat_step __k) = __kayo_fn_render_field_pat_fuel __k f := by
  unfold KayoProg.run
  rw [render_field_pat_request_eval]
  cases __kayo_fn_render_field_pat_fuel __k f <;> rfl


theorem render_pat_zero (p : CorePat) :
    __kayo_fn_render_pat_fuel 0 p = .timeout := rfl

theorem render_pat_raw_succ (__k : Nat) (p : CorePat) :
    runFuel kayo_render_field_pat_step (__k + 1) (.call_render_pat p) =
      tagOutcome kayo_render_field_patOut.ret_render_pat (KayoProg.run (__kayo_body_render_pat p) (runFuel kayo_render_field_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_pat p) (runFuel kayo_render_field_pat_step __k) kayo_render_field_patOut.ret_render_pat

theorem render_pat_succ (__k : Nat) (p : CorePat) :
    __kayo_fn_render_pat_fuel (__k + 1) p = KayoProg.run (__kayo_body_render_pat p) (runFuel kayo_render_field_pat_step __k) := by
  unfold __kayo_fn_render_pat_fuel
  rw [render_pat_raw_succ]
  cases KayoProg.run (__kayo_body_render_pat p) (runFuel kayo_render_field_pat_step __k) <;> rfl

theorem render_pat_dispatch (__k : Nat) (p : CorePat) :
    runFuel kayo_render_field_pat_step __k (.call_render_pat p) = tagOutcome kayo_render_field_patOut.ret_render_pat (__kayo_fn_render_pat_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_pat_raw_succ, render_pat_succ]

theorem render_pat_return_tag (__k : Nat) (p : CorePat) (__out : kayo_render_field_patOut)
    (__h : runFuel kayo_render_field_pat_step __k (.call_render_pat p) = .ok __out) :
    ∃ __v : String, __out = .ret_render_pat __v ∧ __kayo_fn_render_pat_fuel __k p = .ok __v := by
  rw [render_pat_dispatch] at __h
  cases __r : __kayo_fn_render_pat_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_pat_request_eval {ε : Type} (__k : Nat) (p : CorePat) :
    KayoProg.eval (__kayo_req_render_pat (ε := ε) p) (runFuel kayo_render_field_pat_step __k) =
      match __kayo_fn_render_pat_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_pat_dispatch]
  cases __kayo_fn_render_pat_fuel __k p <;> rfl

theorem render_pat_request_run (__k : Nat) (p : CorePat) :
    KayoProg.run (__kayo_req_render_pat (ε := Empty) p) (runFuel kayo_render_field_pat_step __k) = __kayo_fn_render_pat_fuel __k p := by
  unfold KayoProg.run
  rw [render_pat_request_eval]
  cases __kayo_fn_render_pat_fuel __k p <;> rfl


end KayoSpec
