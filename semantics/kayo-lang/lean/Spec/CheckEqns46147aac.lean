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

theorem v2_nat_unknown_zero (t : KType) :
    __kayo_fn_v2_nat_unknown_fuel 0 t = .timeout := rfl

theorem v2_nat_unknown_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_unknown_step (__k + 1) (.call_v2_nat_unknown t) =
      tagOutcome kayo_v2_nat_unknownOut.ret_v2_nat_unknown (KayoProg.run (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k) kayo_v2_nat_unknownOut.ret_v2_nat_unknown

theorem v2_nat_unknown_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_unknown_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k) := by
  unfold __kayo_fn_v2_nat_unknown_fuel
  rw [v2_nat_unknown_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k) <;> rfl

theorem v2_nat_unknown_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_unknown_step __k (.call_v2_nat_unknown t) = tagOutcome kayo_v2_nat_unknownOut.ret_v2_nat_unknown (__kayo_fn_v2_nat_unknown_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_unknown_raw_succ, v2_nat_unknown_succ]

theorem v2_nat_unknown_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_unknownOut)
    (__h : runFuel kayo_v2_nat_unknown_step __k (.call_v2_nat_unknown t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_nat_unknown __v ∧ __kayo_fn_v2_nat_unknown_fuel __k t = .ok __v := by
  rw [v2_nat_unknown_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_unknown_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_unknown_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_unknown (ε := ε) t) (runFuel kayo_v2_nat_unknown_step __k) =
      match __kayo_fn_v2_nat_unknown_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_unknown KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_unknown_dispatch]
  cases __kayo_fn_v2_nat_unknown_fuel __k t <;> rfl

theorem v2_nat_unknown_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_unknown (ε := Empty) t) (runFuel kayo_v2_nat_unknown_step __k) = __kayo_fn_v2_nat_unknown_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_unknown_request_eval]
  cases __kayo_fn_v2_nat_unknown_fuel __k t <;> rfl


theorem nat_normal_form_zero (t : KType) :
    __kayo_fn_nat_normal_form_fuel 0 t = .timeout := rfl

theorem nat_normal_form_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_nat_normal_form_step (__k + 1) (.call_nat_normal_form t) =
      tagOutcome kayo_nat_normal_formOut.ret_nat_normal_form (KayoProg.run (__kayo_body_nat_normal_form t) (runFuel kayo_nat_normal_form_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_nat_normal_form t) (runFuel kayo_nat_normal_form_step __k) kayo_nat_normal_formOut.ret_nat_normal_form

theorem nat_normal_form_succ (__k : Nat) (t : KType) :
    __kayo_fn_nat_normal_form_fuel (__k + 1) t = KayoProg.run (__kayo_body_nat_normal_form t) (runFuel kayo_nat_normal_form_step __k) := by
  unfold __kayo_fn_nat_normal_form_fuel
  rw [nat_normal_form_raw_succ]
  cases KayoProg.run (__kayo_body_nat_normal_form t) (runFuel kayo_nat_normal_form_step __k) <;> rfl

theorem nat_normal_form_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_nat_normal_form_step __k (.call_nat_normal_form t) = tagOutcome kayo_nat_normal_formOut.ret_nat_normal_form (__kayo_fn_nat_normal_form_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [nat_normal_form_raw_succ, nat_normal_form_succ]

theorem nat_normal_form_return_tag (__k : Nat) (t : KType) (__out : kayo_nat_normal_formOut)
    (__h : runFuel kayo_nat_normal_form_step __k (.call_nat_normal_form t) = .ok __out) :
    ∃ __v : KType, __out = .ret_nat_normal_form __v ∧ __kayo_fn_nat_normal_form_fuel __k t = .ok __v := by
  rw [nat_normal_form_dispatch] at __h
  cases __r : __kayo_fn_nat_normal_form_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem nat_normal_form_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_nat_normal_form (ε := ε) t) (runFuel kayo_nat_normal_form_step __k) =
      match __kayo_fn_nat_normal_form_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_nat_normal_form KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, nat_normal_form_dispatch]
  cases __kayo_fn_nat_normal_form_fuel __k t <;> rfl

theorem nat_normal_form_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_nat_normal_form (ε := Empty) t) (runFuel kayo_nat_normal_form_step __k) = __kayo_fn_nat_normal_form_fuel __k t := by
  unfold KayoProg.run
  rw [nat_normal_form_request_eval]
  cases __kayo_fn_nat_normal_form_fuel __k t <;> rfl


theorem try_ok_block_zero (b : KBlock) (t : Bool) :
    __kayo_fn_try_ok_block_fuel 0 b t = .timeout := rfl

theorem try_ok_block_raw_succ (__k : Nat) (b : KBlock) (t : Bool) :
    runFuel kayo_try_ok_block_step (__k + 1) (.call_try_ok_block b t) =
      tagOutcome kayo_try_ok_blockOut.ret_try_ok_block (KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) kayo_try_ok_blockOut.ret_try_ok_block

theorem try_ok_block_succ (__k : Nat) (b : KBlock) (t : Bool) :
    __kayo_fn_try_ok_block_fuel (__k + 1) b t = KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) := by
  unfold __kayo_fn_try_ok_block_fuel
  rw [try_ok_block_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) <;> rfl

theorem try_ok_block_dispatch (__k : Nat) (b : KBlock) (t : Bool) :
    runFuel kayo_try_ok_block_step __k (.call_try_ok_block b t) = tagOutcome kayo_try_ok_blockOut.ret_try_ok_block (__kayo_fn_try_ok_block_fuel __k b t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_block_raw_succ, try_ok_block_succ]

theorem try_ok_block_return_tag (__k : Nat) (b : KBlock) (t : Bool) (__out : kayo_try_ok_blockOut)
    (__h : runFuel kayo_try_ok_block_step __k (.call_try_ok_block b t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_block __v ∧ __kayo_fn_try_ok_block_fuel __k b t = .ok __v := by
  rw [try_ok_block_dispatch] at __h
  cases __r : __kayo_fn_try_ok_block_fuel __k b t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_block (ε := ε) b t) (runFuel kayo_try_ok_block_step __k) =
      match __kayo_fn_try_ok_block_fuel __k b t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_block_dispatch]
  cases __kayo_fn_try_ok_block_fuel __k b t <;> rfl

theorem try_ok_block_request_run (__k : Nat) (b : KBlock) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_block (ε := Empty) b t) (runFuel kayo_try_ok_block_step __k) = __kayo_fn_try_ok_block_fuel __k b t := by
  unfold KayoProg.run
  rw [try_ok_block_request_eval]
  cases __kayo_fn_try_ok_block_fuel __k b t <;> rfl


theorem unify_type_zero (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_type_fuel 0 formal actual inferred bounds = .timeout := rfl

theorem unify_type_raw_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_type formal actual inferred bounds) =
      tagOutcome kayo_unify_typeOut.ret_unify_type (KayoProg.run (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_type

theorem unify_type_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_type_fuel (__k + 1) formal actual inferred bounds = KayoProg.run (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_type_fuel
  rw [unify_type_raw_succ]
  cases KayoProg.run (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_type_dispatch (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred bounds) = tagOutcome kayo_unify_typeOut.ret_unify_type (__kayo_fn_unify_type_fuel __k formal actual inferred bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_type_raw_succ, unify_type_succ]

theorem unify_type_return_tag (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred bounds) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_type __v ∧ __kayo_fn_unify_type_fuel __k formal actual inferred bounds = .ok __v := by
  rw [unify_type_dispatch] at __h
  cases __r : __kayo_fn_unify_type_fuel __k formal actual inferred bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_type_request_eval {ε : Type} (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_unify_type (ε := ε) formal actual inferred bounds) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_type_fuel __k formal actual inferred bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_type_dispatch]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred bounds <;> rfl

theorem unify_type_request_run (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_unify_type (ε := Empty) formal actual inferred bounds) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_type_fuel __k formal actual inferred bounds := by
  unfold KayoProg.run
  rw [unify_type_request_eval]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred bounds <;> rfl


theorem unify_types_zero (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_types_fuel 0 xs ys inferred bounds = .timeout := rfl

theorem unify_types_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_types xs ys inferred bounds) =
      tagOutcome kayo_unify_typeOut.ret_unify_types (KayoProg.run (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_types

theorem unify_types_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_types_fuel (__k + 1) xs ys inferred bounds = KayoProg.run (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_types_fuel
  rw [unify_types_raw_succ]
  cases KayoProg.run (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_types_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred bounds) = tagOutcome kayo_unify_typeOut.ret_unify_types (__kayo_fn_unify_types_fuel __k xs ys inferred bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_types_raw_succ, unify_types_succ]

theorem unify_types_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred bounds) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_types __v ∧ __kayo_fn_unify_types_fuel __k xs ys inferred bounds = .ok __v := by
  rw [unify_types_dispatch] at __h
  cases __r : __kayo_fn_unify_types_fuel __k xs ys inferred bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_types_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_unify_types (ε := ε) xs ys inferred bounds) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_types_fuel __k xs ys inferred bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_types_dispatch]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred bounds <;> rfl

theorem unify_types_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_unify_types (ε := Empty) xs ys inferred bounds) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_types_fuel __k xs ys inferred bounds := by
  unfold KayoProg.run
  rw [unify_types_request_eval]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred bounds <;> rfl


end KayoSpec
