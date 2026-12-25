module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_occurs_zero (v : String) (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_occurs_fuel 0 v t subst = .timeout := rfl

theorem hm_occurs_raw_succ (__k : Nat) (v : String) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_occurs_step (__k + 1) (.call_hm_occurs v t subst) =
      tagOutcome kayo_hm_occursOut.ret_hm_occurs (KayoProg.run (__kayo_body_hm_occurs v t subst) (runFuel kayo_hm_occurs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_occurs v t subst) (runFuel kayo_hm_occurs_step __k) kayo_hm_occursOut.ret_hm_occurs

theorem hm_occurs_succ (__k : Nat) (v : String) (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_occurs_fuel (__k + 1) v t subst = KayoProg.run (__kayo_body_hm_occurs v t subst) (runFuel kayo_hm_occurs_step __k) := by
  unfold __kayo_fn_hm_occurs_fuel
  rw [hm_occurs_raw_succ]
  cases KayoProg.run (__kayo_body_hm_occurs v t subst) (runFuel kayo_hm_occurs_step __k) <;> rfl

theorem hm_occurs_dispatch (__k : Nat) (v : String) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_occurs_step __k (.call_hm_occurs v t subst) = tagOutcome kayo_hm_occursOut.ret_hm_occurs (__kayo_fn_hm_occurs_fuel __k v t subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_occurs_raw_succ, hm_occurs_succ]

theorem hm_occurs_return_tag (__k : Nat) (v : String) (t : KType) (subst : (KayoMap String KType)) (__out : kayo_hm_occursOut)
    (__h : runFuel kayo_hm_occurs_step __k (.call_hm_occurs v t subst) = .ok __out) :
    ∃ __v : Bool, __out = .ret_hm_occurs __v ∧ __kayo_fn_hm_occurs_fuel __k v t subst = .ok __v := by
  rw [hm_occurs_dispatch] at __h
  cases __r : __kayo_fn_hm_occurs_fuel __k v t subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_occurs_request_eval {ε : Type} (__k : Nat) (v : String) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_occurs (ε := ε) v t subst) (runFuel kayo_hm_occurs_step __k) =
      match __kayo_fn_hm_occurs_fuel __k v t subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_occurs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_occurs_dispatch]
  cases __kayo_fn_hm_occurs_fuel __k v t subst <;> rfl

theorem hm_occurs_request_run (__k : Nat) (v : String) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_occurs (ε := Empty) v t subst) (runFuel kayo_hm_occurs_step __k) = __kayo_fn_hm_occurs_fuel __k v t subst := by
  unfold KayoProg.run
  rw [hm_occurs_request_eval]
  cases __kayo_fn_hm_occurs_fuel __k v t subst <;> rfl


theorem hm_occurs_list_zero (v : String) (xs : (List KType)) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_occurs_list_fuel 0 v xs subst = .timeout := rfl

theorem hm_occurs_list_raw_succ (__k : Nat) (v : String) (xs : (List KType)) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_occurs_step (__k + 1) (.call_hm_occurs_list v xs subst) =
      tagOutcome kayo_hm_occursOut.ret_hm_occurs_list (KayoProg.run (__kayo_body_hm_occurs_list v xs subst) (runFuel kayo_hm_occurs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_occurs_list v xs subst) (runFuel kayo_hm_occurs_step __k) kayo_hm_occursOut.ret_hm_occurs_list

theorem hm_occurs_list_succ (__k : Nat) (v : String) (xs : (List KType)) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_occurs_list_fuel (__k + 1) v xs subst = KayoProg.run (__kayo_body_hm_occurs_list v xs subst) (runFuel kayo_hm_occurs_step __k) := by
  unfold __kayo_fn_hm_occurs_list_fuel
  rw [hm_occurs_list_raw_succ]
  cases KayoProg.run (__kayo_body_hm_occurs_list v xs subst) (runFuel kayo_hm_occurs_step __k) <;> rfl

theorem hm_occurs_list_dispatch (__k : Nat) (v : String) (xs : (List KType)) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_occurs_step __k (.call_hm_occurs_list v xs subst) = tagOutcome kayo_hm_occursOut.ret_hm_occurs_list (__kayo_fn_hm_occurs_list_fuel __k v xs subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_occurs_list_raw_succ, hm_occurs_list_succ]

theorem hm_occurs_list_return_tag (__k : Nat) (v : String) (xs : (List KType)) (subst : (KayoMap String KType)) (__out : kayo_hm_occursOut)
    (__h : runFuel kayo_hm_occurs_step __k (.call_hm_occurs_list v xs subst) = .ok __out) :
    ∃ __v : Bool, __out = .ret_hm_occurs_list __v ∧ __kayo_fn_hm_occurs_list_fuel __k v xs subst = .ok __v := by
  rw [hm_occurs_list_dispatch] at __h
  cases __r : __kayo_fn_hm_occurs_list_fuel __k v xs subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_occurs_list_request_eval {ε : Type} (__k : Nat) (v : String) (xs : (List KType)) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_occurs_list (ε := ε) v xs subst) (runFuel kayo_hm_occurs_step __k) =
      match __kayo_fn_hm_occurs_list_fuel __k v xs subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_occurs_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_occurs_list_dispatch]
  cases __kayo_fn_hm_occurs_list_fuel __k v xs subst <;> rfl

theorem hm_occurs_list_request_run (__k : Nat) (v : String) (xs : (List KType)) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_occurs_list (ε := Empty) v xs subst) (runFuel kayo_hm_occurs_step __k) = __kayo_fn_hm_occurs_list_fuel __k v xs subst := by
  unfold KayoProg.run
  rw [hm_occurs_list_request_eval]
  cases __kayo_fn_hm_occurs_list_fuel __k v xs subst <;> rfl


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


theorem hm_unify_zero (a : KType) (b : KType) (st : HmState) :
    __kayo_fn_hm_unify_fuel 0 a b st = .timeout := rfl

theorem hm_unify_raw_succ (__k : Nat) (a : KType) (b : KType) (st : HmState) :
    runFuel kayo_hm_unify_step (__k + 1) (.call_hm_unify a b st) =
      tagOutcome kayo_hm_unifyOut.ret_hm_unify (KayoProg.run (__kayo_body_hm_unify a b st) (runFuel kayo_hm_unify_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_unify a b st) (runFuel kayo_hm_unify_step __k) kayo_hm_unifyOut.ret_hm_unify

theorem hm_unify_succ (__k : Nat) (a : KType) (b : KType) (st : HmState) :
    __kayo_fn_hm_unify_fuel (__k + 1) a b st = KayoProg.run (__kayo_body_hm_unify a b st) (runFuel kayo_hm_unify_step __k) := by
  unfold __kayo_fn_hm_unify_fuel
  rw [hm_unify_raw_succ]
  cases KayoProg.run (__kayo_body_hm_unify a b st) (runFuel kayo_hm_unify_step __k) <;> rfl

theorem hm_unify_dispatch (__k : Nat) (a : KType) (b : KType) (st : HmState) :
    runFuel kayo_hm_unify_step __k (.call_hm_unify a b st) = tagOutcome kayo_hm_unifyOut.ret_hm_unify (__kayo_fn_hm_unify_fuel __k a b st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_unify_raw_succ, hm_unify_succ]

theorem hm_unify_return_tag (__k : Nat) (a : KType) (b : KType) (st : HmState) (__out : kayo_hm_unifyOut)
    (__h : runFuel kayo_hm_unify_step __k (.call_hm_unify a b st) = .ok __out) :
    ∃ __v : HmState, __out = .ret_hm_unify __v ∧ __kayo_fn_hm_unify_fuel __k a b st = .ok __v := by
  rw [hm_unify_dispatch] at __h
  cases __r : __kayo_fn_hm_unify_fuel __k a b st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_unify_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_unify (ε := ε) a b st) (runFuel kayo_hm_unify_step __k) =
      match __kayo_fn_hm_unify_fuel __k a b st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_unify KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_unify_dispatch]
  cases __kayo_fn_hm_unify_fuel __k a b st <;> rfl

theorem hm_unify_request_run (__k : Nat) (a : KType) (b : KType) (st : HmState) :
    KayoProg.run (__kayo_req_hm_unify (ε := Empty) a b st) (runFuel kayo_hm_unify_step __k) = __kayo_fn_hm_unify_fuel __k a b st := by
  unfold KayoProg.run
  rw [hm_unify_request_eval]
  cases __kayo_fn_hm_unify_fuel __k a b st <;> rfl


theorem hm_unify_list_zero (xs : (List KType)) (ys : (List KType)) (st : HmState) :
    __kayo_fn_hm_unify_list_fuel 0 xs ys st = .timeout := rfl

theorem hm_unify_list_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (st : HmState) :
    runFuel kayo_hm_unify_step (__k + 1) (.call_hm_unify_list xs ys st) =
      tagOutcome kayo_hm_unifyOut.ret_hm_unify_list (KayoProg.run (__kayo_body_hm_unify_list xs ys st) (runFuel kayo_hm_unify_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_unify_list xs ys st) (runFuel kayo_hm_unify_step __k) kayo_hm_unifyOut.ret_hm_unify_list

theorem hm_unify_list_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (st : HmState) :
    __kayo_fn_hm_unify_list_fuel (__k + 1) xs ys st = KayoProg.run (__kayo_body_hm_unify_list xs ys st) (runFuel kayo_hm_unify_step __k) := by
  unfold __kayo_fn_hm_unify_list_fuel
  rw [hm_unify_list_raw_succ]
  cases KayoProg.run (__kayo_body_hm_unify_list xs ys st) (runFuel kayo_hm_unify_step __k) <;> rfl

theorem hm_unify_list_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (st : HmState) :
    runFuel kayo_hm_unify_step __k (.call_hm_unify_list xs ys st) = tagOutcome kayo_hm_unifyOut.ret_hm_unify_list (__kayo_fn_hm_unify_list_fuel __k xs ys st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_unify_list_raw_succ, hm_unify_list_succ]

theorem hm_unify_list_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (st : HmState) (__out : kayo_hm_unifyOut)
    (__h : runFuel kayo_hm_unify_step __k (.call_hm_unify_list xs ys st) = .ok __out) :
    ∃ __v : HmState, __out = .ret_hm_unify_list __v ∧ __kayo_fn_hm_unify_list_fuel __k xs ys st = .ok __v := by
  rw [hm_unify_list_dispatch] at __h
  cases __r : __kayo_fn_hm_unify_list_fuel __k xs ys st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_unify_list_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_unify_list (ε := ε) xs ys st) (runFuel kayo_hm_unify_step __k) =
      match __kayo_fn_hm_unify_list_fuel __k xs ys st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_unify_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_unify_list_dispatch]
  cases __kayo_fn_hm_unify_list_fuel __k xs ys st <;> rfl

theorem hm_unify_list_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_unify_list (ε := Empty) xs ys st) (runFuel kayo_hm_unify_step __k) = __kayo_fn_hm_unify_list_fuel __k xs ys st := by
  unfold KayoProg.run
  rw [hm_unify_list_request_eval]
  cases __kayo_fn_hm_unify_list_fuel __k xs ys st <;> rfl


end KayoSpec
