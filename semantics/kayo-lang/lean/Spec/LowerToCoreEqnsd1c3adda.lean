module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_bind_pat_zero (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_pat_fuel 0 p ty locals st = .timeout := rfl

theorem hm_bind_pat_raw_succ (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_pat_step (__k + 1) (.call_hm_bind_pat p ty locals st) =
      tagOutcome kayo_hm_bind_patOut.ret_hm_bind_pat (KayoProg.run (__kayo_body_hm_bind_pat p ty locals st) (runFuel kayo_hm_bind_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_bind_pat p ty locals st) (runFuel kayo_hm_bind_pat_step __k) kayo_hm_bind_patOut.ret_hm_bind_pat

theorem hm_bind_pat_succ (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_pat_fuel (__k + 1) p ty locals st = KayoProg.run (__kayo_body_hm_bind_pat p ty locals st) (runFuel kayo_hm_bind_pat_step __k) := by
  unfold __kayo_fn_hm_bind_pat_fuel
  rw [hm_bind_pat_raw_succ]
  cases KayoProg.run (__kayo_body_hm_bind_pat p ty locals st) (runFuel kayo_hm_bind_pat_step __k) <;> rfl

theorem hm_bind_pat_dispatch (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_pat_step __k (.call_hm_bind_pat p ty locals st) = tagOutcome kayo_hm_bind_patOut.ret_hm_bind_pat (__kayo_fn_hm_bind_pat_fuel __k p ty locals st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_bind_pat_raw_succ, hm_bind_pat_succ]

theorem hm_bind_pat_return_tag (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_bind_patOut)
    (__h : runFuel kayo_hm_bind_pat_step __k (.call_hm_bind_pat p ty locals st) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × HmState), __out = .ret_hm_bind_pat __v ∧ __kayo_fn_hm_bind_pat_fuel __k p ty locals st = .ok __v := by
  rw [hm_bind_pat_dispatch] at __h
  cases __r : __kayo_fn_hm_bind_pat_fuel __k p ty locals st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_bind_pat_request_eval {ε : Type} (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_bind_pat (ε := ε) p ty locals st) (runFuel kayo_hm_bind_pat_step __k) =
      match __kayo_fn_hm_bind_pat_fuel __k p ty locals st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_bind_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_bind_pat_dispatch]
  cases __kayo_fn_hm_bind_pat_fuel __k p ty locals st <;> rfl

theorem hm_bind_pat_request_run (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_bind_pat (ε := Empty) p ty locals st) (runFuel kayo_hm_bind_pat_step __k) = __kayo_fn_hm_bind_pat_fuel __k p ty locals st := by
  unfold KayoProg.run
  rw [hm_bind_pat_request_eval]
  cases __kayo_fn_hm_bind_pat_fuel __k p ty locals st <;> rfl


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


theorem hm_zip_params_zero (tps : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_hm_zip_params_fuel 0 tps args acc = .timeout := rfl

theorem hm_zip_params_raw_succ (__k : Nat) (tps : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_hm_zip_params_step (__k + 1) (.call_hm_zip_params tps args acc) =
      tagOutcome kayo_hm_zip_paramsOut.ret_hm_zip_params (KayoProg.run (__kayo_body_hm_zip_params tps args acc) (runFuel kayo_hm_zip_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_zip_params tps args acc) (runFuel kayo_hm_zip_params_step __k) kayo_hm_zip_paramsOut.ret_hm_zip_params

theorem hm_zip_params_succ (__k : Nat) (tps : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_hm_zip_params_fuel (__k + 1) tps args acc = KayoProg.run (__kayo_body_hm_zip_params tps args acc) (runFuel kayo_hm_zip_params_step __k) := by
  unfold __kayo_fn_hm_zip_params_fuel
  rw [hm_zip_params_raw_succ]
  cases KayoProg.run (__kayo_body_hm_zip_params tps args acc) (runFuel kayo_hm_zip_params_step __k) <;> rfl

theorem hm_zip_params_dispatch (__k : Nat) (tps : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_hm_zip_params_step __k (.call_hm_zip_params tps args acc) = tagOutcome kayo_hm_zip_paramsOut.ret_hm_zip_params (__kayo_fn_hm_zip_params_fuel __k tps args acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_zip_params_raw_succ, hm_zip_params_succ]

theorem hm_zip_params_return_tag (__k : Nat) (tps : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) (__out : kayo_hm_zip_paramsOut)
    (__h : runFuel kayo_hm_zip_params_step __k (.call_hm_zip_params tps args acc) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_hm_zip_params __v ∧ __kayo_fn_hm_zip_params_fuel __k tps args acc = .ok __v := by
  rw [hm_zip_params_dispatch] at __h
  cases __r : __kayo_fn_hm_zip_params_fuel __k tps args acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_zip_params_request_eval {ε : Type} (__k : Nat) (tps : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_zip_params (ε := ε) tps args acc) (runFuel kayo_hm_zip_params_step __k) =
      match __kayo_fn_hm_zip_params_fuel __k tps args acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_zip_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_zip_params_dispatch]
  cases __kayo_fn_hm_zip_params_fuel __k tps args acc <;> rfl

theorem hm_zip_params_request_run (__k : Nat) (tps : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_zip_params (ε := Empty) tps args acc) (runFuel kayo_hm_zip_params_step __k) = __kayo_fn_hm_zip_params_fuel __k tps args acc := by
  unfold KayoProg.run
  rw [hm_zip_params_request_eval]
  cases __kayo_fn_hm_zip_params_fuel __k tps args acc <;> rfl


end KayoSpec
