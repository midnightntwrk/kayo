module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem least_nats_m5check_zero (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_m5check_fuel 0 ps args = .timeout := rfl

theorem least_nats_m5check_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_m5check_step (__k + 1) (.call_least_nats_m5check ps args) =
      tagOutcome kayo_least_nats_m5checkOut.ret_least_nats_m5check (KayoProg.run (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k) kayo_least_nats_m5checkOut.ret_least_nats_m5check

theorem least_nats_m5check_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_m5check_fuel (__k + 1) ps args = KayoProg.run (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k) := by
  unfold __kayo_fn_least_nats_m5check_fuel
  rw [least_nats_m5check_raw_succ]
  cases KayoProg.run (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k) <;> rfl

theorem least_nats_m5check_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_m5check_step __k (.call_least_nats_m5check ps args) = tagOutcome kayo_least_nats_m5checkOut.ret_least_nats_m5check (__kayo_fn_least_nats_m5check_fuel __k ps args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [least_nats_m5check_raw_succ, least_nats_m5check_succ]

theorem least_nats_m5check_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (__out : kayo_least_nats_m5checkOut)
    (__h : runFuel kayo_least_nats_m5check_step __k (.call_least_nats_m5check ps args) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_least_nats_m5check __v ∧ __kayo_fn_least_nats_m5check_fuel __k ps args = .ok __v := by
  rw [least_nats_m5check_dispatch] at __h
  cases __r : __kayo_fn_least_nats_m5check_fuel __k ps args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem least_nats_m5check_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.eval (__kayo_req_least_nats_m5check (ε := ε) ps args) (runFuel kayo_least_nats_m5check_step __k) =
      match __kayo_fn_least_nats_m5check_fuel __k ps args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_least_nats_m5check KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, least_nats_m5check_dispatch]
  cases __kayo_fn_least_nats_m5check_fuel __k ps args <;> rfl

theorem least_nats_m5check_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.run (__kayo_req_least_nats_m5check (ε := Empty) ps args) (runFuel kayo_least_nats_m5check_step __k) = __kayo_fn_least_nats_m5check_fuel __k ps args := by
  unfold KayoProg.run
  rw [least_nats_m5check_request_eval]
  cases __kayo_fn_least_nats_m5check_fuel __k ps args <;> rfl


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


end KayoSpec
