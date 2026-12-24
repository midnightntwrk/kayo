module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem inst_typed_operands_zero (ts : (List KType)) (target : KExpr) :
    __kayo_fn_inst_typed_operands_fuel 0 ts target = .timeout := rfl

theorem inst_typed_operands_raw_succ (__k : Nat) (ts : (List KType)) (target : KExpr) :
    runFuel kayo_inst_typed_operands_step (__k + 1) (.call_inst_typed_operands ts target) =
      tagOutcome kayo_inst_typed_operandsOut.ret_inst_typed_operands (KayoProg.run (__kayo_body_inst_typed_operands ts target) (runFuel kayo_inst_typed_operands_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inst_typed_operands ts target) (runFuel kayo_inst_typed_operands_step __k) kayo_inst_typed_operandsOut.ret_inst_typed_operands

theorem inst_typed_operands_succ (__k : Nat) (ts : (List KType)) (target : KExpr) :
    __kayo_fn_inst_typed_operands_fuel (__k + 1) ts target = KayoProg.run (__kayo_body_inst_typed_operands ts target) (runFuel kayo_inst_typed_operands_step __k) := by
  unfold __kayo_fn_inst_typed_operands_fuel
  rw [inst_typed_operands_raw_succ]
  cases KayoProg.run (__kayo_body_inst_typed_operands ts target) (runFuel kayo_inst_typed_operands_step __k) <;> rfl

theorem inst_typed_operands_dispatch (__k : Nat) (ts : (List KType)) (target : KExpr) :
    runFuel kayo_inst_typed_operands_step __k (.call_inst_typed_operands ts target) = tagOutcome kayo_inst_typed_operandsOut.ret_inst_typed_operands (__kayo_fn_inst_typed_operands_fuel __k ts target) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inst_typed_operands_raw_succ, inst_typed_operands_succ]

theorem inst_typed_operands_return_tag (__k : Nat) (ts : (List KType)) (target : KExpr) (__out : kayo_inst_typed_operandsOut)
    (__h : runFuel kayo_inst_typed_operands_step __k (.call_inst_typed_operands ts target) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_inst_typed_operands __v ∧ __kayo_fn_inst_typed_operands_fuel __k ts target = .ok __v := by
  rw [inst_typed_operands_dispatch] at __h
  cases __r : __kayo_fn_inst_typed_operands_fuel __k ts target <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inst_typed_operands_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (target : KExpr) :
    KayoProg.eval (__kayo_req_inst_typed_operands (ε := ε) ts target) (runFuel kayo_inst_typed_operands_step __k) =
      match __kayo_fn_inst_typed_operands_fuel __k ts target with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inst_typed_operands KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inst_typed_operands_dispatch]
  cases __kayo_fn_inst_typed_operands_fuel __k ts target <;> rfl

theorem inst_typed_operands_request_run (__k : Nat) (ts : (List KType)) (target : KExpr) :
    KayoProg.run (__kayo_req_inst_typed_operands (ε := Empty) ts target) (runFuel kayo_inst_typed_operands_step __k) = __kayo_fn_inst_typed_operands_fuel __k ts target := by
  unfold KayoProg.run
  rw [inst_typed_operands_request_eval]
  cases __kayo_fn_inst_typed_operands_fuel __k ts target <;> rfl


theorem bind_fn_params_zero (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) :
    __kayo_fn_bind_fn_params_fuel 0 ps args acc = .timeout := rfl

theorem bind_fn_params_raw_succ (__k : Nat) (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) :
    runFuel kayo_bind_fn_params_step (__k + 1) (.call_bind_fn_params ps args acc) =
      tagOutcome kayo_bind_fn_paramsOut.ret_bind_fn_params (KayoProg.run (__kayo_body_bind_fn_params ps args acc) (runFuel kayo_bind_fn_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_fn_params ps args acc) (runFuel kayo_bind_fn_params_step __k) kayo_bind_fn_paramsOut.ret_bind_fn_params

theorem bind_fn_params_succ (__k : Nat) (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) :
    __kayo_fn_bind_fn_params_fuel (__k + 1) ps args acc = KayoProg.run (__kayo_body_bind_fn_params ps args acc) (runFuel kayo_bind_fn_params_step __k) := by
  unfold __kayo_fn_bind_fn_params_fuel
  rw [bind_fn_params_raw_succ]
  cases KayoProg.run (__kayo_body_bind_fn_params ps args acc) (runFuel kayo_bind_fn_params_step __k) <;> rfl

theorem bind_fn_params_dispatch (__k : Nat) (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) :
    runFuel kayo_bind_fn_params_step __k (.call_bind_fn_params ps args acc) = tagOutcome kayo_bind_fn_paramsOut.ret_bind_fn_params (__kayo_fn_bind_fn_params_fuel __k ps args acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_fn_params_raw_succ, bind_fn_params_succ]

theorem bind_fn_params_return_tag (__k : Nat) (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) (__out : kayo_bind_fn_paramsOut)
    (__h : runFuel kayo_bind_fn_params_step __k (.call_bind_fn_params ps args acc) = .ok __out) :
    ∃ __v : (KayoMap String KVal), __out = .ret_bind_fn_params __v ∧ __kayo_fn_bind_fn_params_fuel __k ps args acc = .ok __v := by
  rw [bind_fn_params_dispatch] at __h
  cases __r : __kayo_fn_bind_fn_params_fuel __k ps args acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_fn_params_request_eval {ε : Type} (__k : Nat) (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_bind_fn_params (ε := ε) ps args acc) (runFuel kayo_bind_fn_params_step __k) =
      match __kayo_fn_bind_fn_params_fuel __k ps args acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_fn_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_fn_params_dispatch]
  cases __kayo_fn_bind_fn_params_fuel __k ps args acc <;> rfl

theorem bind_fn_params_request_run (__k : Nat) (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_bind_fn_params (ε := Empty) ps args acc) (runFuel kayo_bind_fn_params_step __k) = __kayo_fn_bind_fn_params_fuel __k ps args acc := by
  unfold KayoProg.run
  rw [bind_fn_params_request_eval]
  cases __kayo_fn_bind_fn_params_fuel __k ps args acc <;> rfl


end KayoSpec
