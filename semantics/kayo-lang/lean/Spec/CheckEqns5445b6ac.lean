module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_ok_refine_fields_zero (fs : (List KRefineField)) :
    __kayo_fn_try_ok_refine_fields_fuel 0 fs = .timeout := rfl

theorem try_ok_refine_fields_raw_succ (__k : Nat) (fs : (List KRefineField)) :
    runFuel kayo_try_ok_refine_fields_step (__k + 1) (.call_try_ok_refine_fields fs) =
      tagOutcome kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields (KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields

theorem try_ok_refine_fields_succ (__k : Nat) (fs : (List KRefineField)) :
    __kayo_fn_try_ok_refine_fields_fuel (__k + 1) fs = KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) := by
  unfold __kayo_fn_try_ok_refine_fields_fuel
  rw [try_ok_refine_fields_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) <;> rfl

theorem try_ok_refine_fields_dispatch (__k : Nat) (fs : (List KRefineField)) :
    runFuel kayo_try_ok_refine_fields_step __k (.call_try_ok_refine_fields fs) = tagOutcome kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields (__kayo_fn_try_ok_refine_fields_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_refine_fields_raw_succ, try_ok_refine_fields_succ]

theorem try_ok_refine_fields_return_tag (__k : Nat) (fs : (List KRefineField)) (__out : kayo_try_ok_refine_fieldsOut)
    (__h : runFuel kayo_try_ok_refine_fields_step __k (.call_try_ok_refine_fields fs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_refine_fields __v ∧ __kayo_fn_try_ok_refine_fields_fuel __k fs = .ok __v := by
  rw [try_ok_refine_fields_dispatch] at __h
  cases __r : __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_refine_fields_request_eval {ε : Type} (__k : Nat) (fs : (List KRefineField)) :
    KayoProg.eval (__kayo_req_try_ok_refine_fields (ε := ε) fs) (runFuel kayo_try_ok_refine_fields_step __k) =
      match __kayo_fn_try_ok_refine_fields_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_refine_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_refine_fields_dispatch]
  cases __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rfl

theorem try_ok_refine_fields_request_run (__k : Nat) (fs : (List KRefineField)) :
    KayoProg.run (__kayo_req_try_ok_refine_fields (ε := Empty) fs) (runFuel kayo_try_ok_refine_fields_step __k) = __kayo_fn_try_ok_refine_fields_fuel __k fs := by
  unfold KayoProg.run
  rw [try_ok_refine_fields_request_eval]
  cases __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rfl


theorem desugar_law_pipes_zero (decl : KLawDecl) :
    __kayo_fn_desugar_law_pipes_fuel 0 decl = .timeout := rfl

theorem desugar_law_pipes_raw_succ (__k : Nat) (decl : KLawDecl) :
    runFuel kayo_desugar_law_pipes_step (__k + 1) (.call_desugar_law_pipes decl) =
      tagOutcome kayo_desugar_law_pipesOut.ret_desugar_law_pipes (KayoProg.run (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k) kayo_desugar_law_pipesOut.ret_desugar_law_pipes

theorem desugar_law_pipes_succ (__k : Nat) (decl : KLawDecl) :
    __kayo_fn_desugar_law_pipes_fuel (__k + 1) decl = KayoProg.run (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k) := by
  unfold __kayo_fn_desugar_law_pipes_fuel
  rw [desugar_law_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k) <;> rfl

theorem desugar_law_pipes_dispatch (__k : Nat) (decl : KLawDecl) :
    runFuel kayo_desugar_law_pipes_step __k (.call_desugar_law_pipes decl) = tagOutcome kayo_desugar_law_pipesOut.ret_desugar_law_pipes (__kayo_fn_desugar_law_pipes_fuel __k decl) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_law_pipes_raw_succ, desugar_law_pipes_succ]

theorem desugar_law_pipes_return_tag (__k : Nat) (decl : KLawDecl) (__out : kayo_desugar_law_pipesOut)
    (__h : runFuel kayo_desugar_law_pipes_step __k (.call_desugar_law_pipes decl) = .ok __out) :
    ∃ __v : (Except String KLawDecl), __out = .ret_desugar_law_pipes __v ∧ __kayo_fn_desugar_law_pipes_fuel __k decl = .ok __v := by
  rw [desugar_law_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_law_pipes_fuel __k decl <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_law_pipes_request_eval {ε : Type} (__k : Nat) (decl : KLawDecl) :
    KayoProg.eval (__kayo_req_desugar_law_pipes (ε := ε) decl) (runFuel kayo_desugar_law_pipes_step __k) =
      match __kayo_fn_desugar_law_pipes_fuel __k decl with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_law_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_law_pipes_dispatch]
  cases __kayo_fn_desugar_law_pipes_fuel __k decl <;> rfl

theorem desugar_law_pipes_request_run (__k : Nat) (decl : KLawDecl) :
    KayoProg.run (__kayo_req_desugar_law_pipes (ε := Empty) decl) (runFuel kayo_desugar_law_pipes_step __k) = __kayo_fn_desugar_law_pipes_fuel __k decl := by
  unfold KayoProg.run
  rw [desugar_law_pipes_request_eval]
  cases __kayo_fn_desugar_law_pipes_fuel __k decl <;> rfl


theorem desugar_rule_body_pipes_zero (body : KRuleBody) :
    __kayo_fn_desugar_rule_body_pipes_fuel 0 body = .timeout := rfl

theorem desugar_rule_body_pipes_raw_succ (__k : Nat) (body : KRuleBody) :
    runFuel kayo_desugar_rule_body_pipes_step (__k + 1) (.call_desugar_rule_body_pipes body) =
      tagOutcome kayo_desugar_rule_body_pipesOut.ret_desugar_rule_body_pipes (KayoProg.run (__kayo_body_desugar_rule_body_pipes body) (runFuel kayo_desugar_rule_body_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_rule_body_pipes body) (runFuel kayo_desugar_rule_body_pipes_step __k) kayo_desugar_rule_body_pipesOut.ret_desugar_rule_body_pipes

theorem desugar_rule_body_pipes_succ (__k : Nat) (body : KRuleBody) :
    __kayo_fn_desugar_rule_body_pipes_fuel (__k + 1) body = KayoProg.run (__kayo_body_desugar_rule_body_pipes body) (runFuel kayo_desugar_rule_body_pipes_step __k) := by
  unfold __kayo_fn_desugar_rule_body_pipes_fuel
  rw [desugar_rule_body_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_rule_body_pipes body) (runFuel kayo_desugar_rule_body_pipes_step __k) <;> rfl

theorem desugar_rule_body_pipes_dispatch (__k : Nat) (body : KRuleBody) :
    runFuel kayo_desugar_rule_body_pipes_step __k (.call_desugar_rule_body_pipes body) = tagOutcome kayo_desugar_rule_body_pipesOut.ret_desugar_rule_body_pipes (__kayo_fn_desugar_rule_body_pipes_fuel __k body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_rule_body_pipes_raw_succ, desugar_rule_body_pipes_succ]

theorem desugar_rule_body_pipes_return_tag (__k : Nat) (body : KRuleBody) (__out : kayo_desugar_rule_body_pipesOut)
    (__h : runFuel kayo_desugar_rule_body_pipes_step __k (.call_desugar_rule_body_pipes body) = .ok __out) :
    ∃ __v : (Except String KRuleBody), __out = .ret_desugar_rule_body_pipes __v ∧ __kayo_fn_desugar_rule_body_pipes_fuel __k body = .ok __v := by
  rw [desugar_rule_body_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_rule_body_pipes_fuel __k body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_rule_body_pipes_request_eval {ε : Type} (__k : Nat) (body : KRuleBody) :
    KayoProg.eval (__kayo_req_desugar_rule_body_pipes (ε := ε) body) (runFuel kayo_desugar_rule_body_pipes_step __k) =
      match __kayo_fn_desugar_rule_body_pipes_fuel __k body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_rule_body_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_rule_body_pipes_dispatch]
  cases __kayo_fn_desugar_rule_body_pipes_fuel __k body <;> rfl

theorem desugar_rule_body_pipes_request_run (__k : Nat) (body : KRuleBody) :
    KayoProg.run (__kayo_req_desugar_rule_body_pipes (ε := Empty) body) (runFuel kayo_desugar_rule_body_pipes_step __k) = __kayo_fn_desugar_rule_body_pipes_fuel __k body := by
  unfold KayoProg.run
  rw [desugar_rule_body_pipes_request_eval]
  cases __kayo_fn_desugar_rule_body_pipes_fuel __k body <;> rfl


end KayoSpec
