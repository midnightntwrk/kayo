module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_state_expr_parity_zero (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel 0 se = .timeout := rfl

theorem check_state_expr_parity_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_expr_parity_step (__k + 1) (.call_check_state_expr_parity se) =
      tagOutcome kayo_check_state_expr_parityOut.ret_check_state_expr_parity (KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k) kayo_check_state_expr_parityOut.ret_check_state_expr_parity

theorem check_state_expr_parity_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel (__k + 1) se = KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k) := by
  unfold __kayo_fn_check_state_expr_parity_fuel
  rw [check_state_expr_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k) <;> rfl

theorem check_state_expr_parity_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_expr_parity_step __k (.call_check_state_expr_parity se) = tagOutcome kayo_check_state_expr_parityOut.ret_check_state_expr_parity (__kayo_fn_check_state_expr_parity_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_expr_parity_raw_succ, check_state_expr_parity_succ]

theorem check_state_expr_parity_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_check_state_expr_parityOut)
    (__h : runFuel kayo_check_state_expr_parity_step __k (.call_check_state_expr_parity se) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_expr_parity __v ∧ __kayo_fn_check_state_expr_parity_fuel __k se = .ok __v := by
  rw [check_state_expr_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_expr_parity_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_expr_parity_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_check_state_expr_parity (ε := ε) se) (runFuel kayo_check_state_expr_parity_step __k) =
      match __kayo_fn_check_state_expr_parity_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_expr_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_expr_parity_dispatch]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl

theorem check_state_expr_parity_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_check_state_expr_parity (ε := Empty) se) (runFuel kayo_check_state_expr_parity_step __k) = __kayo_fn_check_state_expr_parity_fuel __k se := by
  unfold KayoProg.run
  rw [check_state_expr_parity_request_eval]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl


theorem check_state_match_arms_parity_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel 0 arms = .timeout := rfl

theorem check_state_match_arms_parity_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_expr_parity_step (__k + 1) (.call_check_state_match_arms_parity arms) =
      tagOutcome kayo_check_state_expr_parityOut.ret_check_state_match_arms_parity (KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k) kayo_check_state_expr_parityOut.ret_check_state_match_arms_parity

theorem check_state_match_arms_parity_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel (__k + 1) arms = KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k) := by
  unfold __kayo_fn_check_state_match_arms_parity_fuel
  rw [check_state_match_arms_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k) <;> rfl

theorem check_state_match_arms_parity_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_expr_parity_step __k (.call_check_state_match_arms_parity arms) = tagOutcome kayo_check_state_expr_parityOut.ret_check_state_match_arms_parity (__kayo_fn_check_state_match_arms_parity_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_match_arms_parity_raw_succ, check_state_match_arms_parity_succ]

theorem check_state_match_arms_parity_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_check_state_expr_parityOut)
    (__h : runFuel kayo_check_state_expr_parity_step __k (.call_check_state_match_arms_parity arms) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_match_arms_parity __v ∧ __kayo_fn_check_state_match_arms_parity_fuel __k arms = .ok __v := by
  rw [check_state_match_arms_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_match_arms_parity_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_check_state_match_arms_parity (ε := ε) arms) (runFuel kayo_check_state_expr_parity_step __k) =
      match __kayo_fn_check_state_match_arms_parity_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_match_arms_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_match_arms_parity_dispatch]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl

theorem check_state_match_arms_parity_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_check_state_match_arms_parity (ε := Empty) arms) (runFuel kayo_check_state_expr_parity_step __k) = __kayo_fn_check_state_match_arms_parity_fuel __k arms := by
  unfold KayoProg.run
  rw [check_state_match_arms_parity_request_eval]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl


theorem zip_fields_zero (names : (List String)) (ps : (List MPat)) :
    __kayo_fn_zip_fields_fuel 0 names ps = .timeout := rfl

theorem zip_fields_raw_succ (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    runFuel kayo_zip_fields_step (__k + 1) (.call_zip_fields names ps) =
      tagOutcome kayo_zip_fieldsOut.ret_zip_fields (KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) kayo_zip_fieldsOut.ret_zip_fields

theorem zip_fields_succ (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    __kayo_fn_zip_fields_fuel (__k + 1) names ps = KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) := by
  unfold __kayo_fn_zip_fields_fuel
  rw [zip_fields_raw_succ]
  cases KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) <;> rfl

theorem zip_fields_dispatch (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    runFuel kayo_zip_fields_step __k (.call_zip_fields names ps) = tagOutcome kayo_zip_fieldsOut.ret_zip_fields (__kayo_fn_zip_fields_fuel __k names ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [zip_fields_raw_succ, zip_fields_succ]

theorem zip_fields_return_tag (__k : Nat) (names : (List String)) (ps : (List MPat)) (__out : kayo_zip_fieldsOut)
    (__h : runFuel kayo_zip_fields_step __k (.call_zip_fields names ps) = .ok __out) :
    ∃ __v : (List (String × MPat)), __out = .ret_zip_fields __v ∧ __kayo_fn_zip_fields_fuel __k names ps = .ok __v := by
  rw [zip_fields_dispatch] at __h
  cases __r : __kayo_fn_zip_fields_fuel __k names ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem zip_fields_request_eval {ε : Type} (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    KayoProg.eval (__kayo_req_zip_fields (ε := ε) names ps) (runFuel kayo_zip_fields_step __k) =
      match __kayo_fn_zip_fields_fuel __k names ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_zip_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, zip_fields_dispatch]
  cases __kayo_fn_zip_fields_fuel __k names ps <;> rfl

theorem zip_fields_request_run (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    KayoProg.run (__kayo_req_zip_fields (ε := Empty) names ps) (runFuel kayo_zip_fields_step __k) = __kayo_fn_zip_fields_fuel __k names ps := by
  unfold KayoProg.run
  rw [zip_fields_request_eval]
  cases __kayo_fn_zip_fields_fuel __k names ps <;> rfl


theorem collect_token_group_types_zero (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    __kayo_fn_collect_token_group_types_fuel 0 g decls visiting acc = .timeout := rfl

theorem collect_token_group_types_raw_succ (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    runFuel kayo_collect_token_group_types_step (__k + 1) (.call_collect_token_group_types g decls visiting acc) =
      tagOutcome kayo_collect_token_group_typesOut.ret_collect_token_group_types (KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) kayo_collect_token_group_typesOut.ret_collect_token_group_types

theorem collect_token_group_types_succ (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    __kayo_fn_collect_token_group_types_fuel (__k + 1) g decls visiting acc = KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) := by
  unfold __kayo_fn_collect_token_group_types_fuel
  rw [collect_token_group_types_raw_succ]
  cases KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) <;> rfl

theorem collect_token_group_types_dispatch (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    runFuel kayo_collect_token_group_types_step __k (.call_collect_token_group_types g decls visiting acc) = tagOutcome kayo_collect_token_group_typesOut.ret_collect_token_group_types (__kayo_fn_collect_token_group_types_fuel __k g decls visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_token_group_types_raw_succ, collect_token_group_types_succ]

theorem collect_token_group_types_return_tag (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) (__out : kayo_collect_token_group_typesOut)
    (__h : runFuel kayo_collect_token_group_types_step __k (.call_collect_token_group_types g decls visiting acc) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_collect_token_group_types __v ∧ __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc = .ok __v := by
  rw [collect_token_group_types_dispatch] at __h
  cases __r : __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_token_group_types_request_eval {ε : Type} (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_collect_token_group_types (ε := ε) g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) =
      match __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_token_group_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_token_group_types_dispatch]
  cases __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rfl

theorem collect_token_group_types_request_run (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_collect_token_group_types (ε := Empty) g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) = __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc := by
  unfold KayoProg.run
  rw [collect_token_group_types_request_eval]
  cases __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rfl


end KayoSpec
