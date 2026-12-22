module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_rule_names_zero (r : KRuleDecl) (acc : (KayoSet String)) :
    __kayo_fn_v2_rule_names_fuel 0 r acc = .timeout := rfl

theorem v2_rule_names_raw_succ (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    runFuel kayo_v2_rule_names_step (__k + 1) (.call_v2_rule_names r acc) =
      tagOutcome kayo_v2_rule_namesOut.ret_v2_rule_names (KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) kayo_v2_rule_namesOut.ret_v2_rule_names

theorem v2_rule_names_succ (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    __kayo_fn_v2_rule_names_fuel (__k + 1) r acc = KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) := by
  unfold __kayo_fn_v2_rule_names_fuel
  rw [v2_rule_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) <;> rfl

theorem v2_rule_names_dispatch (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    runFuel kayo_v2_rule_names_step __k (.call_v2_rule_names r acc) = tagOutcome kayo_v2_rule_namesOut.ret_v2_rule_names (__kayo_fn_v2_rule_names_fuel __k r acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_rule_names_raw_succ, v2_rule_names_succ]

theorem v2_rule_names_return_tag (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) (__out : kayo_v2_rule_namesOut)
    (__h : runFuel kayo_v2_rule_names_step __k (.call_v2_rule_names r acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_rule_names __v ∧ __kayo_fn_v2_rule_names_fuel __k r acc = .ok __v := by
  rw [v2_rule_names_dispatch] at __h
  cases __r : __kayo_fn_v2_rule_names_fuel __k r acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_rule_names_request_eval {ε : Type} (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_rule_names (ε := ε) r acc) (runFuel kayo_v2_rule_names_step __k) =
      match __kayo_fn_v2_rule_names_fuel __k r acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_rule_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_rule_names_dispatch]
  cases __kayo_fn_v2_rule_names_fuel __k r acc <;> rfl

theorem v2_rule_names_request_run (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_rule_names (ε := Empty) r acc) (runFuel kayo_v2_rule_names_step __k) = __kayo_fn_v2_rule_names_fuel __k r acc := by
  unfold KayoProg.run
  rw [v2_rule_names_request_eval]
  cases __kayo_fn_v2_rule_names_fuel __k r acc <;> rfl


theorem v2_bind_zero (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_v2_bind_fuel 0 names args acc = .timeout := rfl

theorem v2_bind_raw_succ (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_v2_bind_step (__k + 1) (.call_v2_bind names args acc) =
      tagOutcome kayo_v2_bindOut.ret_v2_bind (KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) kayo_v2_bindOut.ret_v2_bind

theorem v2_bind_succ (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_v2_bind_fuel (__k + 1) names args acc = KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) := by
  unfold __kayo_fn_v2_bind_fuel
  rw [v2_bind_raw_succ]
  cases KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) <;> rfl

theorem v2_bind_dispatch (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_v2_bind_step __k (.call_v2_bind names args acc) = tagOutcome kayo_v2_bindOut.ret_v2_bind (__kayo_fn_v2_bind_fuel __k names args acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_bind_raw_succ, v2_bind_succ]

theorem v2_bind_return_tag (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) (__out : kayo_v2_bindOut)
    (__h : runFuel kayo_v2_bind_step __k (.call_v2_bind names args acc) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_v2_bind __v ∧ __kayo_fn_v2_bind_fuel __k names args acc = .ok __v := by
  rw [v2_bind_dispatch] at __h
  cases __r : __kayo_fn_v2_bind_fuel __k names args acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_bind_request_eval {ε : Type} (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_v2_bind (ε := ε) names args acc) (runFuel kayo_v2_bind_step __k) =
      match __kayo_fn_v2_bind_fuel __k names args acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_bind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_bind_dispatch]
  cases __kayo_fn_v2_bind_fuel __k names args acc <;> rfl

theorem v2_bind_request_run (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_v2_bind (ε := Empty) names args acc) (runFuel kayo_v2_bind_step __k) = __kayo_fn_v2_bind_fuel __k names args acc := by
  unfold KayoProg.run
  rw [v2_bind_request_eval]
  cases __kayo_fn_v2_bind_fuel __k names args acc <;> rfl


theorem type_lists_compatible_zero (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel 0 xs ys env = .timeout := rfl

theorem type_lists_compatible_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_type_lists_compatible xs ys env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_type_lists_compatible

theorem type_lists_compatible_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel (__k + 1) xs ys env = KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_type_lists_compatible_fuel
  rw [type_lists_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem type_lists_compatible_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (__kayo_fn_type_lists_compatible_fuel __k xs ys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_lists_compatible_raw_succ, type_lists_compatible_succ]

theorem type_lists_compatible_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_type_lists_compatible __v ∧ __kayo_fn_type_lists_compatible_fuel __k xs ys env = .ok __v := by
  rw [type_lists_compatible_dispatch] at __h
  cases __r : __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_lists_compatible_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_type_lists_compatible (ε := ε) xs ys env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_type_lists_compatible_fuel __k xs ys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_lists_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_lists_compatible_dispatch]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl

theorem type_lists_compatible_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_type_lists_compatible (ε := Empty) xs ys env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_type_lists_compatible_fuel __k xs ys env := by
  unfold KayoProg.run
  rw [type_lists_compatible_request_eval]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl


theorem types_compatible_zero (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel 0 expected actual env = .timeout := rfl

theorem types_compatible_raw_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_types_compatible expected actual env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_types_compatible

theorem types_compatible_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel (__k + 1) expected actual env = KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_types_compatible_fuel
  rw [types_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem types_compatible_dispatch (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (__kayo_fn_types_compatible_fuel __k expected actual env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_compatible_raw_succ, types_compatible_succ]

theorem types_compatible_return_tag (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_types_compatible __v ∧ __kayo_fn_types_compatible_fuel __k expected actual env = .ok __v := by
  rw [types_compatible_dispatch] at __h
  cases __r : __kayo_fn_types_compatible_fuel __k expected actual env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_compatible_request_eval {ε : Type} (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_types_compatible (ε := ε) expected actual env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_types_compatible_fuel __k expected actual env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_compatible_dispatch]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl

theorem types_compatible_request_run (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_types_compatible (ε := Empty) expected actual env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_types_compatible_fuel __k expected actual env := by
  unfold KayoProg.run
  rw [types_compatible_request_eval]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl


end KayoSpec
