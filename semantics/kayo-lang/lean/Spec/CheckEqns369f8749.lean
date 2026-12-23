module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_state_match_arms_parity_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel 0 arms = .timeout := rfl

theorem check_state_match_arms_parity_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_match_arms_parity_step (__k + 1) (.call_check_state_match_arms_parity arms) =
      tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_match_arms_parity (KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k) kayo_check_state_match_arms_parityOut.ret_check_state_match_arms_parity

theorem check_state_match_arms_parity_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel (__k + 1) arms = KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_state_match_arms_parity_fuel
  rw [check_state_match_arms_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k) <;> rfl

theorem check_state_match_arms_parity_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_match_arms_parity arms) = tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_match_arms_parity (__kayo_fn_check_state_match_arms_parity_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_match_arms_parity_raw_succ, check_state_match_arms_parity_succ]

theorem check_state_match_arms_parity_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_check_state_match_arms_parityOut)
    (__h : runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_match_arms_parity arms) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_match_arms_parity __v ∧ __kayo_fn_check_state_match_arms_parity_fuel __k arms = .ok __v := by
  rw [check_state_match_arms_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_match_arms_parity_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_check_state_match_arms_parity (ε := ε) arms) (runFuel kayo_check_state_match_arms_parity_step __k) =
      match __kayo_fn_check_state_match_arms_parity_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_match_arms_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_match_arms_parity_dispatch]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl

theorem check_state_match_arms_parity_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_check_state_match_arms_parity (ε := Empty) arms) (runFuel kayo_check_state_match_arms_parity_step __k) = __kayo_fn_check_state_match_arms_parity_fuel __k arms := by
  unfold KayoProg.run
  rw [check_state_match_arms_parity_request_eval]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl


theorem check_state_expr_parity_zero (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel 0 se = .timeout := rfl

theorem check_state_expr_parity_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_match_arms_parity_step (__k + 1) (.call_check_state_expr_parity se) =
      tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_expr_parity (KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k) kayo_check_state_match_arms_parityOut.ret_check_state_expr_parity

theorem check_state_expr_parity_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel (__k + 1) se = KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_state_expr_parity_fuel
  rw [check_state_expr_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k) <;> rfl

theorem check_state_expr_parity_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_expr_parity se) = tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_expr_parity (__kayo_fn_check_state_expr_parity_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_expr_parity_raw_succ, check_state_expr_parity_succ]

theorem check_state_expr_parity_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_check_state_match_arms_parityOut)
    (__h : runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_expr_parity se) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_expr_parity __v ∧ __kayo_fn_check_state_expr_parity_fuel __k se = .ok __v := by
  rw [check_state_expr_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_expr_parity_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_expr_parity_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_check_state_expr_parity (ε := ε) se) (runFuel kayo_check_state_match_arms_parity_step __k) =
      match __kayo_fn_check_state_expr_parity_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_expr_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_expr_parity_dispatch]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl

theorem check_state_expr_parity_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_check_state_expr_parity (ε := Empty) se) (runFuel kayo_check_state_match_arms_parity_step __k) = __kayo_fn_check_state_expr_parity_fuel __k se := by
  unfold KayoProg.run
  rw [check_state_expr_parity_request_eval]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl


theorem collect_grammar_ctors_zero (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel 0 ds acc = .timeout := rfl

theorem collect_grammar_ctors_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step (__k + 1) (.call_collect_grammar_ctors ds acc) =
      tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors

theorem collect_grammar_ctors_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) := by
  unfold __kayo_fn_collect_grammar_ctors_fuel
  rw [collect_grammar_ctors_raw_succ]
  cases KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) <;> rfl

theorem collect_grammar_ctors_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (__kayo_fn_collect_grammar_ctors_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_grammar_ctors_raw_succ, collect_grammar_ctors_succ]

theorem collect_grammar_ctors_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) (__out : kayo_collect_grammar_ctorsOut)
    (__h : runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_collect_grammar_ctors __v ∧ __kayo_fn_collect_grammar_ctors_fuel __k ds acc = .ok __v := by
  rw [collect_grammar_ctors_dispatch] at __h
  cases __r : __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_grammar_ctors_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_collect_grammar_ctors (ε := ε) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) =
      match __kayo_fn_collect_grammar_ctors_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_grammar_ctors KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_grammar_ctors_dispatch]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl

theorem collect_grammar_ctors_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_collect_grammar_ctors (ε := Empty) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) = __kayo_fn_collect_grammar_ctors_fuel __k ds acc := by
  unfold KayoProg.run
  rw [collect_grammar_ctors_request_eval]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl


theorem try_ok_laws_zero (ls : (List KLawDecl)) :
    __kayo_fn_try_ok_laws_fuel 0 ls = .timeout := rfl

theorem try_ok_laws_raw_succ (__k : Nat) (ls : (List KLawDecl)) :
    runFuel kayo_try_ok_laws_step (__k + 1) (.call_try_ok_laws ls) =
      tagOutcome kayo_try_ok_lawsOut.ret_try_ok_laws (KayoProg.run (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k) kayo_try_ok_lawsOut.ret_try_ok_laws

theorem try_ok_laws_succ (__k : Nat) (ls : (List KLawDecl)) :
    __kayo_fn_try_ok_laws_fuel (__k + 1) ls = KayoProg.run (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k) := by
  unfold __kayo_fn_try_ok_laws_fuel
  rw [try_ok_laws_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k) <;> rfl

theorem try_ok_laws_dispatch (__k : Nat) (ls : (List KLawDecl)) :
    runFuel kayo_try_ok_laws_step __k (.call_try_ok_laws ls) = tagOutcome kayo_try_ok_lawsOut.ret_try_ok_laws (__kayo_fn_try_ok_laws_fuel __k ls) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_laws_raw_succ, try_ok_laws_succ]

theorem try_ok_laws_return_tag (__k : Nat) (ls : (List KLawDecl)) (__out : kayo_try_ok_lawsOut)
    (__h : runFuel kayo_try_ok_laws_step __k (.call_try_ok_laws ls) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_laws __v ∧ __kayo_fn_try_ok_laws_fuel __k ls = .ok __v := by
  rw [try_ok_laws_dispatch] at __h
  cases __r : __kayo_fn_try_ok_laws_fuel __k ls <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_laws_request_eval {ε : Type} (__k : Nat) (ls : (List KLawDecl)) :
    KayoProg.eval (__kayo_req_try_ok_laws (ε := ε) ls) (runFuel kayo_try_ok_laws_step __k) =
      match __kayo_fn_try_ok_laws_fuel __k ls with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_laws KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_laws_dispatch]
  cases __kayo_fn_try_ok_laws_fuel __k ls <;> rfl

theorem try_ok_laws_request_run (__k : Nat) (ls : (List KLawDecl)) :
    KayoProg.run (__kayo_req_try_ok_laws (ε := Empty) ls) (runFuel kayo_try_ok_laws_step __k) = __kayo_fn_try_ok_laws_fuel __k ls := by
  unfold KayoProg.run
  rw [try_ok_laws_request_eval]
  cases __kayo_fn_try_ok_laws_fuel __k ls <;> rfl


end KayoSpec
