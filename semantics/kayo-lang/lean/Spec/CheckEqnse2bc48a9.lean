module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_grammar_items_pipes_zero (items : (List KGrammarItemDecl)) :
    __kayo_fn_desugar_grammar_items_pipes_fuel 0 items = .timeout := rfl

theorem desugar_grammar_items_pipes_raw_succ (__k : Nat) (items : (List KGrammarItemDecl)) :
    runFuel kayo_desugar_grammar_items_pipes_step (__k + 1) (.call_desugar_grammar_items_pipes items) =
      tagOutcome kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes (KayoProg.run (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k) kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes

theorem desugar_grammar_items_pipes_succ (__k : Nat) (items : (List KGrammarItemDecl)) :
    __kayo_fn_desugar_grammar_items_pipes_fuel (__k + 1) items = KayoProg.run (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_items_pipes_fuel
  rw [desugar_grammar_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k) <;> rfl

theorem desugar_grammar_items_pipes_dispatch (__k : Nat) (items : (List KGrammarItemDecl)) :
    runFuel kayo_desugar_grammar_items_pipes_step __k (.call_desugar_grammar_items_pipes items) = tagOutcome kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes (__kayo_fn_desugar_grammar_items_pipes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_items_pipes_raw_succ, desugar_grammar_items_pipes_succ]

theorem desugar_grammar_items_pipes_return_tag (__k : Nat) (items : (List KGrammarItemDecl)) (__out : kayo_desugar_grammar_items_pipesOut)
    (__h : runFuel kayo_desugar_grammar_items_pipes_step __k (.call_desugar_grammar_items_pipes items) = .ok __out) :
    ∃ __v : (Except String (List KGrammarItemDecl)), __out = .ret_desugar_grammar_items_pipes __v ∧ __kayo_fn_desugar_grammar_items_pipes_fuel __k items = .ok __v := by
  rw [desugar_grammar_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_items_pipes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KGrammarItemDecl)) :
    KayoProg.eval (__kayo_req_desugar_grammar_items_pipes (ε := ε) items) (runFuel kayo_desugar_grammar_items_pipes_step __k) =
      match __kayo_fn_desugar_grammar_items_pipes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_items_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_items_pipes_fuel __k items <;> rfl

theorem desugar_grammar_items_pipes_request_run (__k : Nat) (items : (List KGrammarItemDecl)) :
    KayoProg.run (__kayo_req_desugar_grammar_items_pipes (ε := Empty) items) (runFuel kayo_desugar_grammar_items_pipes_step __k) = __kayo_fn_desugar_grammar_items_pipes_fuel __k items := by
  unfold KayoProg.run
  rw [desugar_grammar_items_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_items_pipes_fuel __k items <;> rfl


theorem desugar_state_expr_pipes_zero (se : KStateExpr) :
    __kayo_fn_desugar_state_expr_pipes_fuel 0 se = .timeout := rfl

theorem desugar_state_expr_pipes_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_desugar_state_expr_pipes_step (__k + 1) (.call_desugar_state_expr_pipes se) =
      tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes (KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k) kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes

theorem desugar_state_expr_pipes_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_desugar_state_expr_pipes_fuel (__k + 1) se = KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_expr_pipes_fuel
  rw [desugar_state_expr_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k) <;> rfl

theorem desugar_state_expr_pipes_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_expr_pipes se) = tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes (__kayo_fn_desugar_state_expr_pipes_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_expr_pipes_raw_succ, desugar_state_expr_pipes_succ]

theorem desugar_state_expr_pipes_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_desugar_state_expr_pipesOut)
    (__h : runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_expr_pipes se) = .ok __out) :
    ∃ __v : (Except String KStateExpr), __out = .ret_desugar_state_expr_pipes __v ∧ __kayo_fn_desugar_state_expr_pipes_fuel __k se = .ok __v := by
  rw [desugar_state_expr_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_expr_pipes_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_desugar_state_expr_pipes (ε := ε) se) (runFuel kayo_desugar_state_expr_pipes_step __k) =
      match __kayo_fn_desugar_state_expr_pipes_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_expr_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_expr_pipes_dispatch]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rfl

theorem desugar_state_expr_pipes_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_desugar_state_expr_pipes (ε := Empty) se) (runFuel kayo_desugar_state_expr_pipes_step __k) = __kayo_fn_desugar_state_expr_pipes_fuel __k se := by
  unfold KayoProg.run
  rw [desugar_state_expr_pipes_request_eval]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rfl


theorem desugar_state_match_arms_pipes_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel 0 arms = .timeout := rfl

theorem desugar_state_match_arms_pipes_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_desugar_state_expr_pipes_step (__k + 1) (.call_desugar_state_match_arms_pipes arms) =
      tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes (KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k) kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes

theorem desugar_state_match_arms_pipes_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel (__k + 1) arms = KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_match_arms_pipes_fuel
  rw [desugar_state_match_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k) <;> rfl

theorem desugar_state_match_arms_pipes_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_match_arms_pipes arms) = tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes (__kayo_fn_desugar_state_match_arms_pipes_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_match_arms_pipes_raw_succ, desugar_state_match_arms_pipes_succ]

theorem desugar_state_match_arms_pipes_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_desugar_state_expr_pipesOut)
    (__h : runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_match_arms_pipes arms) = .ok __out) :
    ∃ __v : (Except String (List KStateMatchArm)), __out = .ret_desugar_state_match_arms_pipes __v ∧ __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms = .ok __v := by
  rw [desugar_state_match_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_match_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_desugar_state_match_arms_pipes (ε := ε) arms) (runFuel kayo_desugar_state_expr_pipes_step __k) =
      match __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_match_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_match_arms_pipes_dispatch]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rfl

theorem desugar_state_match_arms_pipes_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_desugar_state_match_arms_pipes (ε := Empty) arms) (runFuel kayo_desugar_state_expr_pipes_step __k) = __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms := by
  unfold KayoProg.run
  rw [desugar_state_match_arms_pipes_request_eval]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rfl


theorem v2_tape_types_zero (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    __kayo_fn_v2_tape_types_fuel 0 ts groups seen acc = .timeout := rfl

theorem v2_tape_types_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    runFuel kayo_v2_tape_types_step (__k + 1) (.call_v2_tape_types ts groups seen acc) =
      tagOutcome kayo_v2_tape_typesOut.ret_v2_tape_types (KayoProg.run (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) kayo_v2_tape_typesOut.ret_v2_tape_types

theorem v2_tape_types_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    __kayo_fn_v2_tape_types_fuel (__k + 1) ts groups seen acc = KayoProg.run (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) := by
  unfold __kayo_fn_v2_tape_types_fuel
  rw [v2_tape_types_raw_succ]
  cases KayoProg.run (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) <;> rfl

theorem v2_tape_types_dispatch (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    runFuel kayo_v2_tape_types_step __k (.call_v2_tape_types ts groups seen acc) = tagOutcome kayo_v2_tape_typesOut.ret_v2_tape_types (__kayo_fn_v2_tape_types_fuel __k ts groups seen acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_tape_types_raw_succ, v2_tape_types_succ]

theorem v2_tape_types_return_tag (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) (__out : kayo_v2_tape_typesOut)
    (__h : runFuel kayo_v2_tape_types_step __k (.call_v2_tape_types ts groups seen acc) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_v2_tape_types __v ∧ __kayo_fn_v2_tape_types_fuel __k ts groups seen acc = .ok __v := by
  rw [v2_tape_types_dispatch] at __h
  cases __r : __kayo_fn_v2_tape_types_fuel __k ts groups seen acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_tape_types_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    KayoProg.eval (__kayo_req_v2_tape_types (ε := ε) ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) =
      match __kayo_fn_v2_tape_types_fuel __k ts groups seen acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_tape_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_tape_types_dispatch]
  cases __kayo_fn_v2_tape_types_fuel __k ts groups seen acc <;> rfl

theorem v2_tape_types_request_run (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    KayoProg.run (__kayo_req_v2_tape_types (ε := Empty) ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) = __kayo_fn_v2_tape_types_fuel __k ts groups seen acc := by
  unfold KayoProg.run
  rw [v2_tape_types_request_eval]
  cases __kayo_fn_v2_tape_types_fuel __k ts groups seen acc <;> rfl


theorem calls_reach_zero (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    __kayo_fn_calls_reach_fuel 0 graph todo target seen = .timeout := rfl

theorem calls_reach_raw_succ (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    runFuel kayo_calls_reach_step (__k + 1) (.call_calls_reach graph todo target seen) =
      tagOutcome kayo_calls_reachOut.ret_calls_reach (KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) kayo_calls_reachOut.ret_calls_reach

theorem calls_reach_succ (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    __kayo_fn_calls_reach_fuel (__k + 1) graph todo target seen = KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) := by
  unfold __kayo_fn_calls_reach_fuel
  rw [calls_reach_raw_succ]
  cases KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) <;> rfl

theorem calls_reach_dispatch (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    runFuel kayo_calls_reach_step __k (.call_calls_reach graph todo target seen) = tagOutcome kayo_calls_reachOut.ret_calls_reach (__kayo_fn_calls_reach_fuel __k graph todo target seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_reach_raw_succ, calls_reach_succ]

theorem calls_reach_return_tag (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) (__out : kayo_calls_reachOut)
    (__h : runFuel kayo_calls_reach_step __k (.call_calls_reach graph todo target seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_reach __v ∧ __kayo_fn_calls_reach_fuel __k graph todo target seen = .ok __v := by
  rw [calls_reach_dispatch] at __h
  cases __r : __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_reach_request_eval {ε : Type} (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    KayoProg.eval (__kayo_req_calls_reach (ε := ε) graph todo target seen) (runFuel kayo_calls_reach_step __k) =
      match __kayo_fn_calls_reach_fuel __k graph todo target seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_reach_dispatch]
  cases __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rfl

theorem calls_reach_request_run (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    KayoProg.run (__kayo_req_calls_reach (ε := Empty) graph todo target seen) (runFuel kayo_calls_reach_step __k) = __kayo_fn_calls_reach_fuel __k graph todo target seen := by
  unfold KayoProg.run
  rw [calls_reach_request_eval]
  cases __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rfl


end KayoSpec
