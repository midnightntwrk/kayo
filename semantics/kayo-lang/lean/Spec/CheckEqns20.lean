module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem check_grammar_types_and_guards_zero (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_grammar_types_and_guards_fuel 0 ds env = .timeout := rfl

theorem check_grammar_types_and_guards_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_grammar_types_and_guards_step (__k + 1) (.call_check_grammar_types_and_guards ds env) =
      tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards

theorem check_grammar_types_and_guards_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_grammar_types_and_guards_fuel (__k + 1) ds env = KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) := by
  unfold __kayo_fn_check_grammar_types_and_guards_fuel
  rw [check_grammar_types_and_guards_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) <;> rfl

theorem check_grammar_types_and_guards_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env) = tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (__kayo_fn_check_grammar_types_and_guards_fuel __k ds env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_types_and_guards_raw_succ, check_grammar_types_and_guards_succ]

theorem check_grammar_types_and_guards_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (__out : kayo_check_grammar_types_and_guardsOut)
    (__h : runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_types_and_guards __v ∧ __kayo_fn_check_grammar_types_and_guards_fuel __k ds env = .ok __v := by
  rw [check_grammar_types_and_guards_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_types_and_guards_fuel __k ds env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_types_and_guards_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_grammar_types_and_guards (ε := ε) ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) =
      match __kayo_fn_check_grammar_types_and_guards_fuel __k ds env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_types_and_guards KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_types_and_guards_dispatch]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env <;> rfl

theorem check_grammar_types_and_guards_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_grammar_types_and_guards (ε := Empty) ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) = __kayo_fn_check_grammar_types_and_guards_fuel __k ds env := by
  unfold KayoProg.run
  rw [check_grammar_types_and_guards_request_eval]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env <;> rfl


theorem refines_reaches_zero (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    __kayo_fn_refines_reaches_fuel 0 cur target refs visited = .timeout := rfl

theorem refines_reaches_raw_succ (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    runFuel kayo_refines_reaches_step (__k + 1) (.call_refines_reaches cur target refs visited) =
      tagOutcome kayo_refines_reachesOut.ret_refines_reaches (KayoProg.run (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k) kayo_refines_reachesOut.ret_refines_reaches

theorem refines_reaches_succ (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    __kayo_fn_refines_reaches_fuel (__k + 1) cur target refs visited = KayoProg.run (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k) := by
  unfold __kayo_fn_refines_reaches_fuel
  rw [refines_reaches_raw_succ]
  cases KayoProg.run (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k) <;> rfl

theorem refines_reaches_dispatch (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    runFuel kayo_refines_reaches_step __k (.call_refines_reaches cur target refs visited) = tagOutcome kayo_refines_reachesOut.ret_refines_reaches (__kayo_fn_refines_reaches_fuel __k cur target refs visited) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refines_reaches_raw_succ, refines_reaches_succ]

theorem refines_reaches_return_tag (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) (__out : kayo_refines_reachesOut)
    (__h : runFuel kayo_refines_reaches_step __k (.call_refines_reaches cur target refs visited) = .ok __out) :
    ∃ __v : Bool, __out = .ret_refines_reaches __v ∧ __kayo_fn_refines_reaches_fuel __k cur target refs visited = .ok __v := by
  rw [refines_reaches_dispatch] at __h
  cases __r : __kayo_fn_refines_reaches_fuel __k cur target refs visited <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refines_reaches_request_eval {ε : Type} (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    KayoProg.eval (__kayo_req_refines_reaches (ε := ε) cur target refs visited) (runFuel kayo_refines_reaches_step __k) =
      match __kayo_fn_refines_reaches_fuel __k cur target refs visited with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refines_reaches KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refines_reaches_dispatch]
  cases __kayo_fn_refines_reaches_fuel __k cur target refs visited <;> rfl

theorem refines_reaches_request_run (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    KayoProg.run (__kayo_req_refines_reaches (ε := Empty) cur target refs visited) (runFuel kayo_refines_reaches_step __k) = __kayo_fn_refines_reaches_fuel __k cur target refs visited := by
  unfold KayoProg.run
  rw [refines_reaches_request_eval]
  cases __kayo_fn_refines_reaches_fuel __k cur target refs visited <;> rfl


theorem check_world2_zero (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel 0 todo env = .timeout := rfl

theorem check_world2_raw_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step (__k + 1) (.call_check_world2 todo env) =
      tagOutcome kayo_check_world2Out.ret_check_world2 (KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) kayo_check_world2Out.ret_check_world2

theorem check_world2_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel (__k + 1) todo env = KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) := by
  unfold __kayo_fn_check_world2_fuel
  rw [check_world2_raw_succ]
  cases KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) <;> rfl

theorem check_world2_dispatch (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = tagOutcome kayo_check_world2Out.ret_check_world2 (__kayo_fn_check_world2_fuel __k todo env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_world2_raw_succ, check_world2_succ]

theorem check_world2_return_tag (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) (__out : kayo_check_world2Out)
    (__h : runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_world2 __v ∧ __kayo_fn_check_world2_fuel __k todo env = .ok __v := by
  rw [check_world2_dispatch] at __h
  cases __r : __kayo_fn_check_world2_fuel __k todo env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_world2_request_eval {ε : Type} (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_world2 (ε := ε) todo env) (runFuel kayo_check_world2_step __k) =
      match __kayo_fn_check_world2_fuel __k todo env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_world2 KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_world2_dispatch]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl

theorem check_world2_request_run (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_world2 (ε := Empty) todo env) (runFuel kayo_check_world2_step __k) = __kayo_fn_check_world2_fuel __k todo env := by
  unfold KayoProg.run
  rw [check_world2_request_eval]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl


end KayoSpec
