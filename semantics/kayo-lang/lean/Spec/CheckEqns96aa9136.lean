module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem try_ok_rule_body_zero (body : KRuleBody) :
    __kayo_fn_try_ok_rule_body_fuel 0 body = .timeout := rfl

theorem try_ok_rule_body_raw_succ (__k : Nat) (body : KRuleBody) :
    runFuel kayo_try_ok_rule_body_step (__k + 1) (.call_try_ok_rule_body body) =
      tagOutcome kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body (KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body

theorem try_ok_rule_body_succ (__k : Nat) (body : KRuleBody) :
    __kayo_fn_try_ok_rule_body_fuel (__k + 1) body = KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) := by
  unfold __kayo_fn_try_ok_rule_body_fuel
  rw [try_ok_rule_body_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) <;> rfl

theorem try_ok_rule_body_dispatch (__k : Nat) (body : KRuleBody) :
    runFuel kayo_try_ok_rule_body_step __k (.call_try_ok_rule_body body) = tagOutcome kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body (__kayo_fn_try_ok_rule_body_fuel __k body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_rule_body_raw_succ, try_ok_rule_body_succ]

theorem try_ok_rule_body_return_tag (__k : Nat) (body : KRuleBody) (__out : kayo_try_ok_rule_bodyOut)
    (__h : runFuel kayo_try_ok_rule_body_step __k (.call_try_ok_rule_body body) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_rule_body __v ∧ __kayo_fn_try_ok_rule_body_fuel __k body = .ok __v := by
  rw [try_ok_rule_body_dispatch] at __h
  cases __r : __kayo_fn_try_ok_rule_body_fuel __k body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_rule_body_request_eval {ε : Type} (__k : Nat) (body : KRuleBody) :
    KayoProg.eval (__kayo_req_try_ok_rule_body (ε := ε) body) (runFuel kayo_try_ok_rule_body_step __k) =
      match __kayo_fn_try_ok_rule_body_fuel __k body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_rule_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_rule_body_dispatch]
  cases __kayo_fn_try_ok_rule_body_fuel __k body <;> rfl

theorem try_ok_rule_body_request_run (__k : Nat) (body : KRuleBody) :
    KayoProg.run (__kayo_req_try_ok_rule_body (ε := Empty) body) (runFuel kayo_try_ok_rule_body_step __k) = __kayo_fn_try_ok_rule_body_fuel __k body := by
  unfold KayoProg.run
  rw [try_ok_rule_body_request_eval]
  cases __kayo_fn_try_ok_rule_body_fuel __k body <;> rfl


theorem all_direct_reads_zero (es : (List KExpr)) :
    __kayo_fn_all_direct_reads_fuel 0 es = .timeout := rfl

theorem all_direct_reads_raw_succ (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_all_direct_reads_step (__k + 1) (.call_all_direct_reads es) =
      tagOutcome kayo_all_direct_readsOut.ret_all_direct_reads (KayoProg.run (__kayo_body_all_direct_reads es) (runFuel kayo_all_direct_reads_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_all_direct_reads es) (runFuel kayo_all_direct_reads_step __k) kayo_all_direct_readsOut.ret_all_direct_reads

theorem all_direct_reads_succ (__k : Nat) (es : (List KExpr)) :
    __kayo_fn_all_direct_reads_fuel (__k + 1) es = KayoProg.run (__kayo_body_all_direct_reads es) (runFuel kayo_all_direct_reads_step __k) := by
  unfold __kayo_fn_all_direct_reads_fuel
  rw [all_direct_reads_raw_succ]
  cases KayoProg.run (__kayo_body_all_direct_reads es) (runFuel kayo_all_direct_reads_step __k) <;> rfl

theorem all_direct_reads_dispatch (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_all_direct_reads_step __k (.call_all_direct_reads es) = tagOutcome kayo_all_direct_readsOut.ret_all_direct_reads (__kayo_fn_all_direct_reads_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [all_direct_reads_raw_succ, all_direct_reads_succ]

theorem all_direct_reads_return_tag (__k : Nat) (es : (List KExpr)) (__out : kayo_all_direct_readsOut)
    (__h : runFuel kayo_all_direct_reads_step __k (.call_all_direct_reads es) = .ok __out) :
    ∃ __v : (List String), __out = .ret_all_direct_reads __v ∧ __kayo_fn_all_direct_reads_fuel __k es = .ok __v := by
  rw [all_direct_reads_dispatch] at __h
  cases __r : __kayo_fn_all_direct_reads_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem all_direct_reads_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_all_direct_reads (ε := ε) es) (runFuel kayo_all_direct_reads_step __k) =
      match __kayo_fn_all_direct_reads_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_all_direct_reads KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, all_direct_reads_dispatch]
  cases __kayo_fn_all_direct_reads_fuel __k es <;> rfl

theorem all_direct_reads_request_run (__k : Nat) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_all_direct_reads (ε := Empty) es) (runFuel kayo_all_direct_reads_step __k) = __kayo_fn_all_direct_reads_fuel __k es := by
  unfold KayoProg.run
  rw [all_direct_reads_request_eval]
  cases __kayo_fn_all_direct_reads_fuel __k es <;> rfl


theorem direct_reads_zero (e : KExpr) :
    __kayo_fn_direct_reads_fuel 0 e = .timeout := rfl

theorem direct_reads_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_all_direct_reads_step (__k + 1) (.call_direct_reads e) =
      tagOutcome kayo_all_direct_readsOut.ret_direct_reads (KayoProg.run (__kayo_body_direct_reads e) (runFuel kayo_all_direct_reads_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_direct_reads e) (runFuel kayo_all_direct_reads_step __k) kayo_all_direct_readsOut.ret_direct_reads

theorem direct_reads_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_direct_reads_fuel (__k + 1) e = KayoProg.run (__kayo_body_direct_reads e) (runFuel kayo_all_direct_reads_step __k) := by
  unfold __kayo_fn_direct_reads_fuel
  rw [direct_reads_raw_succ]
  cases KayoProg.run (__kayo_body_direct_reads e) (runFuel kayo_all_direct_reads_step __k) <;> rfl

theorem direct_reads_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_all_direct_reads_step __k (.call_direct_reads e) = tagOutcome kayo_all_direct_readsOut.ret_direct_reads (__kayo_fn_direct_reads_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [direct_reads_raw_succ, direct_reads_succ]

theorem direct_reads_return_tag (__k : Nat) (e : KExpr) (__out : kayo_all_direct_readsOut)
    (__h : runFuel kayo_all_direct_reads_step __k (.call_direct_reads e) = .ok __out) :
    ∃ __v : (List String), __out = .ret_direct_reads __v ∧ __kayo_fn_direct_reads_fuel __k e = .ok __v := by
  rw [direct_reads_dispatch] at __h
  cases __r : __kayo_fn_direct_reads_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem direct_reads_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_direct_reads (ε := ε) e) (runFuel kayo_all_direct_reads_step __k) =
      match __kayo_fn_direct_reads_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_direct_reads KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, direct_reads_dispatch]
  cases __kayo_fn_direct_reads_fuel __k e <;> rfl

theorem direct_reads_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_direct_reads (ε := Empty) e) (runFuel kayo_all_direct_reads_step __k) = __kayo_fn_direct_reads_fuel __k e := by
  unfold KayoProg.run
  rw [direct_reads_request_eval]
  cases __kayo_fn_direct_reads_fuel __k e <;> rfl


theorem pipe_target_reads_zero (target : KExpr) :
    __kayo_fn_pipe_target_reads_fuel 0 target = .timeout := rfl

theorem pipe_target_reads_raw_succ (__k : Nat) (target : KExpr) :
    runFuel kayo_all_direct_reads_step (__k + 1) (.call_pipe_target_reads target) =
      tagOutcome kayo_all_direct_readsOut.ret_pipe_target_reads (KayoProg.run (__kayo_body_pipe_target_reads target) (runFuel kayo_all_direct_reads_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pipe_target_reads target) (runFuel kayo_all_direct_reads_step __k) kayo_all_direct_readsOut.ret_pipe_target_reads

theorem pipe_target_reads_succ (__k : Nat) (target : KExpr) :
    __kayo_fn_pipe_target_reads_fuel (__k + 1) target = KayoProg.run (__kayo_body_pipe_target_reads target) (runFuel kayo_all_direct_reads_step __k) := by
  unfold __kayo_fn_pipe_target_reads_fuel
  rw [pipe_target_reads_raw_succ]
  cases KayoProg.run (__kayo_body_pipe_target_reads target) (runFuel kayo_all_direct_reads_step __k) <;> rfl

theorem pipe_target_reads_dispatch (__k : Nat) (target : KExpr) :
    runFuel kayo_all_direct_reads_step __k (.call_pipe_target_reads target) = tagOutcome kayo_all_direct_readsOut.ret_pipe_target_reads (__kayo_fn_pipe_target_reads_fuel __k target) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pipe_target_reads_raw_succ, pipe_target_reads_succ]

theorem pipe_target_reads_return_tag (__k : Nat) (target : KExpr) (__out : kayo_all_direct_readsOut)
    (__h : runFuel kayo_all_direct_reads_step __k (.call_pipe_target_reads target) = .ok __out) :
    ∃ __v : (List String), __out = .ret_pipe_target_reads __v ∧ __kayo_fn_pipe_target_reads_fuel __k target = .ok __v := by
  rw [pipe_target_reads_dispatch] at __h
  cases __r : __kayo_fn_pipe_target_reads_fuel __k target <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pipe_target_reads_request_eval {ε : Type} (__k : Nat) (target : KExpr) :
    KayoProg.eval (__kayo_req_pipe_target_reads (ε := ε) target) (runFuel kayo_all_direct_reads_step __k) =
      match __kayo_fn_pipe_target_reads_fuel __k target with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pipe_target_reads KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pipe_target_reads_dispatch]
  cases __kayo_fn_pipe_target_reads_fuel __k target <;> rfl

theorem pipe_target_reads_request_run (__k : Nat) (target : KExpr) :
    KayoProg.run (__kayo_req_pipe_target_reads (ε := Empty) target) (runFuel kayo_all_direct_reads_step __k) = __kayo_fn_pipe_target_reads_fuel __k target := by
  unfold KayoProg.run
  rw [pipe_target_reads_request_eval]
  cases __kayo_fn_pipe_target_reads_fuel __k target <;> rfl


theorem check_productions_zero (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_productions_fuel 0 ds env = .timeout := rfl

theorem check_productions_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_productions_step (__k + 1) (.call_check_productions ds env) =
      tagOutcome kayo_check_productionsOut.ret_check_productions (KayoProg.run (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k) kayo_check_productionsOut.ret_check_productions

theorem check_productions_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_productions_fuel (__k + 1) ds env = KayoProg.run (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k) := by
  unfold __kayo_fn_check_productions_fuel
  rw [check_productions_raw_succ]
  cases KayoProg.run (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k) <;> rfl

theorem check_productions_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_productions_step __k (.call_check_productions ds env) = tagOutcome kayo_check_productionsOut.ret_check_productions (__kayo_fn_check_productions_fuel __k ds env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_productions_raw_succ, check_productions_succ]

theorem check_productions_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (__out : kayo_check_productionsOut)
    (__h : runFuel kayo_check_productions_step __k (.call_check_productions ds env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_productions __v ∧ __kayo_fn_check_productions_fuel __k ds env = .ok __v := by
  rw [check_productions_dispatch] at __h
  cases __r : __kayo_fn_check_productions_fuel __k ds env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_productions_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_productions (ε := ε) ds env) (runFuel kayo_check_productions_step __k) =
      match __kayo_fn_check_productions_fuel __k ds env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_productions KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_productions_dispatch]
  cases __kayo_fn_check_productions_fuel __k ds env <;> rfl

theorem check_productions_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_productions (ε := Empty) ds env) (runFuel kayo_check_productions_step __k) = __kayo_fn_check_productions_fuel __k ds env := by
  unfold KayoProg.run
  rw [check_productions_request_eval]
  cases __kayo_fn_check_productions_fuel __k ds env <;> rfl


end KayoSpec
