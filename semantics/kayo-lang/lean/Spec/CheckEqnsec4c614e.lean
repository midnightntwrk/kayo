module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem any_head_useful_zero (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel 0 hs rows qs env = .timeout := rfl

theorem any_head_useful_raw_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step (__k + 1) (.call_any_head_useful hs rows qs env) =
      tagOutcome kayo_any_head_usefulOut.ret_any_head_useful (KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k) kayo_any_head_usefulOut.ret_any_head_useful

theorem any_head_useful_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel (__k + 1) hs rows qs env = KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k) := by
  unfold __kayo_fn_any_head_useful_fuel
  rw [any_head_useful_raw_succ]
  cases KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k) <;> rfl

theorem any_head_useful_dispatch (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step __k (.call_any_head_useful hs rows qs env) = tagOutcome kayo_any_head_usefulOut.ret_any_head_useful (__kayo_fn_any_head_useful_fuel __k hs rows qs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [any_head_useful_raw_succ, any_head_useful_succ]

theorem any_head_useful_return_tag (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) (__out : kayo_any_head_usefulOut)
    (__h : runFuel kayo_any_head_useful_step __k (.call_any_head_useful hs rows qs env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_any_head_useful __v ∧ __kayo_fn_any_head_useful_fuel __k hs rows qs env = .ok __v := by
  rw [any_head_useful_dispatch] at __h
  cases __r : __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem any_head_useful_request_eval {ε : Type} (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_any_head_useful (ε := ε) hs rows qs env) (runFuel kayo_any_head_useful_step __k) =
      match __kayo_fn_any_head_useful_fuel __k hs rows qs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_any_head_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, any_head_useful_dispatch]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl

theorem any_head_useful_request_run (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_any_head_useful (ε := Empty) hs rows qs env) (runFuel kayo_any_head_useful_step __k) = __kayo_fn_any_head_useful_fuel __k hs rows qs env := by
  unfold KayoProg.run
  rw [any_head_useful_request_eval]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl


theorem match_useful_zero (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel 0 rows q env = .timeout := rfl

theorem match_useful_raw_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step (__k + 1) (.call_match_useful rows q env) =
      tagOutcome kayo_any_head_usefulOut.ret_match_useful (KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k) kayo_any_head_usefulOut.ret_match_useful

theorem match_useful_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel (__k + 1) rows q env = KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k) := by
  unfold __kayo_fn_match_useful_fuel
  rw [match_useful_raw_succ]
  cases KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k) <;> rfl

theorem match_useful_dispatch (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step __k (.call_match_useful rows q env) = tagOutcome kayo_any_head_usefulOut.ret_match_useful (__kayo_fn_match_useful_fuel __k rows q env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_useful_raw_succ, match_useful_succ]

theorem match_useful_return_tag (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) (__out : kayo_any_head_usefulOut)
    (__h : runFuel kayo_any_head_useful_step __k (.call_match_useful rows q env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_match_useful __v ∧ __kayo_fn_match_useful_fuel __k rows q env = .ok __v := by
  rw [match_useful_dispatch] at __h
  cases __r : __kayo_fn_match_useful_fuel __k rows q env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_useful_request_eval {ε : Type} (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_match_useful (ε := ε) rows q env) (runFuel kayo_any_head_useful_step __k) =
      match __kayo_fn_match_useful_fuel __k rows q env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_useful_dispatch]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl

theorem match_useful_request_run (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_match_useful (ε := Empty) rows q env) (runFuel kayo_any_head_useful_step __k) = __kayo_fn_match_useful_fuel __k rows q env := by
  unfold KayoProg.run
  rw [match_useful_request_eval]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl


theorem expr_calls_zero (e : KExpr) :
    __kayo_fn_expr_calls_fuel 0 e = .timeout := rfl

theorem expr_calls_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_expr_calls_step (__k + 1) (.call_expr_calls e) =
      tagOutcome kayo_expr_callsOut.ret_expr_calls (KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) kayo_expr_callsOut.ret_expr_calls

theorem expr_calls_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_expr_calls_fuel (__k + 1) e = KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) := by
  unfold __kayo_fn_expr_calls_fuel
  rw [expr_calls_raw_succ]
  cases KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) <;> rfl

theorem expr_calls_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_expr_calls_step __k (.call_expr_calls e) = tagOutcome kayo_expr_callsOut.ret_expr_calls (__kayo_fn_expr_calls_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_calls_raw_succ, expr_calls_succ]

theorem expr_calls_return_tag (__k : Nat) (e : KExpr) (__out : kayo_expr_callsOut)
    (__h : runFuel kayo_expr_calls_step __k (.call_expr_calls e) = .ok __out) :
    ∃ __v : (List String), __out = .ret_expr_calls __v ∧ __kayo_fn_expr_calls_fuel __k e = .ok __v := by
  rw [expr_calls_dispatch] at __h
  cases __r : __kayo_fn_expr_calls_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_calls_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_expr_calls (ε := ε) e) (runFuel kayo_expr_calls_step __k) =
      match __kayo_fn_expr_calls_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_calls_dispatch]
  cases __kayo_fn_expr_calls_fuel __k e <;> rfl

theorem expr_calls_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_expr_calls (ε := Empty) e) (runFuel kayo_expr_calls_step __k) = __kayo_fn_expr_calls_fuel __k e := by
  unfold KayoProg.run
  rw [expr_calls_request_eval]
  cases __kayo_fn_expr_calls_fuel __k e <;> rfl


theorem exprs_calls_zero (es : (List KExpr)) :
    __kayo_fn_exprs_calls_fuel 0 es = .timeout := rfl

theorem exprs_calls_raw_succ (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_expr_calls_step (__k + 1) (.call_exprs_calls es) =
      tagOutcome kayo_expr_callsOut.ret_exprs_calls (KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) kayo_expr_callsOut.ret_exprs_calls

theorem exprs_calls_succ (__k : Nat) (es : (List KExpr)) :
    __kayo_fn_exprs_calls_fuel (__k + 1) es = KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) := by
  unfold __kayo_fn_exprs_calls_fuel
  rw [exprs_calls_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) <;> rfl

theorem exprs_calls_dispatch (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_expr_calls_step __k (.call_exprs_calls es) = tagOutcome kayo_expr_callsOut.ret_exprs_calls (__kayo_fn_exprs_calls_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_calls_raw_succ, exprs_calls_succ]

theorem exprs_calls_return_tag (__k : Nat) (es : (List KExpr)) (__out : kayo_expr_callsOut)
    (__h : runFuel kayo_expr_calls_step __k (.call_exprs_calls es) = .ok __out) :
    ∃ __v : (List String), __out = .ret_exprs_calls __v ∧ __kayo_fn_exprs_calls_fuel __k es = .ok __v := by
  rw [exprs_calls_dispatch] at __h
  cases __r : __kayo_fn_exprs_calls_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_calls_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_exprs_calls (ε := ε) es) (runFuel kayo_expr_calls_step __k) =
      match __kayo_fn_exprs_calls_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_calls_dispatch]
  cases __kayo_fn_exprs_calls_fuel __k es <;> rfl

theorem exprs_calls_request_run (__k : Nat) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_exprs_calls (ε := Empty) es) (runFuel kayo_expr_calls_step __k) = __kayo_fn_exprs_calls_fuel __k es := by
  unfold KayoProg.run
  rw [exprs_calls_request_eval]
  cases __kayo_fn_exprs_calls_fuel __k es <;> rfl


end KayoSpec
