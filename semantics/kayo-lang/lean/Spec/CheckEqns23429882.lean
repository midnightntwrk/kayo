module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem match_useful_zero (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel 0 rows q env = .timeout := rfl

theorem match_useful_raw_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step (__k + 1) (.call_match_useful rows q env) =
      tagOutcome kayo_match_usefulOut.ret_match_useful (KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) kayo_match_usefulOut.ret_match_useful

theorem match_useful_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel (__k + 1) rows q env = KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) := by
  unfold __kayo_fn_match_useful_fuel
  rw [match_useful_raw_succ]
  cases KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) <;> rfl

theorem match_useful_dispatch (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step __k (.call_match_useful rows q env) = tagOutcome kayo_match_usefulOut.ret_match_useful (__kayo_fn_match_useful_fuel __k rows q env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_useful_raw_succ, match_useful_succ]

theorem match_useful_return_tag (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) (__out : kayo_match_usefulOut)
    (__h : runFuel kayo_match_useful_step __k (.call_match_useful rows q env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_match_useful __v ∧ __kayo_fn_match_useful_fuel __k rows q env = .ok __v := by
  rw [match_useful_dispatch] at __h
  cases __r : __kayo_fn_match_useful_fuel __k rows q env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_useful_request_eval {ε : Type} (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_match_useful (ε := ε) rows q env) (runFuel kayo_match_useful_step __k) =
      match __kayo_fn_match_useful_fuel __k rows q env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_useful_dispatch]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl

theorem match_useful_request_run (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_match_useful (ε := Empty) rows q env) (runFuel kayo_match_useful_step __k) = __kayo_fn_match_useful_fuel __k rows q env := by
  unfold KayoProg.run
  rw [match_useful_request_eval]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl


theorem any_head_useful_zero (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel 0 hs rows qs env = .timeout := rfl

theorem any_head_useful_raw_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step (__k + 1) (.call_any_head_useful hs rows qs env) =
      tagOutcome kayo_match_usefulOut.ret_any_head_useful (KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) kayo_match_usefulOut.ret_any_head_useful

theorem any_head_useful_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel (__k + 1) hs rows qs env = KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) := by
  unfold __kayo_fn_any_head_useful_fuel
  rw [any_head_useful_raw_succ]
  cases KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) <;> rfl

theorem any_head_useful_dispatch (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step __k (.call_any_head_useful hs rows qs env) = tagOutcome kayo_match_usefulOut.ret_any_head_useful (__kayo_fn_any_head_useful_fuel __k hs rows qs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [any_head_useful_raw_succ, any_head_useful_succ]

theorem any_head_useful_return_tag (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) (__out : kayo_match_usefulOut)
    (__h : runFuel kayo_match_useful_step __k (.call_any_head_useful hs rows qs env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_any_head_useful __v ∧ __kayo_fn_any_head_useful_fuel __k hs rows qs env = .ok __v := by
  rw [any_head_useful_dispatch] at __h
  cases __r : __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem any_head_useful_request_eval {ε : Type} (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_any_head_useful (ε := ε) hs rows qs env) (runFuel kayo_match_useful_step __k) =
      match __kayo_fn_any_head_useful_fuel __k hs rows qs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_any_head_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, any_head_useful_dispatch]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl

theorem any_head_useful_request_run (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_any_head_useful (ε := Empty) hs rows qs env) (runFuel kayo_match_useful_step __k) = __kayo_fn_any_head_useful_fuel __k hs rows qs env := by
  unfold KayoProg.run
  rw [any_head_useful_request_eval]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl


theorem exprs_move_var_zero (es : (List KExpr)) (x : String) :
    __kayo_fn_exprs_move_var_fuel 0 es x = .timeout := rfl

theorem exprs_move_var_raw_succ (__k : Nat) (es : (List KExpr)) (x : String) :
    runFuel kayo_exprs_move_var_step (__k + 1) (.call_exprs_move_var es x) =
      tagOutcome kayo_exprs_move_varOut.ret_exprs_move_var (KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k) kayo_exprs_move_varOut.ret_exprs_move_var

theorem exprs_move_var_succ (__k : Nat) (es : (List KExpr)) (x : String) :
    __kayo_fn_exprs_move_var_fuel (__k + 1) es x = KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k) := by
  unfold __kayo_fn_exprs_move_var_fuel
  rw [exprs_move_var_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k) <;> rfl

theorem exprs_move_var_dispatch (__k : Nat) (es : (List KExpr)) (x : String) :
    runFuel kayo_exprs_move_var_step __k (.call_exprs_move_var es x) = tagOutcome kayo_exprs_move_varOut.ret_exprs_move_var (__kayo_fn_exprs_move_var_fuel __k es x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_move_var_raw_succ, exprs_move_var_succ]

theorem exprs_move_var_return_tag (__k : Nat) (es : (List KExpr)) (x : String) (__out : kayo_exprs_move_varOut)
    (__h : runFuel kayo_exprs_move_var_step __k (.call_exprs_move_var es x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_exprs_move_var __v ∧ __kayo_fn_exprs_move_var_fuel __k es x = .ok __v := by
  rw [exprs_move_var_dispatch] at __h
  cases __r : __kayo_fn_exprs_move_var_fuel __k es x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_move_var_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (x : String) :
    KayoProg.eval (__kayo_req_exprs_move_var (ε := ε) es x) (runFuel kayo_exprs_move_var_step __k) =
      match __kayo_fn_exprs_move_var_fuel __k es x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_move_var KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_move_var_dispatch]
  cases __kayo_fn_exprs_move_var_fuel __k es x <;> rfl

theorem exprs_move_var_request_run (__k : Nat) (es : (List KExpr)) (x : String) :
    KayoProg.run (__kayo_req_exprs_move_var (ε := Empty) es x) (runFuel kayo_exprs_move_var_step __k) = __kayo_fn_exprs_move_var_fuel __k es x := by
  unfold KayoProg.run
  rw [exprs_move_var_request_eval]
  cases __kayo_fn_exprs_move_var_fuel __k es x <;> rfl


theorem expr_moves_var_zero (e : KExpr) (x : String) :
    __kayo_fn_expr_moves_var_fuel 0 e x = .timeout := rfl

theorem expr_moves_var_raw_succ (__k : Nat) (e : KExpr) (x : String) :
    runFuel kayo_exprs_move_var_step (__k + 1) (.call_expr_moves_var e x) =
      tagOutcome kayo_exprs_move_varOut.ret_expr_moves_var (KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k) kayo_exprs_move_varOut.ret_expr_moves_var

theorem expr_moves_var_succ (__k : Nat) (e : KExpr) (x : String) :
    __kayo_fn_expr_moves_var_fuel (__k + 1) e x = KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k) := by
  unfold __kayo_fn_expr_moves_var_fuel
  rw [expr_moves_var_raw_succ]
  cases KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k) <;> rfl

theorem expr_moves_var_dispatch (__k : Nat) (e : KExpr) (x : String) :
    runFuel kayo_exprs_move_var_step __k (.call_expr_moves_var e x) = tagOutcome kayo_exprs_move_varOut.ret_expr_moves_var (__kayo_fn_expr_moves_var_fuel __k e x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_moves_var_raw_succ, expr_moves_var_succ]

theorem expr_moves_var_return_tag (__k : Nat) (e : KExpr) (x : String) (__out : kayo_exprs_move_varOut)
    (__h : runFuel kayo_exprs_move_var_step __k (.call_expr_moves_var e x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_expr_moves_var __v ∧ __kayo_fn_expr_moves_var_fuel __k e x = .ok __v := by
  rw [expr_moves_var_dispatch] at __h
  cases __r : __kayo_fn_expr_moves_var_fuel __k e x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_moves_var_request_eval {ε : Type} (__k : Nat) (e : KExpr) (x : String) :
    KayoProg.eval (__kayo_req_expr_moves_var (ε := ε) e x) (runFuel kayo_exprs_move_var_step __k) =
      match __kayo_fn_expr_moves_var_fuel __k e x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_moves_var KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_moves_var_dispatch]
  cases __kayo_fn_expr_moves_var_fuel __k e x <;> rfl

theorem expr_moves_var_request_run (__k : Nat) (e : KExpr) (x : String) :
    KayoProg.run (__kayo_req_expr_moves_var (ε := Empty) e x) (runFuel kayo_exprs_move_var_step __k) = __kayo_fn_expr_moves_var_fuel __k e x := by
  unfold KayoProg.run
  rw [expr_moves_var_request_eval]
  cases __kayo_fn_expr_moves_var_fuel __k e x <;> rfl


end KayoSpec
