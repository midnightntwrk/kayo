module
public import Spec.EvalBase
public import Spec.HelpersEqns
public import Spec.KayoRegexRegexEqns
public import Spec.EvalBaseEqns534c6214
public import Spec.EvalBaseEqnsdf0cd8b0
public import Spec.EvalBaseEqns7cdaa3b0
public import Spec.EvalBaseEqns282bd3ff
public import Spec.EvalBaseEqnsad5df51a
public import Spec.EvalBaseEqns37935842
public import Spec.EvalBaseEqns4f7e4507
public import Spec.EvalBaseEqns0077bde6
public import Spec.EvalBaseEqns8db06f01
public import Spec.EvalBaseEqns8e1b7bc5
public import Spec.EvalBaseEqns96fcbdcc
public import Spec.EvalBaseEqns236fd5b1
public import Spec.EvalBaseEqnse6fd755f

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem vals_eq_U256Val_Int (k : Nat) (a : KayoU256) (w : KWidth) (n : Int) :
    __kayo_fn_vals_eq_fuel (k + 1) (.U256Val a) (.Int w n) =
      .ok (if n ≥ 0 then Int.ofNat a.val == n else false) := by
  rw [vals_eq_succ]
  simp only [__kayo_body_vals_eq, decide_eq_true_eq]
  split <;> rfl

theorem vals_eq_Int_U256Val (k : Nat) (a : KayoU256) (w : KWidth) (n : Int) :
    __kayo_fn_vals_eq_fuel (k + 1) (.Int w n) (.U256Val a) =
      .ok (if n ≥ 0 then n == Int.ofNat a.val else false) := by
  rw [vals_eq_succ]
  simp only [__kayo_body_vals_eq, decide_eq_true_eq]
  split <;> rfl

theorem match_pat_Wild (k : Nat) (v : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_pat_fuel (k + 1) .Wild v env = .ok (some env) := by
  rw [match_pat_succ]
  rfl

theorem match_pat_Var_fresh (k : Nat) (x : String) (v : KVal) (env : KayoMap String KVal)
    (fresh : env.get x = none) :
    __kayo_fn_match_pat_fuel (k + 1) (.Var x) v env = .ok (some (env.insert x v)) := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, fresh]
  rfl

theorem match_pat_Var_bound (k : Nat) (x : String) (v old : KVal) (env : KayoMap String KVal)
    (bound : env.get x = some old) :
    __kayo_fn_match_pat_fuel (k + 1) (.Var x) v env =
      (do let same ← __kayo_fn_vals_eq old v; pure (if same then some env else none)) := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, bound]
  cases __kayo_fn_vals_eq old v with
  | ok b => cases b <;> rfl
  | _ => rfl

theorem match_pat_Tuple (k : Nat) (p : KPat) (ps : KPatList) (v : KVal)
    (env : KayoMap String KVal) :
    __kayo_fn_match_pat_fuel (k + 1) (.Tuple p ps) v env =
      __kayo_fn_match_tuple_pat_fuel k (p :: __kayo_fn_pat_list_vec ps) v env := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, List.cons_append, List.nil_append, KayoBody.finish,
    KayoProg.run_finish, match_tuple_pat_request_eval]
  cases __kayo_fn_match_tuple_pat_fuel k (p :: __kayo_fn_pat_list_vec ps) v env <;> rfl

theorem match_tuple_pat_single (k : Nat) (p : KPat) (v : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_tuple_pat_fuel (k + 1) [p] v env = __kayo_fn_match_pat_fuel k p v env := by
  rw [match_tuple_pat_succ]
  simp only [__kayo_body_match_tuple_pat, KayoBody.finish, KayoProg.run_finish, match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel k p v env <;> rfl

theorem match_tuple_pat_pair (k : Nat) (p q : KPat) (a b : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_tuple_pat_fuel (k + 1) [p, q] (.Tuple a b) env =
      (do match ← __kayo_fn_match_pat_fuel k p a env with
          | none => pure none
          | some e => __kayo_fn_match_tuple_pat_fuel k [q] b e) := by
  rw [match_tuple_pat_succ]
  simp only [__kayo_body_match_tuple_pat, KayoBody.finish, KayoProg.run_finish,
    KayoProg.eval_bind_op, match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel k p a env with
  | ok opt =>
    cases opt with
    | none => rfl
    | some e =>
      simp only [KayoBody.opt, KayoProg.eval_opt, match_tuple_pat_request_eval, Bind.bind, Outcome.bind]
      cases __kayo_fn_match_tuple_pat_fuel k [q] b e <;> rfl
  | _ => rfl

end KayoSpec
