import Spec.EvalBase

open KayoSpec
namespace KayoLangProofs

abbrev Bindings := KayoMap String KVal

theorem wildcard (v : KVal) (env : Bindings) :
    __kayo_fn_match_pat .Wild v env = .ok (some env) := by
  rfl

theorem fresh_var (x : String) (v : KVal) (env : Bindings) (fresh : env.get x = none) :
    __kayo_fn_match_pat (.Var x) v env = .ok (some (env.insert x v)) := by
  unfold __kayo_fn_match_pat __kayo_fn_match_pat_fuel
  rw [show defaultFuel = 4095 + 1 from rfl, runFuel]
  simp only [kayo_match_tuple_pat_step, kayo_match_tuple_pat_body, __kayo_body_match_pat,
    KayoProg.run, KayoProg.eval_bind, KayoProg.eval_finish, KayoProg.eval,
    Bind.bind, pure, fresh]
  rfl

theorem get_insert (x : String) (v : KVal) (env : Bindings) : (env.insert x v).get x = some v := by
  cases env with
  | mk entries =>
    induction entries with
    | nil => simp [KayoMap.insert, KayoMap.insert.go, KayoMap.get]
    | cons p ps ih =>
      rcases p with ⟨k, val⟩
      simp only [KayoMap.insert, KayoMap.insert.go, KayoMap.get] at *
      by_cases e : x = k
      · simp [e]
      · cases KayoKeyOrd.kLt x k <;> simp [e, Ne.symm e, ih]

theorem repeated_var (x : String) (a b : KVal) (env : Bindings) (fresh : env.get x = none) :
    (∃ out, __kayo_fn_match_pat (.Tuple (.Var x) (.Single (.Var x))) (.Tuple a b) env =
      .ok (some out)) ↔ __kayo_fn_vals_eq a b = .ok true := by
  unfold __kayo_fn_match_pat __kayo_fn_match_pat_fuel
  rw [show defaultFuel = (4092 : Nat).succ.succ.succ.succ from rfl]
  generalize (4092 : Nat) = n
  have step (i : Nat) (p : kayo_match_tuple_patIn) :
      runFuel kayo_match_tuple_pat_step i.succ p =
      (kayo_match_tuple_pat_body p).run (runFuel kayo_match_tuple_pat_step i) := rfl
  simp only [↓step, ↓kayo_match_tuple_pat_body, ↓__kayo_body_match_pat,
    __kayo_body_match_tuple_pat, __kayo_fn_pat_list_vec, List.nil_append, List.cons_append,
    KayoProg.run, KayoProg.eval_bind, KayoProg.eval_finish, KayoProg.eval_request,
    KayoProg.eval_opt, KayoProg.eval_lift, KayoProg.eval, Bind.bind, pure, fresh, get_insert]
  cases __kayo_fn_vals_eq a b with
  | ok v => cases v <;> simp [Outcome.bind, KayoProg.eval]
  | _ => simp [Outcome.bind]

end KayoLangProofs
