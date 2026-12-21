import Spec.EvalBaseEqns

open KayoSpec
namespace KayoLangProofs

abbrev Bindings := KayoMap String KVal

theorem wildcard (v : KVal) (env : Bindings) :
    __kayo_fn_match_pat .Wild v env = .ok (some env) := by
  obtain ⟨k, hk⟩ := defaultFuel_succ
  unfold __kayo_fn_match_pat
  rw [hk, match_pat_Wild]

theorem fresh_var (x : String) (v : KVal) (env : Bindings) (fresh : env.get x = none) :
    __kayo_fn_match_pat (.Var x) v env = .ok (some (env.insert x v)) := by
  obtain ⟨k, hk⟩ := defaultFuel_succ
  unfold __kayo_fn_match_pat
  rw [hk, match_pat_Var_fresh k x v env fresh]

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
  obtain ⟨k, hk⟩ := defaultFuel_four
  unfold __kayo_fn_match_pat
  rw [hk, match_pat_Tuple]
  simp only [__kayo_fn_pat_list_vec]
  rw [match_tuple_pat_pair, match_pat_Var_fresh (k + 1) x a env fresh]
  simp only [Bind.bind, Outcome.bind]
  rw [match_tuple_pat_single, match_pat_Var_bound k x b a (env.insert x a) (get_insert x a env)]
  cases __kayo_fn_vals_eq a b with
  | ok same => cases same <;> simp [Bind.bind, Outcome.bind, pure]
  | _ => simp [Bind.bind, Outcome.bind]

end KayoLangProofs
