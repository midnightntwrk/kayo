module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem match_all_zero (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_all_fuel 0 th env p t = .timeout := rfl

theorem match_all_raw_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_match_all_step (__k + 1) (.call_match_all th env p t) =
      tagOutcome kayo_match_allOut.ret_match_all (KayoProg.run (__kayo_body_match_all th env p t) (runFuel kayo_match_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_all th env p t) (runFuel kayo_match_all_step __k) kayo_match_allOut.ret_match_all

theorem match_all_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_all_fuel (__k + 1) th env p t = KayoProg.run (__kayo_body_match_all th env p t) (runFuel kayo_match_all_step __k) := by
  unfold __kayo_fn_match_all_fuel
  rw [match_all_raw_succ]
  cases KayoProg.run (__kayo_body_match_all th env p t) (runFuel kayo_match_all_step __k) <;> rfl

theorem match_all_dispatch (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_match_all_step __k (.call_match_all th env p t) = tagOutcome kayo_match_allOut.ret_match_all (__kayo_fn_match_all_fuel __k th env p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_all_raw_succ, match_all_succ]

theorem match_all_return_tag (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (__out : kayo_match_allOut)
    (__h : runFuel kayo_match_all_step __k (.call_match_all th env p t) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_all __v ∧ __kayo_fn_match_all_fuel __k th env p t = .ok __v := by
  rw [match_all_dispatch] at __h
  cases __r : __kayo_fn_match_all_fuel __k th env p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_all_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_match_all (ε := ε) th env p t) (runFuel kayo_match_all_step __k) =
      match __kayo_fn_match_all_fuel __k th env p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_all_dispatch]
  cases __kayo_fn_match_all_fuel __k th env p t <;> rfl

theorem match_all_request_run (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_match_all (ε := Empty) th env p t) (runFuel kayo_match_all_step __k) = __kayo_fn_match_all_fuel __k th env p t := by
  unfold KayoProg.run
  rw [match_all_request_eval]
  cases __kayo_fn_match_all_fuel __k th env p t <;> rfl


theorem other_cast_zero (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_other_cast_fuel 0 th ps qs ts = .timeout := rfl

theorem other_cast_raw_succ (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_other_cast_step (__k + 1) (.call_other_cast th ps qs ts) =
      tagOutcome kayo_other_castOut.ret_other_cast (KayoProg.run (__kayo_body_other_cast th ps qs ts) (runFuel kayo_other_cast_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_other_cast th ps qs ts) (runFuel kayo_other_cast_step __k) kayo_other_castOut.ret_other_cast

theorem other_cast_succ (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_other_cast_fuel (__k + 1) th ps qs ts = KayoProg.run (__kayo_body_other_cast th ps qs ts) (runFuel kayo_other_cast_step __k) := by
  unfold __kayo_fn_other_cast_fuel
  rw [other_cast_raw_succ]
  cases KayoProg.run (__kayo_body_other_cast th ps qs ts) (runFuel kayo_other_cast_step __k) <;> rfl

theorem other_cast_dispatch (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_other_cast_step __k (.call_other_cast th ps qs ts) = tagOutcome kayo_other_castOut.ret_other_cast (__kayo_fn_other_cast_fuel __k th ps qs ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [other_cast_raw_succ, other_cast_succ]

theorem other_cast_return_tag (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) (__out : kayo_other_castOut)
    (__h : runFuel kayo_other_cast_step __k (.call_other_cast th ps qs ts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_other_cast __v ∧ __kayo_fn_other_cast_fuel __k th ps qs ts = .ok __v := by
  rw [other_cast_dispatch] at __h
  cases __r : __kayo_fn_other_cast_fuel __k th ps qs ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem other_cast_request_eval {ε : Type} (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_other_cast (ε := ε) th ps qs ts) (runFuel kayo_other_cast_step __k) =
      match __kayo_fn_other_cast_fuel __k th ps qs ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_other_cast KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, other_cast_dispatch]
  cases __kayo_fn_other_cast_fuel __k th ps qs ts <;> rfl

theorem other_cast_request_run (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.run (__kayo_req_other_cast (ε := Empty) th ps qs ts) (runFuel kayo_other_cast_step __k) = __kayo_fn_other_cast_fuel __k th ps qs ts := by
  unfold KayoProg.run
  rw [other_cast_request_eval]
  cases __kayo_fn_other_cast_fuel __k th ps qs ts <;> rfl


theorem match_sort_zero (env : Env) (p : KoreSort) (t : KoreSort) :
    __kayo_fn_match_sort_fuel 0 env p t = .timeout := rfl

theorem match_sort_raw_succ (__k : Nat) (env : Env) (p : KoreSort) (t : KoreSort) :
    runFuel kayo_match_sort_step (__k + 1) (.call_match_sort env p t) =
      tagOutcome kayo_match_sortOut.ret_match_sort (KayoProg.run (__kayo_body_match_sort env p t) (runFuel kayo_match_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_sort env p t) (runFuel kayo_match_sort_step __k) kayo_match_sortOut.ret_match_sort

theorem match_sort_succ (__k : Nat) (env : Env) (p : KoreSort) (t : KoreSort) :
    __kayo_fn_match_sort_fuel (__k + 1) env p t = KayoProg.run (__kayo_body_match_sort env p t) (runFuel kayo_match_sort_step __k) := by
  unfold __kayo_fn_match_sort_fuel
  rw [match_sort_raw_succ]
  cases KayoProg.run (__kayo_body_match_sort env p t) (runFuel kayo_match_sort_step __k) <;> rfl

theorem match_sort_dispatch (__k : Nat) (env : Env) (p : KoreSort) (t : KoreSort) :
    runFuel kayo_match_sort_step __k (.call_match_sort env p t) = tagOutcome kayo_match_sortOut.ret_match_sort (__kayo_fn_match_sort_fuel __k env p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_sort_raw_succ, match_sort_succ]

theorem match_sort_return_tag (__k : Nat) (env : Env) (p : KoreSort) (t : KoreSort) (__out : kayo_match_sortOut)
    (__h : runFuel kayo_match_sort_step __k (.call_match_sort env p t) = .ok __out) :
    ∃ __v : (Option Env), __out = .ret_match_sort __v ∧ __kayo_fn_match_sort_fuel __k env p t = .ok __v := by
  rw [match_sort_dispatch] at __h
  cases __r : __kayo_fn_match_sort_fuel __k env p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_sort_request_eval {ε : Type} (__k : Nat) (env : Env) (p : KoreSort) (t : KoreSort) :
    KayoProg.eval (__kayo_req_match_sort (ε := ε) env p t) (runFuel kayo_match_sort_step __k) =
      match __kayo_fn_match_sort_fuel __k env p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_sort_dispatch]
  cases __kayo_fn_match_sort_fuel __k env p t <;> rfl

theorem match_sort_request_run (__k : Nat) (env : Env) (p : KoreSort) (t : KoreSort) :
    KayoProg.run (__kayo_req_match_sort (ε := Empty) env p t) (runFuel kayo_match_sort_step __k) = __kayo_fn_match_sort_fuel __k env p t := by
  unfold KayoProg.run
  rw [match_sort_request_eval]
  cases __kayo_fn_match_sort_fuel __k env p t <;> rfl


theorem subst_env_zero (env : Env) (p : KorePattern) :
    __kayo_fn_subst_env_fuel 0 env p = .timeout := rfl

theorem subst_env_raw_succ (__k : Nat) (env : Env) (p : KorePattern) :
    runFuel kayo_subst_env_step (__k + 1) (.call_subst_env env p) =
      tagOutcome kayo_subst_envOut.ret_subst_env (KayoProg.run (__kayo_body_subst_env env p) (runFuel kayo_subst_env_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_subst_env env p) (runFuel kayo_subst_env_step __k) kayo_subst_envOut.ret_subst_env

theorem subst_env_succ (__k : Nat) (env : Env) (p : KorePattern) :
    __kayo_fn_subst_env_fuel (__k + 1) env p = KayoProg.run (__kayo_body_subst_env env p) (runFuel kayo_subst_env_step __k) := by
  unfold __kayo_fn_subst_env_fuel
  rw [subst_env_raw_succ]
  cases KayoProg.run (__kayo_body_subst_env env p) (runFuel kayo_subst_env_step __k) <;> rfl

theorem subst_env_dispatch (__k : Nat) (env : Env) (p : KorePattern) :
    runFuel kayo_subst_env_step __k (.call_subst_env env p) = tagOutcome kayo_subst_envOut.ret_subst_env (__kayo_fn_subst_env_fuel __k env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [subst_env_raw_succ, subst_env_succ]

theorem subst_env_return_tag (__k : Nat) (env : Env) (p : KorePattern) (__out : kayo_subst_envOut)
    (__h : runFuel kayo_subst_env_step __k (.call_subst_env env p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_subst_env __v ∧ __kayo_fn_subst_env_fuel __k env p = .ok __v := by
  rw [subst_env_dispatch] at __h
  cases __r : __kayo_fn_subst_env_fuel __k env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem subst_env_request_eval {ε : Type} (__k : Nat) (env : Env) (p : KorePattern) :
    KayoProg.eval (__kayo_req_subst_env (ε := ε) env p) (runFuel kayo_subst_env_step __k) =
      match __kayo_fn_subst_env_fuel __k env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_subst_env KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, subst_env_dispatch]
  cases __kayo_fn_subst_env_fuel __k env p <;> rfl

theorem subst_env_request_run (__k : Nat) (env : Env) (p : KorePattern) :
    KayoProg.run (__kayo_req_subst_env (ε := Empty) env p) (runFuel kayo_subst_env_step __k) = __kayo_fn_subst_env_fuel __k env p := by
  unfold KayoProg.run
  rw [subst_env_request_eval]
  cases __kayo_fn_subst_env_fuel __k env p <;> rfl


theorem splits_zero (xs : (List KorePattern)) :
    __kayo_fn_splits_fuel 0 xs = .timeout := rfl

theorem splits_raw_succ (__k : Nat) (xs : (List KorePattern)) :
    runFuel kayo_splits_step (__k + 1) (.call_splits xs) =
      tagOutcome kayo_splitsOut.ret_splits (KayoProg.run (__kayo_body_splits xs) (runFuel kayo_splits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_splits xs) (runFuel kayo_splits_step __k) kayo_splitsOut.ret_splits

theorem splits_succ (__k : Nat) (xs : (List KorePattern)) :
    __kayo_fn_splits_fuel (__k + 1) xs = KayoProg.run (__kayo_body_splits xs) (runFuel kayo_splits_step __k) := by
  unfold __kayo_fn_splits_fuel
  rw [splits_raw_succ]
  cases KayoProg.run (__kayo_body_splits xs) (runFuel kayo_splits_step __k) <;> rfl

theorem splits_dispatch (__k : Nat) (xs : (List KorePattern)) :
    runFuel kayo_splits_step __k (.call_splits xs) = tagOutcome kayo_splitsOut.ret_splits (__kayo_fn_splits_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [splits_raw_succ, splits_succ]

theorem splits_return_tag (__k : Nat) (xs : (List KorePattern)) (__out : kayo_splitsOut)
    (__h : runFuel kayo_splits_step __k (.call_splits xs) = .ok __out) :
    ∃ __v : (List ((List KorePattern) × (List KorePattern))), __out = .ret_splits __v ∧ __kayo_fn_splits_fuel __k xs = .ok __v := by
  rw [splits_dispatch] at __h
  cases __r : __kayo_fn_splits_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem splits_request_eval {ε : Type} (__k : Nat) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_splits (ε := ε) xs) (runFuel kayo_splits_step __k) =
      match __kayo_fn_splits_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_splits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, splits_dispatch]
  cases __kayo_fn_splits_fuel __k xs <;> rfl

theorem splits_request_run (__k : Nat) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_splits (ε := Empty) xs) (runFuel kayo_splits_step __k) = __kayo_fn_splits_fuel __k xs := by
  unfold KayoProg.run
  rw [splits_request_eval]
  cases __kayo_fn_splits_fuel __k xs <;> rfl


end KayoSpec
