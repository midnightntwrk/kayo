module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem spans_zero (p : KorePattern) :
    __kayo_fn_spans_fuel 0 p = .timeout := rfl

theorem spans_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_spans_step (__k + 1) (.call_spans p) =
      tagOutcome kayo_spansOut.ret_spans (KayoProg.run (__kayo_body_spans p) (runFuel kayo_spans_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_spans p) (runFuel kayo_spans_step __k) kayo_spansOut.ret_spans

theorem spans_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_spans_fuel (__k + 1) p = KayoProg.run (__kayo_body_spans p) (runFuel kayo_spans_step __k) := by
  unfold __kayo_fn_spans_fuel
  rw [spans_raw_succ]
  cases KayoProg.run (__kayo_body_spans p) (runFuel kayo_spans_step __k) <;> rfl

theorem spans_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_spans_step __k (.call_spans p) = tagOutcome kayo_spansOut.ret_spans (__kayo_fn_spans_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [spans_raw_succ, spans_succ]

theorem spans_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_spansOut)
    (__h : runFuel kayo_spans_step __k (.call_spans p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_spans __v ∧ __kayo_fn_spans_fuel __k p = .ok __v := by
  rw [spans_dispatch] at __h
  cases __r : __kayo_fn_spans_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem spans_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_spans (ε := ε) p) (runFuel kayo_spans_step __k) =
      match __kayo_fn_spans_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_spans KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, spans_dispatch]
  cases __kayo_fn_spans_fuel __k p <;> rfl

theorem spans_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_spans (ε := Empty) p) (runFuel kayo_spans_step __k) = __kayo_fn_spans_fuel __k p := by
  unfold KayoProg.run
  rw [spans_request_eval]
  cases __kayo_fn_spans_fuel __k p <;> rfl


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
