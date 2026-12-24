module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem binder_body_zero (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    __kayo_fn_binder_body_fuel 0 env n t x = .timeout := rfl

theorem binder_body_raw_succ (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    runFuel kayo_binder_body_step (__k + 1) (.call_binder_body env n t x) =
      tagOutcome kayo_binder_bodyOut.ret_binder_body (KayoProg.run (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k) kayo_binder_bodyOut.ret_binder_body

theorem binder_body_succ (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    __kayo_fn_binder_body_fuel (__k + 1) env n t x = KayoProg.run (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k) := by
  unfold __kayo_fn_binder_body_fuel
  rw [binder_body_raw_succ]
  cases KayoProg.run (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k) <;> rfl

theorem binder_body_dispatch (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    runFuel kayo_binder_body_step __k (.call_binder_body env n t x) = tagOutcome kayo_binder_bodyOut.ret_binder_body (__kayo_fn_binder_body_fuel __k env n t x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [binder_body_raw_succ, binder_body_succ]

theorem binder_body_return_tag (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) (__out : kayo_binder_bodyOut)
    (__h : runFuel kayo_binder_body_step __k (.call_binder_body env n t x) = .ok __out) :
    ∃ __v : (String × KorePattern), __out = .ret_binder_body __v ∧ __kayo_fn_binder_body_fuel __k env n t x = .ok __v := by
  rw [binder_body_dispatch] at __h
  cases __r : __kayo_fn_binder_body_fuel __k env n t x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem binder_body_request_eval {ε : Type} (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    KayoProg.eval (__kayo_req_binder_body (ε := ε) env n t x) (runFuel kayo_binder_body_step __k) =
      match __kayo_fn_binder_body_fuel __k env n t x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_binder_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, binder_body_dispatch]
  cases __kayo_fn_binder_body_fuel __k env n t x <;> rfl

theorem binder_body_request_run (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    KayoProg.run (__kayo_req_binder_body (ε := Empty) env n t x) (runFuel kayo_binder_body_step __k) = __kayo_fn_binder_body_fuel __k env n t x := by
  unfold KayoProg.run
  rw [binder_body_request_eval]
  cases __kayo_fn_binder_body_fuel __k env n t x <;> rfl


theorem replace_vars_zero (env : (KayoMap String KorePattern)) (p : KorePattern) :
    __kayo_fn_replace_vars_fuel 0 env p = .timeout := rfl

theorem replace_vars_raw_succ (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    runFuel kayo_binder_body_step (__k + 1) (.call_replace_vars env p) =
      tagOutcome kayo_binder_bodyOut.ret_replace_vars (KayoProg.run (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k) kayo_binder_bodyOut.ret_replace_vars

theorem replace_vars_succ (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    __kayo_fn_replace_vars_fuel (__k + 1) env p = KayoProg.run (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k) := by
  unfold __kayo_fn_replace_vars_fuel
  rw [replace_vars_raw_succ]
  cases KayoProg.run (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k) <;> rfl

theorem replace_vars_dispatch (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    runFuel kayo_binder_body_step __k (.call_replace_vars env p) = tagOutcome kayo_binder_bodyOut.ret_replace_vars (__kayo_fn_replace_vars_fuel __k env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replace_vars_raw_succ, replace_vars_succ]

theorem replace_vars_return_tag (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) (__out : kayo_binder_bodyOut)
    (__h : runFuel kayo_binder_body_step __k (.call_replace_vars env p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_replace_vars __v ∧ __kayo_fn_replace_vars_fuel __k env p = .ok __v := by
  rw [replace_vars_dispatch] at __h
  cases __r : __kayo_fn_replace_vars_fuel __k env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replace_vars_request_eval {ε : Type} (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_replace_vars (ε := ε) env p) (runFuel kayo_binder_body_step __k) =
      match __kayo_fn_replace_vars_fuel __k env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replace_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replace_vars_dispatch]
  cases __kayo_fn_replace_vars_fuel __k env p <;> rfl

theorem replace_vars_request_run (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_replace_vars (ε := Empty) env p) (runFuel kayo_binder_body_step __k) = __kayo_fn_replace_vars_fuel __k env p := by
  unfold KayoProg.run
  rw [replace_vars_request_eval]
  cases __kayo_fn_replace_vars_fuel __k env p <;> rfl


end KayoSpec
