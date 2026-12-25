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

theorem bind_grammar_vars_zip_zero (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    __kayo_fn_bind_grammar_vars_zip_fuel 0 vs ts env untyped = .timeout := rfl

theorem bind_grammar_vars_zip_raw_succ (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    runFuel kayo_bind_grammar_vars_zip_step (__k + 1) (.call_bind_grammar_vars_zip vs ts env untyped) =
      tagOutcome kayo_bind_grammar_vars_zipOut.ret_bind_grammar_vars_zip (KayoProg.run (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) kayo_bind_grammar_vars_zipOut.ret_bind_grammar_vars_zip

theorem bind_grammar_vars_zip_succ (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    __kayo_fn_bind_grammar_vars_zip_fuel (__k + 1) vs ts env untyped = KayoProg.run (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) := by
  unfold __kayo_fn_bind_grammar_vars_zip_fuel
  rw [bind_grammar_vars_zip_raw_succ]
  cases KayoProg.run (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) <;> rfl

theorem bind_grammar_vars_zip_dispatch (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    runFuel kayo_bind_grammar_vars_zip_step __k (.call_bind_grammar_vars_zip vs ts env untyped) = tagOutcome kayo_bind_grammar_vars_zipOut.ret_bind_grammar_vars_zip (__kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_grammar_vars_zip_raw_succ, bind_grammar_vars_zip_succ]

theorem bind_grammar_vars_zip_return_tag (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (__out : kayo_bind_grammar_vars_zipOut)
    (__h : runFuel kayo_bind_grammar_vars_zip_step __k (.call_bind_grammar_vars_zip vs ts env untyped) = .ok __out) :
    ∃ __v : (CheckEnv × (KayoSet String)), __out = .ret_bind_grammar_vars_zip __v ∧ __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped = .ok __v := by
  rw [bind_grammar_vars_zip_dispatch] at __h
  cases __r : __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_grammar_vars_zip_request_eval {ε : Type} (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    KayoProg.eval (__kayo_req_bind_grammar_vars_zip (ε := ε) vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) =
      match __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_grammar_vars_zip KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_grammar_vars_zip_dispatch]
  cases __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped <;> rfl

theorem bind_grammar_vars_zip_request_run (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    KayoProg.run (__kayo_req_bind_grammar_vars_zip (ε := Empty) vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) = __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped := by
  unfold KayoProg.run
  rw [bind_grammar_vars_zip_request_eval]
  cases __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped <;> rfl


theorem state_uses_zero (s : KStateExpr) (vs : (List KVariantDecl)) :
    __kayo_fn_state_uses_fuel 0 s vs = .timeout := rfl

theorem state_uses_raw_succ (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) :
    runFuel kayo_state_uses_step (__k + 1) (.call_state_uses s vs) =
      tagOutcome kayo_state_usesOut.ret_state_uses (KayoProg.run (__kayo_body_state_uses s vs) (runFuel kayo_state_uses_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_uses s vs) (runFuel kayo_state_uses_step __k) kayo_state_usesOut.ret_state_uses

theorem state_uses_succ (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) :
    __kayo_fn_state_uses_fuel (__k + 1) s vs = KayoProg.run (__kayo_body_state_uses s vs) (runFuel kayo_state_uses_step __k) := by
  unfold __kayo_fn_state_uses_fuel
  rw [state_uses_raw_succ]
  cases KayoProg.run (__kayo_body_state_uses s vs) (runFuel kayo_state_uses_step __k) <;> rfl

theorem state_uses_dispatch (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) :
    runFuel kayo_state_uses_step __k (.call_state_uses s vs) = tagOutcome kayo_state_usesOut.ret_state_uses (__kayo_fn_state_uses_fuel __k s vs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_uses_raw_succ, state_uses_succ]

theorem state_uses_return_tag (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) (__out : kayo_state_usesOut)
    (__h : runFuel kayo_state_uses_step __k (.call_state_uses s vs) = .ok __out) :
    ∃ __v : (List KStmt), __out = .ret_state_uses __v ∧ __kayo_fn_state_uses_fuel __k s vs = .ok __v := by
  rw [state_uses_dispatch] at __h
  cases __r : __kayo_fn_state_uses_fuel __k s vs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_uses_request_eval {ε : Type} (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) :
    KayoProg.eval (__kayo_req_state_uses (ε := ε) s vs) (runFuel kayo_state_uses_step __k) =
      match __kayo_fn_state_uses_fuel __k s vs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_uses KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_uses_dispatch]
  cases __kayo_fn_state_uses_fuel __k s vs <;> rfl

theorem state_uses_request_run (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) :
    KayoProg.run (__kayo_req_state_uses (ε := Empty) s vs) (runFuel kayo_state_uses_step __k) = __kayo_fn_state_uses_fuel __k s vs := by
  unfold KayoProg.run
  rw [state_uses_request_eval]
  cases __kayo_fn_state_uses_fuel __k s vs <;> rfl


end KayoSpec
