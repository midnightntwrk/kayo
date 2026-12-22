module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lower_fn_decl_zero (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel 0 f base = .timeout := rfl

theorem lower_fn_decl_raw_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step (__k + 1) (.call_lower_fn_decl f base) =
      tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) kayo_lower_fn_declOut.ret_lower_fn_decl

theorem lower_fn_decl_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel (__k + 1) f base = KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) := by
  unfold __kayo_fn_lower_fn_decl_fuel
  rw [lower_fn_decl_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) <;> rfl

theorem lower_fn_decl_dispatch (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (__kayo_fn_lower_fn_decl_fuel __k f base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_decl_raw_succ, lower_fn_decl_succ]

theorem lower_fn_decl_return_tag (__k : Nat) (f : KFnDecl) (base : LowerCtx) (__out : kayo_lower_fn_declOut)
    (__h : runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_fn_decl __v ∧ __kayo_fn_lower_fn_decl_fuel __k f base = .ok __v := by
  rw [lower_fn_decl_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_decl_fuel __k f base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_decl_request_eval {ε : Type} (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_decl (ε := ε) f base) (runFuel kayo_lower_fn_decl_step __k) =
      match __kayo_fn_lower_fn_decl_fuel __k f base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_decl KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_decl_dispatch]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl

theorem lower_fn_decl_request_run (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_decl (ε := Empty) f base) (runFuel kayo_lower_fn_decl_step __k) = __kayo_fn_lower_fn_decl_fuel __k f base := by
  unfold KayoProg.run
  rw [lower_fn_decl_request_eval]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl


theorem lower_fn_params_zero (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    __kayo_fn_lower_fn_params_fuel 0 ps ctx acc = .timeout := rfl

theorem lower_fn_params_raw_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    runFuel kayo_lower_fn_params_step (__k + 1) (.call_lower_fn_params ps ctx acc) =
      tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) kayo_lower_fn_paramsOut.ret_lower_fn_params

theorem lower_fn_params_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    __kayo_fn_lower_fn_params_fuel (__k + 1) ps ctx acc = KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) := by
  unfold __kayo_fn_lower_fn_params_fuel
  rw [lower_fn_params_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) <;> rfl

theorem lower_fn_params_dispatch (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (__kayo_fn_lower_fn_params_fuel __k ps ctx acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_params_raw_succ, lower_fn_params_succ]

theorem lower_fn_params_return_tag (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) (__out : kayo_lower_fn_paramsOut)
    (__h : runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = .ok __out) :
    ∃ __v : ((List String) × LowerCtx), __out = .ret_lower_fn_params __v ∧ __kayo_fn_lower_fn_params_fuel __k ps ctx acc = .ok __v := by
  rw [lower_fn_params_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_params_request_eval {ε : Type} (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    KayoProg.eval (__kayo_req_lower_fn_params (ε := ε) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) =
      match __kayo_fn_lower_fn_params_fuel __k ps ctx acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_params_dispatch]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl

theorem lower_fn_params_request_run (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    KayoProg.run (__kayo_req_lower_fn_params (ε := Empty) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) = __kayo_fn_lower_fn_params_fuel __k ps ctx acc := by
  unfold KayoProg.run
  rw [lower_fn_params_request_eval]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl


end KayoSpec
