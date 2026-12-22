module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lower_pattern_zero (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel 0 p ty ctx = .timeout := rfl

theorem lower_pattern_raw_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step (__k + 1) (.call_lower_pattern p ty ctx) =
      tagOutcome kayo_lower_patternOut.ret_lower_pattern (KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) kayo_lower_patternOut.ret_lower_pattern

theorem lower_pattern_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel (__k + 1) p ty ctx = KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) := by
  unfold __kayo_fn_lower_pattern_fuel
  rw [lower_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) <;> rfl

theorem lower_pattern_dispatch (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = tagOutcome kayo_lower_patternOut.ret_lower_pattern (__kayo_fn_lower_pattern_fuel __k p ty ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pattern_raw_succ, lower_pattern_succ]

theorem lower_pattern_return_tag (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) (__out : kayo_lower_patternOut)
    (__h : runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = .ok __out) :
    ∃ __v : (Except String (String × LowerCtx)), __out = .ret_lower_pattern __v ∧ __kayo_fn_lower_pattern_fuel __k p ty ctx = .ok __v := by
  rw [lower_pattern_dispatch] at __h
  cases __r : __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_pattern (ε := ε) p ty ctx) (runFuel kayo_lower_pattern_step __k) =
      match __kayo_fn_lower_pattern_fuel __k p ty ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pattern_dispatch]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl

theorem lower_pattern_request_run (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_pattern (ε := Empty) p ty ctx) (runFuel kayo_lower_pattern_step __k) = __kayo_fn_lower_pattern_fuel __k p ty ctx := by
  unfold KayoProg.run
  rw [lower_pattern_request_eval]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl


end KayoSpec
