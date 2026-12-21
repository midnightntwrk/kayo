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


theorem ones_zero (k : Int) (s : String) :
    __kayo_fn_ones_fuel 0 k s = .timeout := rfl

theorem ones_raw_succ (__k : Nat) (k : Int) (s : String) :
    runFuel kayo_ones_step (__k + 1) (.call_ones k s) =
      tagOutcome kayo_onesOut.ret_ones (KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ones k s) (runFuel kayo_ones_step __k) kayo_onesOut.ret_ones

theorem ones_succ (__k : Nat) (k : Int) (s : String) :
    __kayo_fn_ones_fuel (__k + 1) k s = KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k) := by
  unfold __kayo_fn_ones_fuel
  rw [ones_raw_succ]
  cases KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k) <;> rfl

theorem ones_dispatch (__k : Nat) (k : Int) (s : String) :
    runFuel kayo_ones_step __k (.call_ones k s) = tagOutcome kayo_onesOut.ret_ones (__kayo_fn_ones_fuel __k k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ones_raw_succ, ones_succ]

theorem ones_return_tag (__k : Nat) (k : Int) (s : String) (__out : kayo_onesOut)
    (__h : runFuel kayo_ones_step __k (.call_ones k s) = .ok __out) :
    ∃ __v : String, __out = .ret_ones __v ∧ __kayo_fn_ones_fuel __k k s = .ok __v := by
  rw [ones_dispatch] at __h
  cases __r : __kayo_fn_ones_fuel __k k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ones_request_eval {ε : Type} (__k : Nat) (k : Int) (s : String) :
    KayoProg.eval (__kayo_req_ones (ε := ε) k s) (runFuel kayo_ones_step __k) =
      match __kayo_fn_ones_fuel __k k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ones KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ones_dispatch]
  cases __kayo_fn_ones_fuel __k k s <;> rfl

theorem ones_request_run (__k : Nat) (k : Int) (s : String) :
    KayoProg.run (__kayo_req_ones (ε := Empty) k s) (runFuel kayo_ones_step __k) = __kayo_fn_ones_fuel __k k s := by
  unfold KayoProg.run
  rw [ones_request_eval]
  cases __kayo_fn_ones_fuel __k k s <;> rfl


end KayoSpec
