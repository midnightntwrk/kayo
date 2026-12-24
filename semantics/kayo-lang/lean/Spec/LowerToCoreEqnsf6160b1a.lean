module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

<<<<<<<< HEAD:semantics/kayo-lang/lean/Spec/LowerToCoreEqnsf6160b1a.lean
theorem lower_tests_zero (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel 0 ts base = .timeout := rfl

theorem lower_tests_raw_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step (__k + 1) (.call_lower_tests ts base) =
      tagOutcome kayo_lower_testsOut.ret_lower_tests (KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) kayo_lower_testsOut.ret_lower_tests

theorem lower_tests_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel (__k + 1) ts base = KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) := by
  unfold __kayo_fn_lower_tests_fuel
  rw [lower_tests_raw_succ]
  cases KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) <;> rfl

theorem lower_tests_dispatch (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = tagOutcome kayo_lower_testsOut.ret_lower_tests (__kayo_fn_lower_tests_fuel __k ts base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_tests_raw_succ, lower_tests_succ]

theorem lower_tests_return_tag (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) (__out : kayo_lower_testsOut)
    (__h : runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_lower_tests __v ∧ __kayo_fn_lower_tests_fuel __k ts base = .ok __v := by
  rw [lower_tests_dispatch] at __h
  cases __r : __kayo_fn_lower_tests_fuel __k ts base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_tests_request_eval {ε : Type} (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_tests (ε := ε) ts base) (runFuel kayo_lower_tests_step __k) =
      match __kayo_fn_lower_tests_fuel __k ts base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_tests KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_tests_dispatch]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl

theorem lower_tests_request_run (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_tests (ε := Empty) ts base) (runFuel kayo_lower_tests_step __k) = __kayo_fn_lower_tests_fuel __k ts base := by
  unfold KayoProg.run
  rw [lower_tests_request_eval]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl
========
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
    ∃ __v : (Except String (CorePat × LowerCtx)), __out = .ret_lower_pattern __v ∧ __kayo_fn_lower_pattern_fuel __k p ty ctx = .ok __v := by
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


theorem variant_sig_zero (vd : KVariantDecl) :
    __kayo_fn_variant_sig_fuel 0 vd = .timeout := rfl

theorem variant_sig_raw_succ (__k : Nat) (vd : KVariantDecl) :
    runFuel kayo_variant_sig_step (__k + 1) (.call_variant_sig vd) =
      tagOutcome kayo_variant_sigOut.ret_variant_sig (KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) kayo_variant_sigOut.ret_variant_sig

theorem variant_sig_succ (__k : Nat) (vd : KVariantDecl) :
    __kayo_fn_variant_sig_fuel (__k + 1) vd = KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) := by
  unfold __kayo_fn_variant_sig_fuel
  rw [variant_sig_raw_succ]
  cases KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) <;> rfl

theorem variant_sig_dispatch (__k : Nat) (vd : KVariantDecl) :
    runFuel kayo_variant_sig_step __k (.call_variant_sig vd) = tagOutcome kayo_variant_sigOut.ret_variant_sig (__kayo_fn_variant_sig_fuel __k vd) := by
  cases __k with
  | zero => rfl
  | succ k => rw [variant_sig_raw_succ, variant_sig_succ]

theorem variant_sig_return_tag (__k : Nat) (vd : KVariantDecl) (__out : kayo_variant_sigOut)
    (__h : runFuel kayo_variant_sig_step __k (.call_variant_sig vd) = .ok __out) :
    ∃ __v : Variant, __out = .ret_variant_sig __v ∧ __kayo_fn_variant_sig_fuel __k vd = .ok __v := by
  rw [variant_sig_dispatch] at __h
  cases __r : __kayo_fn_variant_sig_fuel __k vd <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem variant_sig_request_eval {ε : Type} (__k : Nat) (vd : KVariantDecl) :
    KayoProg.eval (__kayo_req_variant_sig (ε := ε) vd) (runFuel kayo_variant_sig_step __k) =
      match __kayo_fn_variant_sig_fuel __k vd with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_variant_sig KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, variant_sig_dispatch]
  cases __kayo_fn_variant_sig_fuel __k vd <;> rfl

theorem variant_sig_request_run (__k : Nat) (vd : KVariantDecl) :
    KayoProg.run (__kayo_req_variant_sig (ε := Empty) vd) (runFuel kayo_variant_sig_step __k) = __kayo_fn_variant_sig_fuel __k vd := by
  unfold KayoProg.run
  rw [variant_sig_request_eval]
  cases __kayo_fn_variant_sig_fuel __k vd <;> rfl
>>>>>>>> main:semantics/kayo-lang/lean/Spec/LowerToCoreEqnse8f70e8a.lean


end KayoSpec
