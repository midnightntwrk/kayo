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

theorem v2_is_nat_arg_zero (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_arg_fuel 0 t consts = .timeout := rfl

theorem v2_is_nat_arg_raw_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_arg_step (__k + 1) (.call_v2_is_nat_arg t consts) =
      tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) kayo_v2_is_nat_argOut.ret_v2_is_nat_arg

theorem v2_is_nat_arg_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_arg_fuel (__k + 1) t consts = KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) := by
  unfold __kayo_fn_v2_is_nat_arg_fuel
  rw [v2_is_nat_arg_raw_succ]
  cases KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) <;> rfl

theorem v2_is_nat_arg_dispatch (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (__kayo_fn_v2_is_nat_arg_fuel __k t consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_is_nat_arg_raw_succ, v2_is_nat_arg_succ]

theorem v2_is_nat_arg_return_tag (__k : Nat) (t : KType) (consts : (KayoMap String Int)) (__out : kayo_v2_is_nat_argOut)
    (__h : runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_is_nat_arg __v ∧ __kayo_fn_v2_is_nat_arg_fuel __k t consts = .ok __v := by
  rw [v2_is_nat_arg_dispatch] at __h
  cases __r : __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_is_nat_arg_request_eval {ε : Type} (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_is_nat_arg (ε := ε) t consts) (runFuel kayo_v2_is_nat_arg_step __k) =
      match __kayo_fn_v2_is_nat_arg_fuel __k t consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_is_nat_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_is_nat_arg_dispatch]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl

theorem v2_is_nat_arg_request_run (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_is_nat_arg (ε := Empty) t consts) (runFuel kayo_v2_is_nat_arg_step __k) = __kayo_fn_v2_is_nat_arg_fuel __k t consts := by
  unfold KayoProg.run
  rw [v2_is_nat_arg_request_eval]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl


theorem v2_reach_zero (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel 0 todo g seen = .timeout := rfl

theorem v2_reach_raw_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step (__k + 1) (.call_v2_reach todo g seen) =
      tagOutcome kayo_v2_reachOut.ret_v2_reach (KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) kayo_v2_reachOut.ret_v2_reach

theorem v2_reach_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) := by
  unfold __kayo_fn_v2_reach_fuel
  rw [v2_reach_raw_succ]
  cases KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) <;> rfl

theorem v2_reach_dispatch (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = tagOutcome kayo_v2_reachOut.ret_v2_reach (__kayo_fn_v2_reach_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_reach_raw_succ, v2_reach_succ]

theorem v2_reach_return_tag (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) (__out : kayo_v2_reachOut)
    (__h : runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_reach __v ∧ __kayo_fn_v2_reach_fuel __k todo g seen = .ok __v := by
  rw [v2_reach_dispatch] at __h
  cases __r : __kayo_fn_v2_reach_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_reach_request_eval {ε : Type} (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_reach (ε := ε) todo g seen) (runFuel kayo_v2_reach_step __k) =
      match __kayo_fn_v2_reach_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_reach_dispatch]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl

theorem v2_reach_request_run (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_reach (ε := Empty) todo g seen) (runFuel kayo_v2_reach_step __k) = __kayo_fn_v2_reach_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_reach_request_eval]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl


theorem resolve_variants_zero (vs : (List KVariantDecl)) (cs : NatScope) :
    __kayo_fn_resolve_variants_fuel 0 vs cs = .timeout := rfl

theorem resolve_variants_raw_succ (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    runFuel kayo_resolve_variants_step (__k + 1) (.call_resolve_variants vs cs) =
      tagOutcome kayo_resolve_variantsOut.ret_resolve_variants (KayoProg.run (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k) kayo_resolve_variantsOut.ret_resolve_variants

theorem resolve_variants_succ (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    __kayo_fn_resolve_variants_fuel (__k + 1) vs cs = KayoProg.run (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k) := by
  unfold __kayo_fn_resolve_variants_fuel
  rw [resolve_variants_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k) <;> rfl

theorem resolve_variants_dispatch (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    runFuel kayo_resolve_variants_step __k (.call_resolve_variants vs cs) = tagOutcome kayo_resolve_variantsOut.ret_resolve_variants (__kayo_fn_resolve_variants_fuel __k vs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_variants_raw_succ, resolve_variants_succ]

theorem resolve_variants_return_tag (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) (__out : kayo_resolve_variantsOut)
    (__h : runFuel kayo_resolve_variants_step __k (.call_resolve_variants vs cs) = .ok __out) :
    ∃ __v : (Except String (List KVariantDecl)), __out = .ret_resolve_variants __v ∧ __kayo_fn_resolve_variants_fuel __k vs cs = .ok __v := by
  rw [resolve_variants_dispatch] at __h
  cases __r : __kayo_fn_resolve_variants_fuel __k vs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_variants_request_eval {ε : Type} (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_variants (ε := ε) vs cs) (runFuel kayo_resolve_variants_step __k) =
      match __kayo_fn_resolve_variants_fuel __k vs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_variants KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_variants_dispatch]
  cases __kayo_fn_resolve_variants_fuel __k vs cs <;> rfl

theorem resolve_variants_request_run (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_variants (ε := Empty) vs cs) (runFuel kayo_resolve_variants_step __k) = __kayo_fn_resolve_variants_fuel __k vs cs := by
  unfold KayoProg.run
  rw [resolve_variants_request_eval]
  cases __kayo_fn_resolve_variants_fuel __k vs cs <;> rfl


end KayoSpec
