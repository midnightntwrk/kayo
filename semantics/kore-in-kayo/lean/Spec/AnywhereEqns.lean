module
public import Spec.Anywhere
public import Spec.BuiltinsIntEqns
public import Spec.DomainEqns
public import Spec.FaultsEqns
public import Spec.HelpersEqns
public import Spec.HookViewsEqns
public import Spec.MintWidthEqns
public import Spec.NormalizeEqns
public import Spec.OverloadEqns
public import Spec.PrettyEqns
public import Spec.SignatureEqns
public import Spec.TheoryEqns
public import Spec.ValidateEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem aw_side_zero (p : KorePattern) :
    __kayo_fn_aw_side_fuel 0 p = .timeout := rfl

theorem aw_side_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_aw_side_step (__k + 1) (.call_aw_side p) =
      tagOutcome kayo_aw_sideOut.ret_aw_side (KayoProg.run (__kayo_body_aw_side p) (runFuel kayo_aw_side_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_aw_side p) (runFuel kayo_aw_side_step __k) kayo_aw_sideOut.ret_aw_side

theorem aw_side_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_aw_side_fuel (__k + 1) p = KayoProg.run (__kayo_body_aw_side p) (runFuel kayo_aw_side_step __k) := by
  unfold __kayo_fn_aw_side_fuel
  rw [aw_side_raw_succ]
  cases KayoProg.run (__kayo_body_aw_side p) (runFuel kayo_aw_side_step __k) <;> rfl

theorem aw_side_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_aw_side_step __k (.call_aw_side p) = tagOutcome kayo_aw_sideOut.ret_aw_side (__kayo_fn_aw_side_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [aw_side_raw_succ, aw_side_succ]

theorem aw_side_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_aw_sideOut)
    (__h : runFuel kayo_aw_side_step __k (.call_aw_side p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_aw_side __v ∧ __kayo_fn_aw_side_fuel __k p = .ok __v := by
  rw [aw_side_dispatch] at __h
  cases __r : __kayo_fn_aw_side_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem aw_side_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_aw_side (ε := ε) p) (runFuel kayo_aw_side_step __k) =
      match __kayo_fn_aw_side_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_aw_side KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, aw_side_dispatch]
  cases __kayo_fn_aw_side_fuel __k p <;> rfl

theorem aw_side_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_aw_side (ε := Empty) p) (runFuel kayo_aw_side_step __k) = __kayo_fn_aw_side_fuel __k p := by
  unfold KayoProg.run
  rw [aw_side_request_eval]
  cases __kayo_fn_aw_side_fuel __k p <;> rfl


theorem aw_holds_zero (v : KoreElemVar) (p : KorePattern) :
    __kayo_fn_aw_holds_fuel 0 v p = .timeout := rfl

theorem aw_holds_raw_succ (__k : Nat) (v : KoreElemVar) (p : KorePattern) :
    runFuel kayo_aw_holds_step (__k + 1) (.call_aw_holds v p) =
      tagOutcome kayo_aw_holdsOut.ret_aw_holds (KayoProg.run (__kayo_body_aw_holds v p) (runFuel kayo_aw_holds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_aw_holds v p) (runFuel kayo_aw_holds_step __k) kayo_aw_holdsOut.ret_aw_holds

theorem aw_holds_succ (__k : Nat) (v : KoreElemVar) (p : KorePattern) :
    __kayo_fn_aw_holds_fuel (__k + 1) v p = KayoProg.run (__kayo_body_aw_holds v p) (runFuel kayo_aw_holds_step __k) := by
  unfold __kayo_fn_aw_holds_fuel
  rw [aw_holds_raw_succ]
  cases KayoProg.run (__kayo_body_aw_holds v p) (runFuel kayo_aw_holds_step __k) <;> rfl

theorem aw_holds_dispatch (__k : Nat) (v : KoreElemVar) (p : KorePattern) :
    runFuel kayo_aw_holds_step __k (.call_aw_holds v p) = tagOutcome kayo_aw_holdsOut.ret_aw_holds (__kayo_fn_aw_holds_fuel __k v p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [aw_holds_raw_succ, aw_holds_succ]

theorem aw_holds_return_tag (__k : Nat) (v : KoreElemVar) (p : KorePattern) (__out : kayo_aw_holdsOut)
    (__h : runFuel kayo_aw_holds_step __k (.call_aw_holds v p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_aw_holds __v ∧ __kayo_fn_aw_holds_fuel __k v p = .ok __v := by
  rw [aw_holds_dispatch] at __h
  cases __r : __kayo_fn_aw_holds_fuel __k v p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem aw_holds_request_eval {ε : Type} (__k : Nat) (v : KoreElemVar) (p : KorePattern) :
    KayoProg.eval (__kayo_req_aw_holds (ε := ε) v p) (runFuel kayo_aw_holds_step __k) =
      match __kayo_fn_aw_holds_fuel __k v p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_aw_holds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, aw_holds_dispatch]
  cases __kayo_fn_aw_holds_fuel __k v p <;> rfl

theorem aw_holds_request_run (__k : Nat) (v : KoreElemVar) (p : KorePattern) :
    KayoProg.run (__kayo_req_aw_holds (ε := Empty) v p) (runFuel kayo_aw_holds_step __k) = __kayo_fn_aw_holds_fuel __k v p := by
  unfold KayoProg.run
  rw [aw_holds_request_eval]
  cases __kayo_fn_aw_holds_fuel __k v p <;> rfl


theorem aw_class_zero (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) :
    __kayo_fn_aw_class_fuel 0 roots work seen = .timeout := rfl

theorem aw_class_raw_succ (__k : Nat) (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) :
    runFuel kayo_aw_class_step (__k + 1) (.call_aw_class roots work seen) =
      tagOutcome kayo_aw_classOut.ret_aw_class (KayoProg.run (__kayo_body_aw_class roots work seen) (runFuel kayo_aw_class_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_aw_class roots work seen) (runFuel kayo_aw_class_step __k) kayo_aw_classOut.ret_aw_class

theorem aw_class_succ (__k : Nat) (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) :
    __kayo_fn_aw_class_fuel (__k + 1) roots work seen = KayoProg.run (__kayo_body_aw_class roots work seen) (runFuel kayo_aw_class_step __k) := by
  unfold __kayo_fn_aw_class_fuel
  rw [aw_class_raw_succ]
  cases KayoProg.run (__kayo_body_aw_class roots work seen) (runFuel kayo_aw_class_step __k) <;> rfl

theorem aw_class_dispatch (__k : Nat) (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) :
    runFuel kayo_aw_class_step __k (.call_aw_class roots work seen) = tagOutcome kayo_aw_classOut.ret_aw_class (__kayo_fn_aw_class_fuel __k roots work seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [aw_class_raw_succ, aw_class_succ]

theorem aw_class_return_tag (__k : Nat) (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) (__out : kayo_aw_classOut)
    (__h : runFuel kayo_aw_class_step __k (.call_aw_class roots work seen) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_aw_class __v ∧ __kayo_fn_aw_class_fuel __k roots work seen = .ok __v := by
  rw [aw_class_dispatch] at __h
  cases __r : __kayo_fn_aw_class_fuel __k roots work seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem aw_class_request_eval {ε : Type} (__k : Nat) (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_aw_class (ε := ε) roots work seen) (runFuel kayo_aw_class_step __k) =
      match __kayo_fn_aw_class_fuel __k roots work seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_aw_class KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, aw_class_dispatch]
  cases __kayo_fn_aw_class_fuel __k roots work seen <;> rfl

theorem aw_class_request_run (__k : Nat) (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_aw_class (ε := Empty) roots work seen) (runFuel kayo_aw_class_step __k) = __kayo_fn_aw_class_fuel __k roots work seen := by
  unfold KayoProg.run
  rw [aw_class_request_eval]
  cases __kayo_fn_aw_class_fuel __k roots work seen <;> rfl


end KayoSpec
