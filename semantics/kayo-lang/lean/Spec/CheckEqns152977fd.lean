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

theorem equate_zero (a : KType) (b : KType) (solved : (KayoMap String KType)) (least : Bool) :
    __kayo_fn_equate_fuel 0 a b solved least = .timeout := rfl

theorem equate_raw_succ (__k : Nat) (a : KType) (b : KType) (solved : (KayoMap String KType)) (least : Bool) :
    runFuel kayo_equate_step (__k + 1) (.call_equate a b solved least) =
      tagOutcome kayo_equateOut.ret_equate (KayoProg.run (__kayo_body_equate a b solved least) (runFuel kayo_equate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_equate a b solved least) (runFuel kayo_equate_step __k) kayo_equateOut.ret_equate

theorem equate_succ (__k : Nat) (a : KType) (b : KType) (solved : (KayoMap String KType)) (least : Bool) :
    __kayo_fn_equate_fuel (__k + 1) a b solved least = KayoProg.run (__kayo_body_equate a b solved least) (runFuel kayo_equate_step __k) := by
  unfold __kayo_fn_equate_fuel
  rw [equate_raw_succ]
  cases KayoProg.run (__kayo_body_equate a b solved least) (runFuel kayo_equate_step __k) <;> rfl

theorem equate_dispatch (__k : Nat) (a : KType) (b : KType) (solved : (KayoMap String KType)) (least : Bool) :
    runFuel kayo_equate_step __k (.call_equate a b solved least) = tagOutcome kayo_equateOut.ret_equate (__kayo_fn_equate_fuel __k a b solved least) := by
  cases __k with
  | zero => rfl
  | succ k => rw [equate_raw_succ, equate_succ]

theorem equate_return_tag (__k : Nat) (a : KType) (b : KType) (solved : (KayoMap String KType)) (least : Bool) (__out : kayo_equateOut)
    (__h : runFuel kayo_equate_step __k (.call_equate a b solved least) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_equate __v ∧ __kayo_fn_equate_fuel __k a b solved least = .ok __v := by
  rw [equate_dispatch] at __h
  cases __r : __kayo_fn_equate_fuel __k a b solved least <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem equate_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) (solved : (KayoMap String KType)) (least : Bool) :
    KayoProg.eval (__kayo_req_equate (ε := ε) a b solved least) (runFuel kayo_equate_step __k) =
      match __kayo_fn_equate_fuel __k a b solved least with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_equate KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, equate_dispatch]
  cases __kayo_fn_equate_fuel __k a b solved least <;> rfl

theorem equate_request_run (__k : Nat) (a : KType) (b : KType) (solved : (KayoMap String KType)) (least : Bool) :
    KayoProg.run (__kayo_req_equate (ε := Empty) a b solved least) (runFuel kayo_equate_step __k) = __kayo_fn_equate_fuel __k a b solved least := by
  unfold KayoProg.run
  rw [equate_request_eval]
  cases __kayo_fn_equate_fuel __k a b solved least <;> rfl


theorem equate_all_zero (xs : (List KType)) (ys : (List KType)) (solved : (KayoMap String KType)) (least : Bool) :
    __kayo_fn_equate_all_fuel 0 xs ys solved least = .timeout := rfl

theorem equate_all_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (solved : (KayoMap String KType)) (least : Bool) :
    runFuel kayo_equate_step (__k + 1) (.call_equate_all xs ys solved least) =
      tagOutcome kayo_equateOut.ret_equate_all (KayoProg.run (__kayo_body_equate_all xs ys solved least) (runFuel kayo_equate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_equate_all xs ys solved least) (runFuel kayo_equate_step __k) kayo_equateOut.ret_equate_all

theorem equate_all_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (solved : (KayoMap String KType)) (least : Bool) :
    __kayo_fn_equate_all_fuel (__k + 1) xs ys solved least = KayoProg.run (__kayo_body_equate_all xs ys solved least) (runFuel kayo_equate_step __k) := by
  unfold __kayo_fn_equate_all_fuel
  rw [equate_all_raw_succ]
  cases KayoProg.run (__kayo_body_equate_all xs ys solved least) (runFuel kayo_equate_step __k) <;> rfl

theorem equate_all_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (solved : (KayoMap String KType)) (least : Bool) :
    runFuel kayo_equate_step __k (.call_equate_all xs ys solved least) = tagOutcome kayo_equateOut.ret_equate_all (__kayo_fn_equate_all_fuel __k xs ys solved least) := by
  cases __k with
  | zero => rfl
  | succ k => rw [equate_all_raw_succ, equate_all_succ]

theorem equate_all_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (solved : (KayoMap String KType)) (least : Bool) (__out : kayo_equateOut)
    (__h : runFuel kayo_equate_step __k (.call_equate_all xs ys solved least) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_equate_all __v ∧ __kayo_fn_equate_all_fuel __k xs ys solved least = .ok __v := by
  rw [equate_all_dispatch] at __h
  cases __r : __kayo_fn_equate_all_fuel __k xs ys solved least <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem equate_all_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (solved : (KayoMap String KType)) (least : Bool) :
    KayoProg.eval (__kayo_req_equate_all (ε := ε) xs ys solved least) (runFuel kayo_equate_step __k) =
      match __kayo_fn_equate_all_fuel __k xs ys solved least with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_equate_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, equate_all_dispatch]
  cases __kayo_fn_equate_all_fuel __k xs ys solved least <;> rfl

theorem equate_all_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (solved : (KayoMap String KType)) (least : Bool) :
    KayoProg.run (__kayo_req_equate_all (ε := Empty) xs ys solved least) (runFuel kayo_equate_step __k) = __kayo_fn_equate_all_fuel __k xs ys solved least := by
  unfold KayoProg.run
  rw [equate_all_request_eval]
  cases __kayo_fn_equate_all_fuel __k xs ys solved least <;> rfl


end KayoSpec
