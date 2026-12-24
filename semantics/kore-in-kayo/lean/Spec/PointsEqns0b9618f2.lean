module
public import Spec.Points

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem uncounted_in_zero (t : Text) (p : KorePattern) :
    __kayo_fn_uncounted_in_fuel 0 t p = .timeout := rfl

theorem uncounted_in_raw_succ (__k : Nat) (t : Text) (p : KorePattern) :
    runFuel kayo_uncounted_in_step (__k + 1) (.call_uncounted_in t p) =
      tagOutcome kayo_uncounted_inOut.ret_uncounted_in (KayoProg.run (__kayo_body_uncounted_in t p) (runFuel kayo_uncounted_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_uncounted_in t p) (runFuel kayo_uncounted_in_step __k) kayo_uncounted_inOut.ret_uncounted_in

theorem uncounted_in_succ (__k : Nat) (t : Text) (p : KorePattern) :
    __kayo_fn_uncounted_in_fuel (__k + 1) t p = KayoProg.run (__kayo_body_uncounted_in t p) (runFuel kayo_uncounted_in_step __k) := by
  unfold __kayo_fn_uncounted_in_fuel
  rw [uncounted_in_raw_succ]
  cases KayoProg.run (__kayo_body_uncounted_in t p) (runFuel kayo_uncounted_in_step __k) <;> rfl

theorem uncounted_in_dispatch (__k : Nat) (t : Text) (p : KorePattern) :
    runFuel kayo_uncounted_in_step __k (.call_uncounted_in t p) = tagOutcome kayo_uncounted_inOut.ret_uncounted_in (__kayo_fn_uncounted_in_fuel __k t p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [uncounted_in_raw_succ, uncounted_in_succ]

theorem uncounted_in_return_tag (__k : Nat) (t : Text) (p : KorePattern) (__out : kayo_uncounted_inOut)
    (__h : runFuel kayo_uncounted_in_step __k (.call_uncounted_in t p) = .ok __out) :
    ∃ __v : (List String), __out = .ret_uncounted_in __v ∧ __kayo_fn_uncounted_in_fuel __k t p = .ok __v := by
  rw [uncounted_in_dispatch] at __h
  cases __r : __kayo_fn_uncounted_in_fuel __k t p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem uncounted_in_request_eval {ε : Type} (__k : Nat) (t : Text) (p : KorePattern) :
    KayoProg.eval (__kayo_req_uncounted_in (ε := ε) t p) (runFuel kayo_uncounted_in_step __k) =
      match __kayo_fn_uncounted_in_fuel __k t p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_uncounted_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, uncounted_in_dispatch]
  cases __kayo_fn_uncounted_in_fuel __k t p <;> rfl

theorem uncounted_in_request_run (__k : Nat) (t : Text) (p : KorePattern) :
    KayoProg.run (__kayo_req_uncounted_in (ε := Empty) t p) (runFuel kayo_uncounted_in_step __k) = __kayo_fn_uncounted_in_fuel __k t p := by
  unfold KayoProg.run
  rw [uncounted_in_request_eval]
  cases __kayo_fn_uncounted_in_fuel __k t p <;> rfl


theorem meet_sorts_zero (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_meet_sorts_fuel 0 t xs ys = .timeout := rfl

theorem meet_sorts_raw_succ (__k : Nat) (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_meet_sorts_step (__k + 1) (.call_meet_sorts t xs ys) =
      tagOutcome kayo_meet_sortsOut.ret_meet_sorts (KayoProg.run (__kayo_body_meet_sorts t xs ys) (runFuel kayo_meet_sorts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_meet_sorts t xs ys) (runFuel kayo_meet_sorts_step __k) kayo_meet_sortsOut.ret_meet_sorts

theorem meet_sorts_succ (__k : Nat) (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_meet_sorts_fuel (__k + 1) t xs ys = KayoProg.run (__kayo_body_meet_sorts t xs ys) (runFuel kayo_meet_sorts_step __k) := by
  unfold __kayo_fn_meet_sorts_fuel
  rw [meet_sorts_raw_succ]
  cases KayoProg.run (__kayo_body_meet_sorts t xs ys) (runFuel kayo_meet_sorts_step __k) <;> rfl

theorem meet_sorts_dispatch (__k : Nat) (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_meet_sorts_step __k (.call_meet_sorts t xs ys) = tagOutcome kayo_meet_sortsOut.ret_meet_sorts (__kayo_fn_meet_sorts_fuel __k t xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [meet_sorts_raw_succ, meet_sorts_succ]

theorem meet_sorts_return_tag (__k : Nat) (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) (__out : kayo_meet_sortsOut)
    (__h : runFuel kayo_meet_sorts_step __k (.call_meet_sorts t xs ys) = .ok __out) :
    ∃ __v : (Option (List KoreSort)), __out = .ret_meet_sorts __v ∧ __kayo_fn_meet_sorts_fuel __k t xs ys = .ok __v := by
  rw [meet_sorts_dispatch] at __h
  cases __r : __kayo_fn_meet_sorts_fuel __k t xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem meet_sorts_request_eval {ε : Type} (__k : Nat) (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.eval (__kayo_req_meet_sorts (ε := ε) t xs ys) (runFuel kayo_meet_sorts_step __k) =
      match __kayo_fn_meet_sorts_fuel __k t xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_meet_sorts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, meet_sorts_dispatch]
  cases __kayo_fn_meet_sorts_fuel __k t xs ys <;> rfl

theorem meet_sorts_request_run (__k : Nat) (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.run (__kayo_req_meet_sorts (ε := Empty) t xs ys) (runFuel kayo_meet_sorts_step __k) = __kayo_fn_meet_sorts_fuel __k t xs ys := by
  unfold KayoProg.run
  rw [meet_sorts_request_eval]
  cases __kayo_fn_meet_sorts_fuel __k t xs ys <;> rfl


end KayoSpec
