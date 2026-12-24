module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem built_over_zero (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_built_over_fuel 0 th a b = .timeout := rfl

theorem built_over_raw_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_built_over_step (__k + 1) (.call_built_over th a b) =
      tagOutcome kayo_built_overOut.ret_built_over (KayoProg.run (__kayo_body_built_over th a b) (runFuel kayo_built_over_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_built_over th a b) (runFuel kayo_built_over_step __k) kayo_built_overOut.ret_built_over

theorem built_over_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_built_over_fuel (__k + 1) th a b = KayoProg.run (__kayo_body_built_over th a b) (runFuel kayo_built_over_step __k) := by
  unfold __kayo_fn_built_over_fuel
  rw [built_over_raw_succ]
  cases KayoProg.run (__kayo_body_built_over th a b) (runFuel kayo_built_over_step __k) <;> rfl

theorem built_over_dispatch (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_built_over_step __k (.call_built_over th a b) = tagOutcome kayo_built_overOut.ret_built_over (__kayo_fn_built_over_fuel __k th a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [built_over_raw_succ, built_over_succ]

theorem built_over_return_tag (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) (__out : kayo_built_overOut)
    (__h : runFuel kayo_built_over_step __k (.call_built_over th a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_built_over __v ∧ __kayo_fn_built_over_fuel __k th a b = .ok __v := by
  rw [built_over_dispatch] at __h
  cases __r : __kayo_fn_built_over_fuel __k th a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem built_over_request_eval {ε : Type} (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_built_over (ε := ε) th a b) (runFuel kayo_built_over_step __k) =
      match __kayo_fn_built_over_fuel __k th a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_built_over KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, built_over_dispatch]
  cases __kayo_fn_built_over_fuel __k th a b <;> rfl

theorem built_over_request_run (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_built_over (ε := Empty) th a b) (runFuel kayo_built_over_step __k) = __kayo_fn_built_over_fuel __k th a b := by
  unfold KayoProg.run
  rw [built_over_request_eval]
  cases __kayo_fn_built_over_fuel __k th a b <;> rfl


theorem has_part_zero (y : KorePattern) (t : KorePattern) :
    __kayo_fn_has_part_fuel 0 y t = .timeout := rfl

theorem has_part_raw_succ (__k : Nat) (y : KorePattern) (t : KorePattern) :
    runFuel kayo_has_part_step (__k + 1) (.call_has_part y t) =
      tagOutcome kayo_has_partOut.ret_has_part (KayoProg.run (__kayo_body_has_part y t) (runFuel kayo_has_part_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_part y t) (runFuel kayo_has_part_step __k) kayo_has_partOut.ret_has_part

theorem has_part_succ (__k : Nat) (y : KorePattern) (t : KorePattern) :
    __kayo_fn_has_part_fuel (__k + 1) y t = KayoProg.run (__kayo_body_has_part y t) (runFuel kayo_has_part_step __k) := by
  unfold __kayo_fn_has_part_fuel
  rw [has_part_raw_succ]
  cases KayoProg.run (__kayo_body_has_part y t) (runFuel kayo_has_part_step __k) <;> rfl

theorem has_part_dispatch (__k : Nat) (y : KorePattern) (t : KorePattern) :
    runFuel kayo_has_part_step __k (.call_has_part y t) = tagOutcome kayo_has_partOut.ret_has_part (__kayo_fn_has_part_fuel __k y t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_part_raw_succ, has_part_succ]

theorem has_part_return_tag (__k : Nat) (y : KorePattern) (t : KorePattern) (__out : kayo_has_partOut)
    (__h : runFuel kayo_has_part_step __k (.call_has_part y t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_part __v ∧ __kayo_fn_has_part_fuel __k y t = .ok __v := by
  rw [has_part_dispatch] at __h
  cases __r : __kayo_fn_has_part_fuel __k y t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_part_request_eval {ε : Type} (__k : Nat) (y : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_has_part (ε := ε) y t) (runFuel kayo_has_part_step __k) =
      match __kayo_fn_has_part_fuel __k y t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_part KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_part_dispatch]
  cases __kayo_fn_has_part_fuel __k y t <;> rfl

theorem has_part_request_run (__k : Nat) (y : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_has_part (ε := Empty) y t) (runFuel kayo_has_part_step __k) = __kayo_fn_has_part_fuel __k y t := by
  unfold KayoProg.run
  rw [has_part_request_eval]
  cases __kayo_fn_has_part_fuel __k y t <;> rfl


end KayoSpec
