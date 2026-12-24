module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem part_below_zero (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) :
    __kayo_fn_part_below_fuel 0 th y t built = .timeout := rfl

theorem part_below_raw_succ (__k : Nat) (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) :
    runFuel kayo_part_below_step (__k + 1) (.call_part_below th y t built) =
      tagOutcome kayo_part_belowOut.ret_part_below (KayoProg.run (__kayo_body_part_below th y t built) (runFuel kayo_part_below_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_part_below th y t built) (runFuel kayo_part_below_step __k) kayo_part_belowOut.ret_part_below

theorem part_below_succ (__k : Nat) (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) :
    __kayo_fn_part_below_fuel (__k + 1) th y t built = KayoProg.run (__kayo_body_part_below th y t built) (runFuel kayo_part_below_step __k) := by
  unfold __kayo_fn_part_below_fuel
  rw [part_below_raw_succ]
  cases KayoProg.run (__kayo_body_part_below th y t built) (runFuel kayo_part_below_step __k) <;> rfl

theorem part_below_dispatch (__k : Nat) (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) :
    runFuel kayo_part_below_step __k (.call_part_below th y t built) = tagOutcome kayo_part_belowOut.ret_part_below (__kayo_fn_part_below_fuel __k th y t built) := by
  cases __k with
  | zero => rfl
  | succ k => rw [part_below_raw_succ, part_below_succ]

theorem part_below_return_tag (__k : Nat) (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) (__out : kayo_part_belowOut)
    (__h : runFuel kayo_part_below_step __k (.call_part_below th y t built) = .ok __out) :
    ∃ __v : Bool, __out = .ret_part_below __v ∧ __kayo_fn_part_below_fuel __k th y t built = .ok __v := by
  rw [part_below_dispatch] at __h
  cases __r : __kayo_fn_part_below_fuel __k th y t built <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem part_below_request_eval {ε : Type} (__k : Nat) (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) :
    KayoProg.eval (__kayo_req_part_below (ε := ε) th y t built) (runFuel kayo_part_below_step __k) =
      match __kayo_fn_part_below_fuel __k th y t built with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_part_below KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, part_below_dispatch]
  cases __kayo_fn_part_below_fuel __k th y t built <;> rfl

theorem part_below_request_run (__k : Nat) (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) :
    KayoProg.run (__kayo_req_part_below (ε := Empty) th y t built) (runFuel kayo_part_below_step __k) = __kayo_fn_part_below_fuel __k th y t built := by
  unfold KayoProg.run
  rw [part_below_request_eval]
  cases __kayo_fn_part_below_fuel __k th y t built <;> rfl


theorem grow_down_zero (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    __kayo_fn_grow_down_fuel 0 edges frontier seen = .timeout := rfl

theorem grow_down_raw_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    runFuel kayo_grow_down_step (__k + 1) (.call_grow_down edges frontier seen) =
      tagOutcome kayo_grow_downOut.ret_grow_down (KayoProg.run (__kayo_body_grow_down edges frontier seen) (runFuel kayo_grow_down_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_grow_down edges frontier seen) (runFuel kayo_grow_down_step __k) kayo_grow_downOut.ret_grow_down

theorem grow_down_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    __kayo_fn_grow_down_fuel (__k + 1) edges frontier seen = KayoProg.run (__kayo_body_grow_down edges frontier seen) (runFuel kayo_grow_down_step __k) := by
  unfold __kayo_fn_grow_down_fuel
  rw [grow_down_raw_succ]
  cases KayoProg.run (__kayo_body_grow_down edges frontier seen) (runFuel kayo_grow_down_step __k) <;> rfl

theorem grow_down_dispatch (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    runFuel kayo_grow_down_step __k (.call_grow_down edges frontier seen) = tagOutcome kayo_grow_downOut.ret_grow_down (__kayo_fn_grow_down_fuel __k edges frontier seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [grow_down_raw_succ, grow_down_succ]

theorem grow_down_return_tag (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) (__out : kayo_grow_downOut)
    (__h : runFuel kayo_grow_down_step __k (.call_grow_down edges frontier seen) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_grow_down __v ∧ __kayo_fn_grow_down_fuel __k edges frontier seen = .ok __v := by
  rw [grow_down_dispatch] at __h
  cases __r : __kayo_fn_grow_down_fuel __k edges frontier seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem grow_down_request_eval {ε : Type} (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    KayoProg.eval (__kayo_req_grow_down (ε := ε) edges frontier seen) (runFuel kayo_grow_down_step __k) =
      match __kayo_fn_grow_down_fuel __k edges frontier seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_grow_down KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, grow_down_dispatch]
  cases __kayo_fn_grow_down_fuel __k edges frontier seen <;> rfl

theorem grow_down_request_run (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    KayoProg.run (__kayo_req_grow_down (ε := Empty) edges frontier seen) (runFuel kayo_grow_down_step __k) = __kayo_fn_grow_down_fuel __k edges frontier seen := by
  unfold KayoProg.run
  rw [grow_down_request_eval]
  cases __kayo_fn_grow_down_fuel __k edges frontier seen <;> rfl


end KayoSpec
