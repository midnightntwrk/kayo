module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_args_off_zero (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) :
    __kayo_fn_gk_args_off_fuel 0 cx ls ws xs = .timeout := rfl

theorem gk_args_off_raw_succ (__k : Nat) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) :
    runFuel kayo_gk_args_off_step (__k + 1) (.call_gk_args_off cx ls ws xs) =
      tagOutcome kayo_gk_args_offOut.ret_gk_args_off (KayoProg.run (__kayo_body_gk_args_off cx ls ws xs) (runFuel kayo_gk_args_off_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_args_off cx ls ws xs) (runFuel kayo_gk_args_off_step __k) kayo_gk_args_offOut.ret_gk_args_off

theorem gk_args_off_succ (__k : Nat) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) :
    __kayo_fn_gk_args_off_fuel (__k + 1) cx ls ws xs = KayoProg.run (__kayo_body_gk_args_off cx ls ws xs) (runFuel kayo_gk_args_off_step __k) := by
  unfold __kayo_fn_gk_args_off_fuel
  rw [gk_args_off_raw_succ]
  cases KayoProg.run (__kayo_body_gk_args_off cx ls ws xs) (runFuel kayo_gk_args_off_step __k) <;> rfl

theorem gk_args_off_dispatch (__k : Nat) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) :
    runFuel kayo_gk_args_off_step __k (.call_gk_args_off cx ls ws xs) = tagOutcome kayo_gk_args_offOut.ret_gk_args_off (__kayo_fn_gk_args_off_fuel __k cx ls ws xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_args_off_raw_succ, gk_args_off_succ]

theorem gk_args_off_return_tag (__k : Nat) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) (__out : kayo_gk_args_offOut)
    (__h : runFuel kayo_gk_args_off_step __k (.call_gk_args_off cx ls ws xs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_args_off __v ∧ __kayo_fn_gk_args_off_fuel __k cx ls ws xs = .ok __v := by
  rw [gk_args_off_dispatch] at __h
  cases __r : __kayo_fn_gk_args_off_fuel __k cx ls ws xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_args_off_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_gk_args_off (ε := ε) cx ls ws xs) (runFuel kayo_gk_args_off_step __k) =
      match __kayo_fn_gk_args_off_fuel __k cx ls ws xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_args_off KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_args_off_dispatch]
  cases __kayo_fn_gk_args_off_fuel __k cx ls ws xs <;> rfl

theorem gk_args_off_request_run (__k : Nat) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_gk_args_off (ε := Empty) cx ls ws xs) (runFuel kayo_gk_args_off_step __k) = __kayo_fn_gk_args_off_fuel __k cx ls ws xs := by
  unfold KayoProg.run
  rw [gk_args_off_request_eval]
  cases __kayo_fn_gk_args_off_fuel __k cx ls ws xs <;> rfl


theorem gk_off_cast_zero (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) :
    __kayo_fn_gk_off_cast_fuel 0 cx lo hi x = .timeout := rfl

theorem gk_off_cast_raw_succ (__k : Nat) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) :
    runFuel kayo_gk_args_off_step (__k + 1) (.call_gk_off_cast cx lo hi x) =
      tagOutcome kayo_gk_args_offOut.ret_gk_off_cast (KayoProg.run (__kayo_body_gk_off_cast cx lo hi x) (runFuel kayo_gk_args_off_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_off_cast cx lo hi x) (runFuel kayo_gk_args_off_step __k) kayo_gk_args_offOut.ret_gk_off_cast

theorem gk_off_cast_succ (__k : Nat) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) :
    __kayo_fn_gk_off_cast_fuel (__k + 1) cx lo hi x = KayoProg.run (__kayo_body_gk_off_cast cx lo hi x) (runFuel kayo_gk_args_off_step __k) := by
  unfold __kayo_fn_gk_off_cast_fuel
  rw [gk_off_cast_raw_succ]
  cases KayoProg.run (__kayo_body_gk_off_cast cx lo hi x) (runFuel kayo_gk_args_off_step __k) <;> rfl

theorem gk_off_cast_dispatch (__k : Nat) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) :
    runFuel kayo_gk_args_off_step __k (.call_gk_off_cast cx lo hi x) = tagOutcome kayo_gk_args_offOut.ret_gk_off_cast (__kayo_fn_gk_off_cast_fuel __k cx lo hi x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_off_cast_raw_succ, gk_off_cast_succ]

theorem gk_off_cast_return_tag (__k : Nat) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) (__out : kayo_gk_args_offOut)
    (__h : runFuel kayo_gk_args_off_step __k (.call_gk_off_cast cx lo hi x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_off_cast __v ∧ __kayo_fn_gk_off_cast_fuel __k cx lo hi x = .ok __v := by
  rw [gk_off_cast_dispatch] at __h
  cases __r : __kayo_fn_gk_off_cast_fuel __k cx lo hi x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_off_cast_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) :
    KayoProg.eval (__kayo_req_gk_off_cast (ε := ε) cx lo hi x) (runFuel kayo_gk_args_off_step __k) =
      match __kayo_fn_gk_off_cast_fuel __k cx lo hi x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_off_cast KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_off_cast_dispatch]
  cases __kayo_fn_gk_off_cast_fuel __k cx lo hi x <;> rfl

theorem gk_off_cast_request_run (__k : Nat) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) :
    KayoProg.run (__kayo_req_gk_off_cast (ε := Empty) cx lo hi x) (runFuel kayo_gk_args_off_step __k) = __kayo_fn_gk_off_cast_fuel __k cx lo hi x := by
  unfold KayoProg.run
  rw [gk_off_cast_request_eval]
  cases __kayo_fn_gk_off_cast_fuel __k cx lo hi x <;> rfl


theorem gk_uncovered_zero (cx : GkCx) (x : KorePattern) :
    __kayo_fn_gk_uncovered_fuel 0 cx x = .timeout := rfl

theorem gk_uncovered_raw_succ (__k : Nat) (cx : GkCx) (x : KorePattern) :
    runFuel kayo_gk_args_off_step (__k + 1) (.call_gk_uncovered cx x) =
      tagOutcome kayo_gk_args_offOut.ret_gk_uncovered (KayoProg.run (__kayo_body_gk_uncovered cx x) (runFuel kayo_gk_args_off_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_uncovered cx x) (runFuel kayo_gk_args_off_step __k) kayo_gk_args_offOut.ret_gk_uncovered

theorem gk_uncovered_succ (__k : Nat) (cx : GkCx) (x : KorePattern) :
    __kayo_fn_gk_uncovered_fuel (__k + 1) cx x = KayoProg.run (__kayo_body_gk_uncovered cx x) (runFuel kayo_gk_args_off_step __k) := by
  unfold __kayo_fn_gk_uncovered_fuel
  rw [gk_uncovered_raw_succ]
  cases KayoProg.run (__kayo_body_gk_uncovered cx x) (runFuel kayo_gk_args_off_step __k) <;> rfl

theorem gk_uncovered_dispatch (__k : Nat) (cx : GkCx) (x : KorePattern) :
    runFuel kayo_gk_args_off_step __k (.call_gk_uncovered cx x) = tagOutcome kayo_gk_args_offOut.ret_gk_uncovered (__kayo_fn_gk_uncovered_fuel __k cx x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_uncovered_raw_succ, gk_uncovered_succ]

theorem gk_uncovered_return_tag (__k : Nat) (cx : GkCx) (x : KorePattern) (__out : kayo_gk_args_offOut)
    (__h : runFuel kayo_gk_args_off_step __k (.call_gk_uncovered cx x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_uncovered __v ∧ __kayo_fn_gk_uncovered_fuel __k cx x = .ok __v := by
  rw [gk_uncovered_dispatch] at __h
  cases __r : __kayo_fn_gk_uncovered_fuel __k cx x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_uncovered_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (x : KorePattern) :
    KayoProg.eval (__kayo_req_gk_uncovered (ε := ε) cx x) (runFuel kayo_gk_args_off_step __k) =
      match __kayo_fn_gk_uncovered_fuel __k cx x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_uncovered KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_uncovered_dispatch]
  cases __kayo_fn_gk_uncovered_fuel __k cx x <;> rfl

theorem gk_uncovered_request_run (__k : Nat) (cx : GkCx) (x : KorePattern) :
    KayoProg.run (__kayo_req_gk_uncovered (ε := Empty) cx x) (runFuel kayo_gk_args_off_step __k) = __kayo_fn_gk_uncovered_fuel __k cx x := by
  unfold KayoProg.run
  rw [gk_uncovered_request_eval]
  cases __kayo_fn_gk_uncovered_fuel __k cx x <;> rfl


end KayoSpec
