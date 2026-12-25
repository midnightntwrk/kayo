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

theorem open_level_zero (depth : Int) :
    __kayo_fn_open_level_fuel 0 depth = .timeout := rfl

theorem open_level_raw_succ (__k : Nat) (depth : Int) :
    runFuel kayo_open_level_step (__k + 1) (.call_open_level depth) =
      tagOutcome kayo_open_levelOut.ret_open_level (KayoProg.run (__kayo_body_open_level depth) (runFuel kayo_open_level_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_level depth) (runFuel kayo_open_level_step __k) kayo_open_levelOut.ret_open_level

theorem open_level_succ (__k : Nat) (depth : Int) :
    __kayo_fn_open_level_fuel (__k + 1) depth = KayoProg.run (__kayo_body_open_level depth) (runFuel kayo_open_level_step __k) := by
  unfold __kayo_fn_open_level_fuel
  rw [open_level_raw_succ]
  cases KayoProg.run (__kayo_body_open_level depth) (runFuel kayo_open_level_step __k) <;> rfl

theorem open_level_dispatch (__k : Nat) (depth : Int) :
    runFuel kayo_open_level_step __k (.call_open_level depth) = tagOutcome kayo_open_levelOut.ret_open_level (__kayo_fn_open_level_fuel __k depth) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_level_raw_succ, open_level_succ]

theorem open_level_return_tag (__k : Nat) (depth : Int) (__out : kayo_open_levelOut)
    (__h : runFuel kayo_open_level_step __k (.call_open_level depth) = .ok __out) :
    ∃ __v : String, __out = .ret_open_level __v ∧ __kayo_fn_open_level_fuel __k depth = .ok __v := by
  rw [open_level_dispatch] at __h
  cases __r : __kayo_fn_open_level_fuel __k depth <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_level_request_eval {ε : Type} (__k : Nat) (depth : Int) :
    KayoProg.eval (__kayo_req_open_level (ε := ε) depth) (runFuel kayo_open_level_step __k) =
      match __kayo_fn_open_level_fuel __k depth with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_level KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_level_dispatch]
  cases __kayo_fn_open_level_fuel __k depth <;> rfl

theorem open_level_request_run (__k : Nat) (depth : Int) :
    KayoProg.run (__kayo_req_open_level (ε := Empty) depth) (runFuel kayo_open_level_step __k) = __kayo_fn_open_level_fuel __k depth := by
  unfold KayoProg.run
  rw [open_level_request_eval]
  cases __kayo_fn_open_level_fuel __k depth <;> rfl


theorem desugar_tape_or_inits_pipes_zero (xs : (List KTapeOrInit)) (cs : NatScope) :
    __kayo_fn_desugar_tape_or_inits_pipes_fuel 0 xs cs = .timeout := rfl

theorem desugar_tape_or_inits_pipes_raw_succ (__k : Nat) (xs : (List KTapeOrInit)) (cs : NatScope) :
    runFuel kayo_desugar_tape_or_inits_pipes_step (__k + 1) (.call_desugar_tape_or_inits_pipes xs cs) =
      tagOutcome kayo_desugar_tape_or_inits_pipesOut.ret_desugar_tape_or_inits_pipes (KayoProg.run (__kayo_body_desugar_tape_or_inits_pipes xs cs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tape_or_inits_pipes xs cs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) kayo_desugar_tape_or_inits_pipesOut.ret_desugar_tape_or_inits_pipes

theorem desugar_tape_or_inits_pipes_succ (__k : Nat) (xs : (List KTapeOrInit)) (cs : NatScope) :
    __kayo_fn_desugar_tape_or_inits_pipes_fuel (__k + 1) xs cs = KayoProg.run (__kayo_body_desugar_tape_or_inits_pipes xs cs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) := by
  unfold __kayo_fn_desugar_tape_or_inits_pipes_fuel
  rw [desugar_tape_or_inits_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tape_or_inits_pipes xs cs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) <;> rfl

theorem desugar_tape_or_inits_pipes_dispatch (__k : Nat) (xs : (List KTapeOrInit)) (cs : NatScope) :
    runFuel kayo_desugar_tape_or_inits_pipes_step __k (.call_desugar_tape_or_inits_pipes xs cs) = tagOutcome kayo_desugar_tape_or_inits_pipesOut.ret_desugar_tape_or_inits_pipes (__kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tape_or_inits_pipes_raw_succ, desugar_tape_or_inits_pipes_succ]

theorem desugar_tape_or_inits_pipes_return_tag (__k : Nat) (xs : (List KTapeOrInit)) (cs : NatScope) (__out : kayo_desugar_tape_or_inits_pipesOut)
    (__h : runFuel kayo_desugar_tape_or_inits_pipes_step __k (.call_desugar_tape_or_inits_pipes xs cs) = .ok __out) :
    ∃ __v : (Except String (List KTapeOrInit)), __out = .ret_desugar_tape_or_inits_pipes __v ∧ __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs cs = .ok __v := by
  rw [desugar_tape_or_inits_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tape_or_inits_pipes_request_eval {ε : Type} (__k : Nat) (xs : (List KTapeOrInit)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_tape_or_inits_pipes (ε := ε) xs cs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) =
      match __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tape_or_inits_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tape_or_inits_pipes_dispatch]
  cases __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs cs <;> rfl

theorem desugar_tape_or_inits_pipes_request_run (__k : Nat) (xs : (List KTapeOrInit)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_tape_or_inits_pipes (ε := Empty) xs cs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) = __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs cs := by
  unfold KayoProg.run
  rw [desugar_tape_or_inits_pipes_request_eval]
  cases __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs cs <;> rfl


end KayoSpec
