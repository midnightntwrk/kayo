module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_machine_items_pipes_zero (items : (List KMachineItem)) :
    __kayo_fn_desugar_machine_items_pipes_fuel 0 items = .timeout := rfl

theorem desugar_machine_items_pipes_raw_succ (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_desugar_machine_items_pipes_step (__k + 1) (.call_desugar_machine_items_pipes items) =
      tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes

theorem desugar_machine_items_pipes_succ (__k : Nat) (items : (List KMachineItem)) :
    __kayo_fn_desugar_machine_items_pipes_fuel (__k + 1) items = KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_machine_items_pipes_fuel
  rw [desugar_machine_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) <;> rfl

theorem desugar_machine_items_pipes_dispatch (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items) = tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (__kayo_fn_desugar_machine_items_pipes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_machine_items_pipes_raw_succ, desugar_machine_items_pipes_succ]

theorem desugar_machine_items_pipes_return_tag (__k : Nat) (items : (List KMachineItem)) (__out : kayo_desugar_machine_items_pipesOut)
    (__h : runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items) = .ok __out) :
    ∃ __v : (Except String (List KMachineItem)), __out = .ret_desugar_machine_items_pipes __v ∧ __kayo_fn_desugar_machine_items_pipes_fuel __k items = .ok __v := by
  rw [desugar_machine_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_machine_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.eval (__kayo_req_desugar_machine_items_pipes (ε := ε) items) (runFuel kayo_desugar_machine_items_pipes_step __k) =
      match __kayo_fn_desugar_machine_items_pipes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_machine_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_machine_items_pipes_dispatch]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rfl

theorem desugar_machine_items_pipes_request_run (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.run (__kayo_req_desugar_machine_items_pipes (ε := Empty) items) (runFuel kayo_desugar_machine_items_pipes_step __k) = __kayo_fn_desugar_machine_items_pipes_fuel __k items := by
  unfold KayoProg.run
  rw [desugar_machine_items_pipes_request_eval]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rfl


end KayoSpec
