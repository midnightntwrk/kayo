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

theorem desugar_stmts_pipes_zero (stmts : (List KStmt)) (cs : NatScope) :
    __kayo_fn_desugar_stmts_pipes_fuel 0 stmts cs = .timeout := rfl

theorem desugar_stmts_pipes_raw_succ (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    runFuel kayo_desugar_stmts_pipes_step (__k + 1) (.call_desugar_stmts_pipes stmts cs) =
      tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (KayoProg.run (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes

theorem desugar_stmts_pipes_succ (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    __kayo_fn_desugar_stmts_pipes_fuel (__k + 1) stmts cs = KayoProg.run (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) := by
  unfold __kayo_fn_desugar_stmts_pipes_fuel
  rw [desugar_stmts_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) <;> rfl

theorem desugar_stmts_pipes_dispatch (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts cs) = tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (__kayo_fn_desugar_stmts_pipes_fuel __k stmts cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_stmts_pipes_raw_succ, desugar_stmts_pipes_succ]

theorem desugar_stmts_pipes_return_tag (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) (__out : kayo_desugar_stmts_pipesOut)
    (__h : runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts cs) = .ok __out) :
    ∃ __v : (Except String (List KStmt)), __out = .ret_desugar_stmts_pipes __v ∧ __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs = .ok __v := by
  rw [desugar_stmts_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_stmts_pipes_request_eval {ε : Type} (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_stmts_pipes (ε := ε) stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) =
      match __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_stmts_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_stmts_pipes_dispatch]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs <;> rfl

theorem desugar_stmts_pipes_request_run (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_stmts_pipes (ε := Empty) stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) = __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs := by
  unfold KayoProg.run
  rw [desugar_stmts_pipes_request_eval]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs <;> rfl


theorem desugar_machine_items_pipes_zero (items : (List KMachineItem)) (cs : NatScope) :
    __kayo_fn_desugar_machine_items_pipes_fuel 0 items cs = .timeout := rfl

theorem desugar_machine_items_pipes_raw_succ (__k : Nat) (items : (List KMachineItem)) (cs : NatScope) :
    runFuel kayo_desugar_machine_items_pipes_step (__k + 1) (.call_desugar_machine_items_pipes items cs) =
      tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (KayoProg.run (__kayo_body_desugar_machine_items_pipes items cs) (runFuel kayo_desugar_machine_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_machine_items_pipes items cs) (runFuel kayo_desugar_machine_items_pipes_step __k) kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes

theorem desugar_machine_items_pipes_succ (__k : Nat) (items : (List KMachineItem)) (cs : NatScope) :
    __kayo_fn_desugar_machine_items_pipes_fuel (__k + 1) items cs = KayoProg.run (__kayo_body_desugar_machine_items_pipes items cs) (runFuel kayo_desugar_machine_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_machine_items_pipes_fuel
  rw [desugar_machine_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_machine_items_pipes items cs) (runFuel kayo_desugar_machine_items_pipes_step __k) <;> rfl

theorem desugar_machine_items_pipes_dispatch (__k : Nat) (items : (List KMachineItem)) (cs : NatScope) :
    runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items cs) = tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (__kayo_fn_desugar_machine_items_pipes_fuel __k items cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_machine_items_pipes_raw_succ, desugar_machine_items_pipes_succ]

theorem desugar_machine_items_pipes_return_tag (__k : Nat) (items : (List KMachineItem)) (cs : NatScope) (__out : kayo_desugar_machine_items_pipesOut)
    (__h : runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items cs) = .ok __out) :
    ∃ __v : (Except String (List KMachineItem)), __out = .ret_desugar_machine_items_pipes __v ∧ __kayo_fn_desugar_machine_items_pipes_fuel __k items cs = .ok __v := by
  rw [desugar_machine_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_machine_items_pipes_fuel __k items cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_machine_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KMachineItem)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_machine_items_pipes (ε := ε) items cs) (runFuel kayo_desugar_machine_items_pipes_step __k) =
      match __kayo_fn_desugar_machine_items_pipes_fuel __k items cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_machine_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_machine_items_pipes_dispatch]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items cs <;> rfl

theorem desugar_machine_items_pipes_request_run (__k : Nat) (items : (List KMachineItem)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_machine_items_pipes (ε := Empty) items cs) (runFuel kayo_desugar_machine_items_pipes_step __k) = __kayo_fn_desugar_machine_items_pipes_fuel __k items cs := by
  unfold KayoProg.run
  rw [desugar_machine_items_pipes_request_eval]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items cs <;> rfl


theorem check_resource_calls_zero (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) :
    __kayo_fn_check_resource_calls_fuel 0 todo mods seen = .timeout := rfl

theorem check_resource_calls_raw_succ (__k : Nat) (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) :
    runFuel kayo_check_resource_calls_step (__k + 1) (.call_check_resource_calls todo mods seen) =
      tagOutcome kayo_check_resource_callsOut.ret_check_resource_calls (KayoProg.run (__kayo_body_check_resource_calls todo mods seen) (runFuel kayo_check_resource_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_resource_calls todo mods seen) (runFuel kayo_check_resource_calls_step __k) kayo_check_resource_callsOut.ret_check_resource_calls

theorem check_resource_calls_succ (__k : Nat) (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) :
    __kayo_fn_check_resource_calls_fuel (__k + 1) todo mods seen = KayoProg.run (__kayo_body_check_resource_calls todo mods seen) (runFuel kayo_check_resource_calls_step __k) := by
  unfold __kayo_fn_check_resource_calls_fuel
  rw [check_resource_calls_raw_succ]
  cases KayoProg.run (__kayo_body_check_resource_calls todo mods seen) (runFuel kayo_check_resource_calls_step __k) <;> rfl

theorem check_resource_calls_dispatch (__k : Nat) (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) :
    runFuel kayo_check_resource_calls_step __k (.call_check_resource_calls todo mods seen) = tagOutcome kayo_check_resource_callsOut.ret_check_resource_calls (__kayo_fn_check_resource_calls_fuel __k todo mods seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_resource_calls_raw_succ, check_resource_calls_succ]

theorem check_resource_calls_return_tag (__k : Nat) (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) (__out : kayo_check_resource_callsOut)
    (__h : runFuel kayo_check_resource_calls_step __k (.call_check_resource_calls todo mods seen) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_resource_calls __v ∧ __kayo_fn_check_resource_calls_fuel __k todo mods seen = .ok __v := by
  rw [check_resource_calls_dispatch] at __h
  cases __r : __kayo_fn_check_resource_calls_fuel __k todo mods seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_resource_calls_request_eval {ε : Type} (__k : Nat) (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) :
    KayoProg.eval (__kayo_req_check_resource_calls (ε := ε) todo mods seen) (runFuel kayo_check_resource_calls_step __k) =
      match __kayo_fn_check_resource_calls_fuel __k todo mods seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_resource_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_resource_calls_dispatch]
  cases __kayo_fn_check_resource_calls_fuel __k todo mods seen <;> rfl

theorem check_resource_calls_request_run (__k : Nat) (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) :
    KayoProg.run (__kayo_req_check_resource_calls (ε := Empty) todo mods seen) (runFuel kayo_check_resource_calls_step __k) = __kayo_fn_check_resource_calls_fuel __k todo mods seen := by
  unfold KayoProg.run
  rw [check_resource_calls_request_eval]
  cases __kayo_fn_check_resource_calls_fuel __k todo mods seen <;> rfl


end KayoSpec
