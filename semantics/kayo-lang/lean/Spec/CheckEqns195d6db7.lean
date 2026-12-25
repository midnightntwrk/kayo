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

theorem measured_fn_in_cycle_zero (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    __kayo_fn_measured_fn_in_cycle_fuel 0 graph nodes = .timeout := rfl

theorem measured_fn_in_cycle_raw_succ (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    runFuel kayo_measured_fn_in_cycle_step (__k + 1) (.call_measured_fn_in_cycle graph nodes) =
      tagOutcome kayo_measured_fn_in_cycleOut.ret_measured_fn_in_cycle (KayoProg.run (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) kayo_measured_fn_in_cycleOut.ret_measured_fn_in_cycle

theorem measured_fn_in_cycle_succ (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    __kayo_fn_measured_fn_in_cycle_fuel (__k + 1) graph nodes = KayoProg.run (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) := by
  unfold __kayo_fn_measured_fn_in_cycle_fuel
  rw [measured_fn_in_cycle_raw_succ]
  cases KayoProg.run (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) <;> rfl

theorem measured_fn_in_cycle_dispatch (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    runFuel kayo_measured_fn_in_cycle_step __k (.call_measured_fn_in_cycle graph nodes) = tagOutcome kayo_measured_fn_in_cycleOut.ret_measured_fn_in_cycle (__kayo_fn_measured_fn_in_cycle_fuel __k graph nodes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [measured_fn_in_cycle_raw_succ, measured_fn_in_cycle_succ]

theorem measured_fn_in_cycle_return_tag (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) (__out : kayo_measured_fn_in_cycleOut)
    (__h : runFuel kayo_measured_fn_in_cycle_step __k (.call_measured_fn_in_cycle graph nodes) = .ok __out) :
    ∃ __v : Bool, __out = .ret_measured_fn_in_cycle __v ∧ __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes = .ok __v := by
  rw [measured_fn_in_cycle_dispatch] at __h
  cases __r : __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem measured_fn_in_cycle_request_eval {ε : Type} (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    KayoProg.eval (__kayo_req_measured_fn_in_cycle (ε := ε) graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) =
      match __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_measured_fn_in_cycle KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, measured_fn_in_cycle_dispatch]
  cases __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes <;> rfl

theorem measured_fn_in_cycle_request_run (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    KayoProg.run (__kayo_req_measured_fn_in_cycle (ε := Empty) graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) = __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes := by
  unfold KayoProg.run
  rw [measured_fn_in_cycle_request_eval]
  cases __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes <;> rfl


theorem check_mutual_recursion_measures_zero (prog : KProgram) :
    __kayo_fn_check_mutual_recursion_measures_fuel 0 prog = .timeout := rfl

theorem check_mutual_recursion_measures_raw_succ (__k : Nat) (prog : KProgram) :
    runFuel kayo_check_mutual_recursion_measures_step (__k + 1) (.call_check_mutual_recursion_measures prog) =
      tagOutcome kayo_check_mutual_recursion_measuresOut.ret_check_mutual_recursion_measures (KayoProg.run (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k) kayo_check_mutual_recursion_measuresOut.ret_check_mutual_recursion_measures

theorem check_mutual_recursion_measures_succ (__k : Nat) (prog : KProgram) :
    __kayo_fn_check_mutual_recursion_measures_fuel (__k + 1) prog = KayoProg.run (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k) := by
  unfold __kayo_fn_check_mutual_recursion_measures_fuel
  rw [check_mutual_recursion_measures_raw_succ]
  cases KayoProg.run (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k) <;> rfl

theorem check_mutual_recursion_measures_dispatch (__k : Nat) (prog : KProgram) :
    runFuel kayo_check_mutual_recursion_measures_step __k (.call_check_mutual_recursion_measures prog) = tagOutcome kayo_check_mutual_recursion_measuresOut.ret_check_mutual_recursion_measures (__kayo_fn_check_mutual_recursion_measures_fuel __k prog) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_mutual_recursion_measures_raw_succ, check_mutual_recursion_measures_succ]

theorem check_mutual_recursion_measures_return_tag (__k : Nat) (prog : KProgram) (__out : kayo_check_mutual_recursion_measuresOut)
    (__h : runFuel kayo_check_mutual_recursion_measures_step __k (.call_check_mutual_recursion_measures prog) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_mutual_recursion_measures __v ∧ __kayo_fn_check_mutual_recursion_measures_fuel __k prog = .ok __v := by
  rw [check_mutual_recursion_measures_dispatch] at __h
  cases __r : __kayo_fn_check_mutual_recursion_measures_fuel __k prog <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_mutual_recursion_measures_request_eval {ε : Type} (__k : Nat) (prog : KProgram) :
    KayoProg.eval (__kayo_req_check_mutual_recursion_measures (ε := ε) prog) (runFuel kayo_check_mutual_recursion_measures_step __k) =
      match __kayo_fn_check_mutual_recursion_measures_fuel __k prog with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_mutual_recursion_measures KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_mutual_recursion_measures_dispatch]
  cases __kayo_fn_check_mutual_recursion_measures_fuel __k prog <;> rfl

theorem check_mutual_recursion_measures_request_run (__k : Nat) (prog : KProgram) :
    KayoProg.run (__kayo_req_check_mutual_recursion_measures (ε := Empty) prog) (runFuel kayo_check_mutual_recursion_measures_step __k) = __kayo_fn_check_mutual_recursion_measures_fuel __k prog := by
  unfold KayoProg.run
  rw [check_mutual_recursion_measures_request_eval]
  cases __kayo_fn_check_mutual_recursion_measures_fuel __k prog <;> rfl


end KayoSpec
