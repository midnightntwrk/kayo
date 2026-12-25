module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem calls_reach_zero (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    __kayo_fn_calls_reach_fuel 0 graph todo target seen = .timeout := rfl

theorem calls_reach_raw_succ (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    runFuel kayo_calls_reach_step (__k + 1) (.call_calls_reach graph todo target seen) =
      tagOutcome kayo_calls_reachOut.ret_calls_reach (KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) kayo_calls_reachOut.ret_calls_reach

theorem calls_reach_succ (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    __kayo_fn_calls_reach_fuel (__k + 1) graph todo target seen = KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) := by
  unfold __kayo_fn_calls_reach_fuel
  rw [calls_reach_raw_succ]
  cases KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) <;> rfl

theorem calls_reach_dispatch (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    runFuel kayo_calls_reach_step __k (.call_calls_reach graph todo target seen) = tagOutcome kayo_calls_reachOut.ret_calls_reach (__kayo_fn_calls_reach_fuel __k graph todo target seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_reach_raw_succ, calls_reach_succ]

theorem calls_reach_return_tag (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) (__out : kayo_calls_reachOut)
    (__h : runFuel kayo_calls_reach_step __k (.call_calls_reach graph todo target seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_reach __v ∧ __kayo_fn_calls_reach_fuel __k graph todo target seen = .ok __v := by
  rw [calls_reach_dispatch] at __h
  cases __r : __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_reach_request_eval {ε : Type} (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    KayoProg.eval (__kayo_req_calls_reach (ε := ε) graph todo target seen) (runFuel kayo_calls_reach_step __k) =
      match __kayo_fn_calls_reach_fuel __k graph todo target seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_reach_dispatch]
  cases __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rfl

theorem calls_reach_request_run (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    KayoProg.run (__kayo_req_calls_reach (ε := Empty) graph todo target seen) (runFuel kayo_calls_reach_step __k) = __kayo_fn_calls_reach_fuel __k graph todo target seen := by
  unfold KayoProg.run
  rw [calls_reach_request_eval]
  cases __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rfl


end KayoSpec
