module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem apart_name_zero (env : Env) (keys : (List String)) (n : String) (s : KoreSort) :
    __kayo_fn_apart_name_fuel 0 env keys n s = .timeout := rfl

theorem apart_name_raw_succ (__k : Nat) (env : Env) (keys : (List String)) (n : String) (s : KoreSort) :
    runFuel kayo_apart_name_step (__k + 1) (.call_apart_name env keys n s) =
      tagOutcome kayo_apart_nameOut.ret_apart_name (KayoProg.run (__kayo_body_apart_name env keys n s) (runFuel kayo_apart_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_apart_name env keys n s) (runFuel kayo_apart_name_step __k) kayo_apart_nameOut.ret_apart_name

theorem apart_name_succ (__k : Nat) (env : Env) (keys : (List String)) (n : String) (s : KoreSort) :
    __kayo_fn_apart_name_fuel (__k + 1) env keys n s = KayoProg.run (__kayo_body_apart_name env keys n s) (runFuel kayo_apart_name_step __k) := by
  unfold __kayo_fn_apart_name_fuel
  rw [apart_name_raw_succ]
  cases KayoProg.run (__kayo_body_apart_name env keys n s) (runFuel kayo_apart_name_step __k) <;> rfl

theorem apart_name_dispatch (__k : Nat) (env : Env) (keys : (List String)) (n : String) (s : KoreSort) :
    runFuel kayo_apart_name_step __k (.call_apart_name env keys n s) = tagOutcome kayo_apart_nameOut.ret_apart_name (__kayo_fn_apart_name_fuel __k env keys n s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [apart_name_raw_succ, apart_name_succ]

theorem apart_name_return_tag (__k : Nat) (env : Env) (keys : (List String)) (n : String) (s : KoreSort) (__out : kayo_apart_nameOut)
    (__h : runFuel kayo_apart_name_step __k (.call_apart_name env keys n s) = .ok __out) :
    ∃ __v : String, __out = .ret_apart_name __v ∧ __kayo_fn_apart_name_fuel __k env keys n s = .ok __v := by
  rw [apart_name_dispatch] at __h
  cases __r : __kayo_fn_apart_name_fuel __k env keys n s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem apart_name_request_eval {ε : Type} (__k : Nat) (env : Env) (keys : (List String)) (n : String) (s : KoreSort) :
    KayoProg.eval (__kayo_req_apart_name (ε := ε) env keys n s) (runFuel kayo_apart_name_step __k) =
      match __kayo_fn_apart_name_fuel __k env keys n s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_apart_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, apart_name_dispatch]
  cases __kayo_fn_apart_name_fuel __k env keys n s <;> rfl

theorem apart_name_request_run (__k : Nat) (env : Env) (keys : (List String)) (n : String) (s : KoreSort) :
    KayoProg.run (__kayo_req_apart_name (ε := Empty) env keys n s) (runFuel kayo_apart_name_step __k) = __kayo_fn_apart_name_fuel __k env keys n s := by
  unfold KayoProg.run
  rw [apart_name_request_eval]
  cases __kayo_fn_apart_name_fuel __k env keys n s <;> rfl


theorem some_value_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_some_value_fuel 0 th p = .timeout := rfl

theorem some_value_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_some_value_step (__k + 1) (.call_some_value th p) =
      tagOutcome kayo_some_valueOut.ret_some_value (KayoProg.run (__kayo_body_some_value th p) (runFuel kayo_some_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_some_value th p) (runFuel kayo_some_value_step __k) kayo_some_valueOut.ret_some_value

theorem some_value_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_some_value_fuel (__k + 1) th p = KayoProg.run (__kayo_body_some_value th p) (runFuel kayo_some_value_step __k) := by
  unfold __kayo_fn_some_value_fuel
  rw [some_value_raw_succ]
  cases KayoProg.run (__kayo_body_some_value th p) (runFuel kayo_some_value_step __k) <;> rfl

theorem some_value_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_some_value_step __k (.call_some_value th p) = tagOutcome kayo_some_valueOut.ret_some_value (__kayo_fn_some_value_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [some_value_raw_succ, some_value_succ]

theorem some_value_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_some_valueOut)
    (__h : runFuel kayo_some_value_step __k (.call_some_value th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_some_value __v ∧ __kayo_fn_some_value_fuel __k th p = .ok __v := by
  rw [some_value_dispatch] at __h
  cases __r : __kayo_fn_some_value_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem some_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_some_value (ε := ε) th p) (runFuel kayo_some_value_step __k) =
      match __kayo_fn_some_value_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_some_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, some_value_dispatch]
  cases __kayo_fn_some_value_fuel __k th p <;> rfl

theorem some_value_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_some_value (ε := Empty) th p) (runFuel kayo_some_value_step __k) = __kayo_fn_some_value_fuel __k th p := by
  unfold KayoProg.run
  rw [some_value_request_eval]
  cases __kayo_fn_some_value_fuel __k th p <;> rfl


end KayoSpec
