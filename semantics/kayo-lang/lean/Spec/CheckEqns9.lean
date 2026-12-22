module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem conflicting_type_zero (t : KType) :
    __kayo_fn_conflicting_type_fuel 0 t = .timeout := rfl

theorem conflicting_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step (__k + 1) (.call_conflicting_type t) =
      tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) kayo_conflicting_typeOut.ret_conflicting_type

theorem conflicting_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_conflicting_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) := by
  unfold __kayo_fn_conflicting_type_fuel
  rw [conflicting_type_raw_succ]
  cases KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) <;> rfl

theorem conflicting_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (__kayo_fn_conflicting_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [conflicting_type_raw_succ, conflicting_type_succ]

theorem conflicting_type_return_tag (__k : Nat) (t : KType) (__out : kayo_conflicting_typeOut)
    (__h : runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_conflicting_type __v ∧ __kayo_fn_conflicting_type_fuel __k t = .ok __v := by
  rw [conflicting_type_dispatch] at __h
  cases __r : __kayo_fn_conflicting_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem conflicting_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_conflicting_type (ε := ε) t) (runFuel kayo_conflicting_type_step __k) =
      match __kayo_fn_conflicting_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_conflicting_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, conflicting_type_dispatch]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl

theorem conflicting_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_conflicting_type (ε := Empty) t) (runFuel kayo_conflicting_type_step __k) = __kayo_fn_conflicting_type_fuel __k t := by
  unfold KayoProg.run
  rw [conflicting_type_request_eval]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl


theorem effective_emits_zero (m : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_effective_emits_fuel 0 m env fuel = .timeout := rfl

theorem effective_emits_raw_succ (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_effective_emits_step (__k + 1) (.call_effective_emits m env fuel) =
      tagOutcome kayo_effective_emitsOut.ret_effective_emits (KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) kayo_effective_emitsOut.ret_effective_emits

theorem effective_emits_succ (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_effective_emits_fuel (__k + 1) m env fuel = KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) := by
  unfold __kayo_fn_effective_emits_fuel
  rw [effective_emits_raw_succ]
  cases KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) <;> rfl

theorem effective_emits_dispatch (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_effective_emits_step __k (.call_effective_emits m env fuel) = tagOutcome kayo_effective_emitsOut.ret_effective_emits (__kayo_fn_effective_emits_fuel __k m env fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [effective_emits_raw_succ, effective_emits_succ]

theorem effective_emits_return_tag (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) (__out : kayo_effective_emitsOut)
    (__h : runFuel kayo_effective_emits_step __k (.call_effective_emits m env fuel) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_effective_emits __v ∧ __kayo_fn_effective_emits_fuel __k m env fuel = .ok __v := by
  rw [effective_emits_dispatch] at __h
  cases __r : __kayo_fn_effective_emits_fuel __k m env fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem effective_emits_request_eval {ε : Type} (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_effective_emits (ε := ε) m env fuel) (runFuel kayo_effective_emits_step __k) =
      match __kayo_fn_effective_emits_fuel __k m env fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_effective_emits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, effective_emits_dispatch]
  cases __kayo_fn_effective_emits_fuel __k m env fuel <;> rfl

theorem effective_emits_request_run (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.run (__kayo_req_effective_emits (ε := Empty) m env fuel) (runFuel kayo_effective_emits_step __k) = __kayo_fn_effective_emits_fuel __k m env fuel := by
  unfold KayoProg.run
  rw [effective_emits_request_eval]
  cases __kayo_fn_effective_emits_fuel __k m env fuel <;> rfl


theorem refinement_incompatible_zero (m : String) (base : String) (env : CheckEnv) :
    __kayo_fn_refinement_incompatible_fuel 0 m base env = .timeout := rfl

theorem refinement_incompatible_raw_succ (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    runFuel kayo_refinement_incompatible_step (__k + 1) (.call_refinement_incompatible m base env) =
      tagOutcome kayo_refinement_incompatibleOut.ret_refinement_incompatible (KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) kayo_refinement_incompatibleOut.ret_refinement_incompatible

theorem refinement_incompatible_succ (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    __kayo_fn_refinement_incompatible_fuel (__k + 1) m base env = KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) := by
  unfold __kayo_fn_refinement_incompatible_fuel
  rw [refinement_incompatible_raw_succ]
  cases KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) <;> rfl

theorem refinement_incompatible_dispatch (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    runFuel kayo_refinement_incompatible_step __k (.call_refinement_incompatible m base env) = tagOutcome kayo_refinement_incompatibleOut.ret_refinement_incompatible (__kayo_fn_refinement_incompatible_fuel __k m base env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refinement_incompatible_raw_succ, refinement_incompatible_succ]

theorem refinement_incompatible_return_tag (__k : Nat) (m : String) (base : String) (env : CheckEnv) (__out : kayo_refinement_incompatibleOut)
    (__h : runFuel kayo_refinement_incompatible_step __k (.call_refinement_incompatible m base env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_refinement_incompatible __v ∧ __kayo_fn_refinement_incompatible_fuel __k m base env = .ok __v := by
  rw [refinement_incompatible_dispatch] at __h
  cases __r : __kayo_fn_refinement_incompatible_fuel __k m base env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refinement_incompatible_request_eval {ε : Type} (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_refinement_incompatible (ε := ε) m base env) (runFuel kayo_refinement_incompatible_step __k) =
      match __kayo_fn_refinement_incompatible_fuel __k m base env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refinement_incompatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refinement_incompatible_dispatch]
  cases __kayo_fn_refinement_incompatible_fuel __k m base env <;> rfl

theorem refinement_incompatible_request_run (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    KayoProg.run (__kayo_req_refinement_incompatible (ε := Empty) m base env) (runFuel kayo_refinement_incompatible_step __k) = __kayo_fn_refinement_incompatible_fuel __k m base env := by
  unfold KayoProg.run
  rw [refinement_incompatible_request_eval]
  cases __kayo_fn_refinement_incompatible_fuel __k m base env <;> rfl


theorem machine_subsumes_loop_zero (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_machine_subsumes_loop_fuel 0 cur sup env fuel = .timeout := rfl

theorem machine_subsumes_loop_raw_succ (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_machine_subsumes_loop_step (__k + 1) (.call_machine_subsumes_loop cur sup env fuel) =
      tagOutcome kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop (KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop

theorem machine_subsumes_loop_succ (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_machine_subsumes_loop_fuel (__k + 1) cur sup env fuel = KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) := by
  unfold __kayo_fn_machine_subsumes_loop_fuel
  rw [machine_subsumes_loop_raw_succ]
  cases KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) <;> rfl

theorem machine_subsumes_loop_dispatch (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_machine_subsumes_loop_step __k (.call_machine_subsumes_loop cur sup env fuel) = tagOutcome kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop (__kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [machine_subsumes_loop_raw_succ, machine_subsumes_loop_succ]

theorem machine_subsumes_loop_return_tag (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) (__out : kayo_machine_subsumes_loopOut)
    (__h : runFuel kayo_machine_subsumes_loop_step __k (.call_machine_subsumes_loop cur sup env fuel) = .ok __out) :
    ∃ __v : Bool, __out = .ret_machine_subsumes_loop __v ∧ __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel = .ok __v := by
  rw [machine_subsumes_loop_dispatch] at __h
  cases __r : __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem machine_subsumes_loop_request_eval {ε : Type} (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_machine_subsumes_loop (ε := ε) cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) =
      match __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_machine_subsumes_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, machine_subsumes_loop_dispatch]
  cases __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rfl

theorem machine_subsumes_loop_request_run (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.run (__kayo_req_machine_subsumes_loop (ε := Empty) cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) = __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel := by
  unfold KayoProg.run
  rw [machine_subsumes_loop_request_eval]
  cases __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rfl


end KayoSpec
