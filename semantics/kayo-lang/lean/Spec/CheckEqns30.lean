module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem match_useful_zero (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel 0 rows q env = .timeout := rfl

theorem match_useful_raw_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step (__k + 1) (.call_match_useful rows q env) =
      tagOutcome kayo_match_usefulOut.ret_match_useful (KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) kayo_match_usefulOut.ret_match_useful

theorem match_useful_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel (__k + 1) rows q env = KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) := by
  unfold __kayo_fn_match_useful_fuel
  rw [match_useful_raw_succ]
  cases KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) <;> rfl

theorem match_useful_dispatch (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step __k (.call_match_useful rows q env) = tagOutcome kayo_match_usefulOut.ret_match_useful (__kayo_fn_match_useful_fuel __k rows q env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_useful_raw_succ, match_useful_succ]

theorem match_useful_return_tag (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) (__out : kayo_match_usefulOut)
    (__h : runFuel kayo_match_useful_step __k (.call_match_useful rows q env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_match_useful __v ∧ __kayo_fn_match_useful_fuel __k rows q env = .ok __v := by
  rw [match_useful_dispatch] at __h
  cases __r : __kayo_fn_match_useful_fuel __k rows q env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_useful_request_eval {ε : Type} (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_match_useful (ε := ε) rows q env) (runFuel kayo_match_useful_step __k) =
      match __kayo_fn_match_useful_fuel __k rows q env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_useful_dispatch]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl

theorem match_useful_request_run (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_match_useful (ε := Empty) rows q env) (runFuel kayo_match_useful_step __k) = __kayo_fn_match_useful_fuel __k rows q env := by
  unfold KayoProg.run
  rw [match_useful_request_eval]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl


theorem any_head_useful_zero (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel 0 hs rows qs env = .timeout := rfl

theorem any_head_useful_raw_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step (__k + 1) (.call_any_head_useful hs rows qs env) =
      tagOutcome kayo_match_usefulOut.ret_any_head_useful (KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) kayo_match_usefulOut.ret_any_head_useful

theorem any_head_useful_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel (__k + 1) hs rows qs env = KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) := by
  unfold __kayo_fn_any_head_useful_fuel
  rw [any_head_useful_raw_succ]
  cases KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) <;> rfl

theorem any_head_useful_dispatch (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step __k (.call_any_head_useful hs rows qs env) = tagOutcome kayo_match_usefulOut.ret_any_head_useful (__kayo_fn_any_head_useful_fuel __k hs rows qs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [any_head_useful_raw_succ, any_head_useful_succ]

theorem any_head_useful_return_tag (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) (__out : kayo_match_usefulOut)
    (__h : runFuel kayo_match_useful_step __k (.call_any_head_useful hs rows qs env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_any_head_useful __v ∧ __kayo_fn_any_head_useful_fuel __k hs rows qs env = .ok __v := by
  rw [any_head_useful_dispatch] at __h
  cases __r : __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem any_head_useful_request_eval {ε : Type} (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_any_head_useful (ε := ε) hs rows qs env) (runFuel kayo_match_useful_step __k) =
      match __kayo_fn_any_head_useful_fuel __k hs rows qs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_any_head_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, any_head_useful_dispatch]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl

theorem any_head_useful_request_run (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_any_head_useful (ε := Empty) hs rows qs env) (runFuel kayo_match_useful_step __k) = __kayo_fn_any_head_useful_fuel __k hs rows qs env := by
  unfold KayoProg.run
  rw [any_head_useful_request_eval]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl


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


end KayoSpec
