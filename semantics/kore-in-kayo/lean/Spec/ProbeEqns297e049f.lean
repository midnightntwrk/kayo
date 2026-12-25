module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem held_each_zero (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    __kayo_fn_held_each_fuel 0 a heads ps vs = .timeout := rfl

theorem held_each_raw_succ (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    runFuel kayo_held_each_step (__k + 1) (.call_held_each a heads ps vs) =
      tagOutcome kayo_held_eachOut.ret_held_each (KayoProg.run (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k) kayo_held_eachOut.ret_held_each

theorem held_each_succ (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    __kayo_fn_held_each_fuel (__k + 1) a heads ps vs = KayoProg.run (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k) := by
  unfold __kayo_fn_held_each_fuel
  rw [held_each_raw_succ]
  cases KayoProg.run (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k) <;> rfl

theorem held_each_dispatch (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    runFuel kayo_held_each_step __k (.call_held_each a heads ps vs) = tagOutcome kayo_held_eachOut.ret_held_each (__kayo_fn_held_each_fuel __k a heads ps vs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_each_raw_succ, held_each_succ]

theorem held_each_return_tag (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) (__out : kayo_held_eachOut)
    (__h : runFuel kayo_held_each_step __k (.call_held_each a heads ps vs) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_held_each __v ∧ __kayo_fn_held_each_fuel __k a heads ps vs = .ok __v := by
  rw [held_each_dispatch] at __h
  cases __r : __kayo_fn_held_each_fuel __k a heads ps vs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_each_request_eval {ε : Type} (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_held_each (ε := ε) a heads ps vs) (runFuel kayo_held_each_step __k) =
      match __kayo_fn_held_each_fuel __k a heads ps vs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_each KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_each_dispatch]
  cases __kayo_fn_held_each_fuel __k a heads ps vs <;> rfl

theorem held_each_request_run (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    KayoProg.run (__kayo_req_held_each (ε := Empty) a heads ps vs) (runFuel kayo_held_each_step __k) = __kayo_fn_held_each_fuel __k a heads ps vs := by
  unfold KayoProg.run
  rw [held_each_request_eval]
  cases __kayo_fn_held_each_fuel __k a heads ps vs <;> rfl


theorem repeats_held_zero (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    __kayo_fn_repeats_held_fuel 0 a heads p v = .timeout := rfl

theorem repeats_held_raw_succ (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    runFuel kayo_held_each_step (__k + 1) (.call_repeats_held a heads p v) =
      tagOutcome kayo_held_eachOut.ret_repeats_held (KayoProg.run (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k) kayo_held_eachOut.ret_repeats_held

theorem repeats_held_succ (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    __kayo_fn_repeats_held_fuel (__k + 1) a heads p v = KayoProg.run (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k) := by
  unfold __kayo_fn_repeats_held_fuel
  rw [repeats_held_raw_succ]
  cases KayoProg.run (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k) <;> rfl

theorem repeats_held_dispatch (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    runFuel kayo_held_each_step __k (.call_repeats_held a heads p v) = tagOutcome kayo_held_eachOut.ret_repeats_held (__kayo_fn_repeats_held_fuel __k a heads p v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [repeats_held_raw_succ, repeats_held_succ]

theorem repeats_held_return_tag (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) (__out : kayo_held_eachOut)
    (__h : runFuel kayo_held_each_step __k (.call_repeats_held a heads p v) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_repeats_held __v ∧ __kayo_fn_repeats_held_fuel __k a heads p v = .ok __v := by
  rw [repeats_held_dispatch] at __h
  cases __r : __kayo_fn_repeats_held_fuel __k a heads p v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem repeats_held_request_eval {ε : Type} (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    KayoProg.eval (__kayo_req_repeats_held (ε := ε) a heads p v) (runFuel kayo_held_each_step __k) =
      match __kayo_fn_repeats_held_fuel __k a heads p v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_repeats_held KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, repeats_held_dispatch]
  cases __kayo_fn_repeats_held_fuel __k a heads p v <;> rfl

theorem repeats_held_request_run (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    KayoProg.run (__kayo_req_repeats_held (ε := Empty) a heads p v) (runFuel kayo_held_each_step __k) = __kayo_fn_repeats_held_fuel __k a heads p v := by
  unfold KayoProg.run
  rw [repeats_held_request_eval]
  cases __kayo_fn_repeats_held_fuel __k a heads p v <;> rfl


theorem takes_zero_zero (p : KorePattern) :
    __kayo_fn_takes_zero_fuel 0 p = .timeout := rfl

theorem takes_zero_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_takes_zero_step (__k + 1) (.call_takes_zero p) =
      tagOutcome kayo_takes_zeroOut.ret_takes_zero (KayoProg.run (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k) kayo_takes_zeroOut.ret_takes_zero

theorem takes_zero_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_takes_zero_fuel (__k + 1) p = KayoProg.run (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k) := by
  unfold __kayo_fn_takes_zero_fuel
  rw [takes_zero_raw_succ]
  cases KayoProg.run (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k) <;> rfl

theorem takes_zero_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_takes_zero_step __k (.call_takes_zero p) = tagOutcome kayo_takes_zeroOut.ret_takes_zero (__kayo_fn_takes_zero_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [takes_zero_raw_succ, takes_zero_succ]

theorem takes_zero_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_takes_zeroOut)
    (__h : runFuel kayo_takes_zero_step __k (.call_takes_zero p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_takes_zero __v ∧ __kayo_fn_takes_zero_fuel __k p = .ok __v := by
  rw [takes_zero_dispatch] at __h
  cases __r : __kayo_fn_takes_zero_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem takes_zero_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_takes_zero (ε := ε) p) (runFuel kayo_takes_zero_step __k) =
      match __kayo_fn_takes_zero_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_takes_zero KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, takes_zero_dispatch]
  cases __kayo_fn_takes_zero_fuel __k p <;> rfl

theorem takes_zero_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_takes_zero (ε := Empty) p) (runFuel kayo_takes_zero_step __k) = __kayo_fn_takes_zero_fuel __k p := by
  unfold KayoProg.run
  rw [takes_zero_request_eval]
  cases __kayo_fn_takes_zero_fuel __k p <;> rfl


end KayoSpec
