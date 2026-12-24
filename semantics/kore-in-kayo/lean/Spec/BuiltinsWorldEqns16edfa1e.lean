module
public import Spec.BuiltinsWorld

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem walk_free_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_walk_free_fuel 0 th p = .timeout := rfl

theorem walk_free_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_walk_free_step (__k + 1) (.call_walk_free th p) =
      tagOutcome kayo_walk_freeOut.ret_walk_free (KayoProg.run (__kayo_body_walk_free th p) (runFuel kayo_walk_free_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_walk_free th p) (runFuel kayo_walk_free_step __k) kayo_walk_freeOut.ret_walk_free

theorem walk_free_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_walk_free_fuel (__k + 1) th p = KayoProg.run (__kayo_body_walk_free th p) (runFuel kayo_walk_free_step __k) := by
  unfold __kayo_fn_walk_free_fuel
  rw [walk_free_raw_succ]
  cases KayoProg.run (__kayo_body_walk_free th p) (runFuel kayo_walk_free_step __k) <;> rfl

theorem walk_free_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_walk_free_step __k (.call_walk_free th p) = tagOutcome kayo_walk_freeOut.ret_walk_free (__kayo_fn_walk_free_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [walk_free_raw_succ, walk_free_succ]

theorem walk_free_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_walk_freeOut)
    (__h : runFuel kayo_walk_free_step __k (.call_walk_free th p) = .ok __out) :
    ∃ __v : (List String), __out = .ret_walk_free __v ∧ __kayo_fn_walk_free_fuel __k th p = .ok __v := by
  rw [walk_free_dispatch] at __h
  cases __r : __kayo_fn_walk_free_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem walk_free_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_walk_free (ε := ε) th p) (runFuel kayo_walk_free_step __k) =
      match __kayo_fn_walk_free_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_walk_free KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, walk_free_dispatch]
  cases __kayo_fn_walk_free_fuel __k th p <;> rfl

theorem walk_free_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_walk_free (ε := Empty) th p) (runFuel kayo_walk_free_step __k) = __kayo_fn_walk_free_fuel __k th p := by
  unfold KayoProg.run
  rw [walk_free_request_eval]
  cases __kayo_fn_walk_free_fuel __k th p <;> rfl


theorem middle_binder_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_middle_binder_fuel 0 th p = .timeout := rfl

theorem middle_binder_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_middle_binder_step (__k + 1) (.call_middle_binder th p) =
      tagOutcome kayo_middle_binderOut.ret_middle_binder (KayoProg.run (__kayo_body_middle_binder th p) (runFuel kayo_middle_binder_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_middle_binder th p) (runFuel kayo_middle_binder_step __k) kayo_middle_binderOut.ret_middle_binder

theorem middle_binder_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_middle_binder_fuel (__k + 1) th p = KayoProg.run (__kayo_body_middle_binder th p) (runFuel kayo_middle_binder_step __k) := by
  unfold __kayo_fn_middle_binder_fuel
  rw [middle_binder_raw_succ]
  cases KayoProg.run (__kayo_body_middle_binder th p) (runFuel kayo_middle_binder_step __k) <;> rfl

theorem middle_binder_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_middle_binder_step __k (.call_middle_binder th p) = tagOutcome kayo_middle_binderOut.ret_middle_binder (__kayo_fn_middle_binder_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [middle_binder_raw_succ, middle_binder_succ]

theorem middle_binder_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_middle_binderOut)
    (__h : runFuel kayo_middle_binder_step __k (.call_middle_binder th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_middle_binder __v ∧ __kayo_fn_middle_binder_fuel __k th p = .ok __v := by
  rw [middle_binder_dispatch] at __h
  cases __r : __kayo_fn_middle_binder_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem middle_binder_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_middle_binder (ε := ε) th p) (runFuel kayo_middle_binder_step __k) =
      match __kayo_fn_middle_binder_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_middle_binder KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, middle_binder_dispatch]
  cases __kayo_fn_middle_binder_fuel __k th p <;> rfl

theorem middle_binder_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_middle_binder (ε := Empty) th p) (runFuel kayo_middle_binder_step __k) = __kayo_fn_middle_binder_fuel __k th p := by
  unfold KayoProg.run
  rw [middle_binder_request_eval]
  cases __kayo_fn_middle_binder_fuel __k th p <;> rfl


theorem walk_apply_zero (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) :
    __kayo_fn_walk_apply_fuel 0 th entries bound p = .timeout := rfl

theorem walk_apply_raw_succ (__k : Nat) (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_walk_apply_step (__k + 1) (.call_walk_apply th entries bound p) =
      tagOutcome kayo_walk_applyOut.ret_walk_apply (KayoProg.run (__kayo_body_walk_apply th entries bound p) (runFuel kayo_walk_apply_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_walk_apply th entries bound p) (runFuel kayo_walk_apply_step __k) kayo_walk_applyOut.ret_walk_apply

theorem walk_apply_succ (__k : Nat) (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) :
    __kayo_fn_walk_apply_fuel (__k + 1) th entries bound p = KayoProg.run (__kayo_body_walk_apply th entries bound p) (runFuel kayo_walk_apply_step __k) := by
  unfold __kayo_fn_walk_apply_fuel
  rw [walk_apply_raw_succ]
  cases KayoProg.run (__kayo_body_walk_apply th entries bound p) (runFuel kayo_walk_apply_step __k) <;> rfl

theorem walk_apply_dispatch (__k : Nat) (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_walk_apply_step __k (.call_walk_apply th entries bound p) = tagOutcome kayo_walk_applyOut.ret_walk_apply (__kayo_fn_walk_apply_fuel __k th entries bound p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [walk_apply_raw_succ, walk_apply_succ]

theorem walk_apply_return_tag (__k : Nat) (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) (__out : kayo_walk_applyOut)
    (__h : runFuel kayo_walk_apply_step __k (.call_walk_apply th entries bound p) = .ok __out) :
    ∃ __v : SAns, __out = .ret_walk_apply __v ∧ __kayo_fn_walk_apply_fuel __k th entries bound p = .ok __v := by
  rw [walk_apply_dispatch] at __h
  cases __r : __kayo_fn_walk_apply_fuel __k th entries bound p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem walk_apply_request_eval {ε : Type} (__k : Nat) (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_walk_apply (ε := ε) th entries bound p) (runFuel kayo_walk_apply_step __k) =
      match __kayo_fn_walk_apply_fuel __k th entries bound p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_walk_apply KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, walk_apply_dispatch]
  cases __kayo_fn_walk_apply_fuel __k th entries bound p <;> rfl

theorem walk_apply_request_run (__k : Nat) (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_walk_apply (ε := Empty) th entries bound p) (runFuel kayo_walk_apply_step __k) = __kayo_fn_walk_apply_fuel __k th entries bound p := by
  unfold KayoProg.run
  rw [walk_apply_request_eval]
  cases __kayo_fn_walk_apply_fuel __k th entries bound p <;> rfl


end KayoSpec
