module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem all_overlap_zero (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_all_overlap_fuel 0 xs ys = .timeout := rfl

theorem all_overlap_raw_succ (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_all_overlap_step (__k + 1) (.call_all_overlap xs ys) =
      tagOutcome kayo_all_overlapOut.ret_all_overlap (KayoProg.run (__kayo_body_all_overlap xs ys) (runFuel kayo_all_overlap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_all_overlap xs ys) (runFuel kayo_all_overlap_step __k) kayo_all_overlapOut.ret_all_overlap

theorem all_overlap_succ (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_all_overlap_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_all_overlap xs ys) (runFuel kayo_all_overlap_step __k) := by
  unfold __kayo_fn_all_overlap_fuel
  rw [all_overlap_raw_succ]
  cases KayoProg.run (__kayo_body_all_overlap xs ys) (runFuel kayo_all_overlap_step __k) <;> rfl

theorem all_overlap_dispatch (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_all_overlap_step __k (.call_all_overlap xs ys) = tagOutcome kayo_all_overlapOut.ret_all_overlap (__kayo_fn_all_overlap_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [all_overlap_raw_succ, all_overlap_succ]

theorem all_overlap_return_tag (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) (__out : kayo_all_overlapOut)
    (__h : runFuel kayo_all_overlap_step __k (.call_all_overlap xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_all_overlap __v ∧ __kayo_fn_all_overlap_fuel __k xs ys = .ok __v := by
  rw [all_overlap_dispatch] at __h
  cases __r : __kayo_fn_all_overlap_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem all_overlap_request_eval {ε : Type} (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.eval (__kayo_req_all_overlap (ε := ε) xs ys) (runFuel kayo_all_overlap_step __k) =
      match __kayo_fn_all_overlap_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_all_overlap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, all_overlap_dispatch]
  cases __kayo_fn_all_overlap_fuel __k xs ys <;> rfl

theorem all_overlap_request_run (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.run (__kayo_req_all_overlap (ε := Empty) xs ys) (runFuel kayo_all_overlap_step __k) = __kayo_fn_all_overlap_fuel __k xs ys := by
  unfold KayoProg.run
  rw [all_overlap_request_eval]
  cases __kayo_fn_all_overlap_fuel __k xs ys <;> rfl


theorem sorts_overlap_zero (a : KoreSort) (b : KoreSort) :
    __kayo_fn_sorts_overlap_fuel 0 a b = .timeout := rfl

theorem sorts_overlap_raw_succ (__k : Nat) (a : KoreSort) (b : KoreSort) :
    runFuel kayo_all_overlap_step (__k + 1) (.call_sorts_overlap a b) =
      tagOutcome kayo_all_overlapOut.ret_sorts_overlap (KayoProg.run (__kayo_body_sorts_overlap a b) (runFuel kayo_all_overlap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sorts_overlap a b) (runFuel kayo_all_overlap_step __k) kayo_all_overlapOut.ret_sorts_overlap

theorem sorts_overlap_succ (__k : Nat) (a : KoreSort) (b : KoreSort) :
    __kayo_fn_sorts_overlap_fuel (__k + 1) a b = KayoProg.run (__kayo_body_sorts_overlap a b) (runFuel kayo_all_overlap_step __k) := by
  unfold __kayo_fn_sorts_overlap_fuel
  rw [sorts_overlap_raw_succ]
  cases KayoProg.run (__kayo_body_sorts_overlap a b) (runFuel kayo_all_overlap_step __k) <;> rfl

theorem sorts_overlap_dispatch (__k : Nat) (a : KoreSort) (b : KoreSort) :
    runFuel kayo_all_overlap_step __k (.call_sorts_overlap a b) = tagOutcome kayo_all_overlapOut.ret_sorts_overlap (__kayo_fn_sorts_overlap_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sorts_overlap_raw_succ, sorts_overlap_succ]

theorem sorts_overlap_return_tag (__k : Nat) (a : KoreSort) (b : KoreSort) (__out : kayo_all_overlapOut)
    (__h : runFuel kayo_all_overlap_step __k (.call_sorts_overlap a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_sorts_overlap __v ∧ __kayo_fn_sorts_overlap_fuel __k a b = .ok __v := by
  rw [sorts_overlap_dispatch] at __h
  cases __r : __kayo_fn_sorts_overlap_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sorts_overlap_request_eval {ε : Type} (__k : Nat) (a : KoreSort) (b : KoreSort) :
    KayoProg.eval (__kayo_req_sorts_overlap (ε := ε) a b) (runFuel kayo_all_overlap_step __k) =
      match __kayo_fn_sorts_overlap_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sorts_overlap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sorts_overlap_dispatch]
  cases __kayo_fn_sorts_overlap_fuel __k a b <;> rfl

theorem sorts_overlap_request_run (__k : Nat) (a : KoreSort) (b : KoreSort) :
    KayoProg.run (__kayo_req_sorts_overlap (ε := Empty) a b) (runFuel kayo_all_overlap_step __k) = __kayo_fn_sorts_overlap_fuel __k a b := by
  unfold KayoProg.run
  rw [sorts_overlap_request_eval]
  cases __kayo_fn_sorts_overlap_fuel __k a b <;> rfl


theorem risen_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_risen_fuel 0 th p = .timeout := rfl

theorem risen_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_risen_step (__k + 1) (.call_risen th p) =
      tagOutcome kayo_risenOut.ret_risen (KayoProg.run (__kayo_body_risen th p) (runFuel kayo_risen_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_risen th p) (runFuel kayo_risen_step __k) kayo_risenOut.ret_risen

theorem risen_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_risen_fuel (__k + 1) th p = KayoProg.run (__kayo_body_risen th p) (runFuel kayo_risen_step __k) := by
  unfold __kayo_fn_risen_fuel
  rw [risen_raw_succ]
  cases KayoProg.run (__kayo_body_risen th p) (runFuel kayo_risen_step __k) <;> rfl

theorem risen_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_risen_step __k (.call_risen th p) = tagOutcome kayo_risenOut.ret_risen (__kayo_fn_risen_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [risen_raw_succ, risen_succ]

theorem risen_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_risenOut)
    (__h : runFuel kayo_risen_step __k (.call_risen th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_risen __v ∧ __kayo_fn_risen_fuel __k th p = .ok __v := by
  rw [risen_dispatch] at __h
  cases __r : __kayo_fn_risen_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem risen_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_risen (ε := ε) th p) (runFuel kayo_risen_step __k) =
      match __kayo_fn_risen_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_risen KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, risen_dispatch]
  cases __kayo_fn_risen_fuel __k th p <;> rfl

theorem risen_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_risen (ε := Empty) th p) (runFuel kayo_risen_step __k) = __kayo_fn_risen_fuel __k th p := by
  unfold KayoProg.run
  rw [risen_request_eval]
  cases __kayo_fn_risen_fuel __k th p <;> rfl


theorem canon_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_canon_fuel 0 th p = .timeout := rfl

theorem canon_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_canon_step (__k + 1) (.call_canon th p) =
      tagOutcome kayo_canonOut.ret_canon (KayoProg.run (__kayo_body_canon th p) (runFuel kayo_canon_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_canon th p) (runFuel kayo_canon_step __k) kayo_canonOut.ret_canon

theorem canon_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_canon_fuel (__k + 1) th p = KayoProg.run (__kayo_body_canon th p) (runFuel kayo_canon_step __k) := by
  unfold __kayo_fn_canon_fuel
  rw [canon_raw_succ]
  cases KayoProg.run (__kayo_body_canon th p) (runFuel kayo_canon_step __k) <;> rfl

theorem canon_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_canon_step __k (.call_canon th p) = tagOutcome kayo_canonOut.ret_canon (__kayo_fn_canon_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [canon_raw_succ, canon_succ]

theorem canon_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_canonOut)
    (__h : runFuel kayo_canon_step __k (.call_canon th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_canon __v ∧ __kayo_fn_canon_fuel __k th p = .ok __v := by
  rw [canon_dispatch] at __h
  cases __r : __kayo_fn_canon_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem canon_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_canon (ε := ε) th p) (runFuel kayo_canon_step __k) =
      match __kayo_fn_canon_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_canon KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, canon_dispatch]
  cases __kayo_fn_canon_fuel __k th p <;> rfl

theorem canon_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_canon (ε := Empty) th p) (runFuel kayo_canon_step __k) = __kayo_fn_canon_fuel __k th p := by
  unfold KayoProg.run
  rw [canon_request_eval]
  cases __kayo_fn_canon_fuel __k th p <;> rfl


end KayoSpec
