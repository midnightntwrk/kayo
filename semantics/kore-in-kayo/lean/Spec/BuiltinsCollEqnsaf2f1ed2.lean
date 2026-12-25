module
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem has_blank_zero (p : KorePattern) :
    __kayo_fn_has_blank_fuel 0 p = .timeout := rfl

theorem has_blank_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_blank_step (__k + 1) (.call_has_blank p) =
      tagOutcome kayo_has_blankOut.ret_has_blank (KayoProg.run (__kayo_body_has_blank p) (runFuel kayo_has_blank_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_blank p) (runFuel kayo_has_blank_step __k) kayo_has_blankOut.ret_has_blank

theorem has_blank_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_has_blank_fuel (__k + 1) p = KayoProg.run (__kayo_body_has_blank p) (runFuel kayo_has_blank_step __k) := by
  unfold __kayo_fn_has_blank_fuel
  rw [has_blank_raw_succ]
  cases KayoProg.run (__kayo_body_has_blank p) (runFuel kayo_has_blank_step __k) <;> rfl

theorem has_blank_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_blank_step __k (.call_has_blank p) = tagOutcome kayo_has_blankOut.ret_has_blank (__kayo_fn_has_blank_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_blank_raw_succ, has_blank_succ]

theorem has_blank_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_has_blankOut)
    (__h : runFuel kayo_has_blank_step __k (.call_has_blank p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_blank __v ∧ __kayo_fn_has_blank_fuel __k p = .ok __v := by
  rw [has_blank_dispatch] at __h
  cases __r : __kayo_fn_has_blank_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_blank_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_has_blank (ε := ε) p) (runFuel kayo_has_blank_step __k) =
      match __kayo_fn_has_blank_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_blank KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_blank_dispatch]
  cases __kayo_fn_has_blank_fuel __k p <;> rfl

theorem has_blank_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_has_blank (ε := Empty) p) (runFuel kayo_has_blank_step __k) = __kayo_fn_has_blank_fuel __k p := by
  unfold KayoProg.run
  rw [has_blank_request_eval]
  cases __kayo_fn_has_blank_fuel __k p <;> rfl


theorem loose_atoms_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_loose_atoms_fuel 0 th p = .timeout := rfl

theorem loose_atoms_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_loose_atoms_step (__k + 1) (.call_loose_atoms th p) =
      tagOutcome kayo_loose_atomsOut.ret_loose_atoms (KayoProg.run (__kayo_body_loose_atoms th p) (runFuel kayo_loose_atoms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_loose_atoms th p) (runFuel kayo_loose_atoms_step __k) kayo_loose_atomsOut.ret_loose_atoms

theorem loose_atoms_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_loose_atoms_fuel (__k + 1) th p = KayoProg.run (__kayo_body_loose_atoms th p) (runFuel kayo_loose_atoms_step __k) := by
  unfold __kayo_fn_loose_atoms_fuel
  rw [loose_atoms_raw_succ]
  cases KayoProg.run (__kayo_body_loose_atoms th p) (runFuel kayo_loose_atoms_step __k) <;> rfl

theorem loose_atoms_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_loose_atoms_step __k (.call_loose_atoms th p) = tagOutcome kayo_loose_atomsOut.ret_loose_atoms (__kayo_fn_loose_atoms_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [loose_atoms_raw_succ, loose_atoms_succ]

theorem loose_atoms_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_loose_atomsOut)
    (__h : runFuel kayo_loose_atoms_step __k (.call_loose_atoms th p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_loose_atoms __v ∧ __kayo_fn_loose_atoms_fuel __k th p = .ok __v := by
  rw [loose_atoms_dispatch] at __h
  cases __r : __kayo_fn_loose_atoms_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem loose_atoms_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_loose_atoms (ε := ε) th p) (runFuel kayo_loose_atoms_step __k) =
      match __kayo_fn_loose_atoms_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_loose_atoms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, loose_atoms_dispatch]
  cases __kayo_fn_loose_atoms_fuel __k th p <;> rfl

theorem loose_atoms_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_loose_atoms (ε := Empty) th p) (runFuel kayo_loose_atoms_step __k) = __kayo_fn_loose_atoms_fuel __k th p := by
  unfold KayoProg.run
  rw [loose_atoms_request_eval]
  cases __kayo_fn_loose_atoms_fuel __k th p <;> rfl


theorem peeled_zero (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_peeled_fuel 0 th a b = .timeout := rfl

theorem peeled_raw_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_peeled_step (__k + 1) (.call_peeled th a b) =
      tagOutcome kayo_peeledOut.ret_peeled (KayoProg.run (__kayo_body_peeled th a b) (runFuel kayo_peeled_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_peeled th a b) (runFuel kayo_peeled_step __k) kayo_peeledOut.ret_peeled

theorem peeled_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_peeled_fuel (__k + 1) th a b = KayoProg.run (__kayo_body_peeled th a b) (runFuel kayo_peeled_step __k) := by
  unfold __kayo_fn_peeled_fuel
  rw [peeled_raw_succ]
  cases KayoProg.run (__kayo_body_peeled th a b) (runFuel kayo_peeled_step __k) <;> rfl

theorem peeled_dispatch (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_peeled_step __k (.call_peeled th a b) = tagOutcome kayo_peeledOut.ret_peeled (__kayo_fn_peeled_fuel __k th a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [peeled_raw_succ, peeled_succ]

theorem peeled_return_tag (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) (__out : kayo_peeledOut)
    (__h : runFuel kayo_peeled_step __k (.call_peeled th a b) = .ok __out) :
    ∃ __v : (KorePattern × KorePattern), __out = .ret_peeled __v ∧ __kayo_fn_peeled_fuel __k th a b = .ok __v := by
  rw [peeled_dispatch] at __h
  cases __r : __kayo_fn_peeled_fuel __k th a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem peeled_request_eval {ε : Type} (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_peeled (ε := ε) th a b) (runFuel kayo_peeled_step __k) =
      match __kayo_fn_peeled_fuel __k th a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_peeled KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, peeled_dispatch]
  cases __kayo_fn_peeled_fuel __k th a b <;> rfl

theorem peeled_request_run (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_peeled (ε := Empty) th a b) (runFuel kayo_peeled_step __k) = __kayo_fn_peeled_fuel __k th a b := by
  unfold KayoProg.run
  rw [peeled_request_eval]
  cases __kayo_fn_peeled_fuel __k th a b <;> rfl


theorem coll_hook_zero (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_coll_hook_fuel 0 th key f args = .timeout := rfl

theorem coll_hook_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_coll_hook_step (__k + 1) (.call_coll_hook th key f args) =
      tagOutcome kayo_coll_hookOut.ret_coll_hook (KayoProg.run (__kayo_body_coll_hook th key f args) (runFuel kayo_coll_hook_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coll_hook th key f args) (runFuel kayo_coll_hook_step __k) kayo_coll_hookOut.ret_coll_hook

theorem coll_hook_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_coll_hook_fuel (__k + 1) th key f args = KayoProg.run (__kayo_body_coll_hook th key f args) (runFuel kayo_coll_hook_step __k) := by
  unfold __kayo_fn_coll_hook_fuel
  rw [coll_hook_raw_succ]
  cases KayoProg.run (__kayo_body_coll_hook th key f args) (runFuel kayo_coll_hook_step __k) <;> rfl

theorem coll_hook_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_coll_hook_step __k (.call_coll_hook th key f args) = tagOutcome kayo_coll_hookOut.ret_coll_hook (__kayo_fn_coll_hook_fuel __k th key f args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coll_hook_raw_succ, coll_hook_succ]

theorem coll_hook_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) (__out : kayo_coll_hookOut)
    (__h : runFuel kayo_coll_hook_step __k (.call_coll_hook th key f args) = .ok __out) :
    ∃ __v : CollOut, __out = .ret_coll_hook __v ∧ __kayo_fn_coll_hook_fuel __k th key f args = .ok __v := by
  rw [coll_hook_dispatch] at __h
  cases __r : __kayo_fn_coll_hook_fuel __k th key f args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coll_hook_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_coll_hook (ε := ε) th key f args) (runFuel kayo_coll_hook_step __k) =
      match __kayo_fn_coll_hook_fuel __k th key f args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coll_hook KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coll_hook_dispatch]
  cases __kayo_fn_coll_hook_fuel __k th key f args <;> rfl

theorem coll_hook_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_coll_hook (ε := Empty) th key f args) (runFuel kayo_coll_hook_step __k) = __kayo_fn_coll_hook_fuel __k th key f args := by
  unfold KayoProg.run
  rw [coll_hook_request_eval]
  cases __kayo_fn_coll_hook_fuel __k th key f args <;> rfl


theorem list_count_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_list_count_fuel 0 th p = .timeout := rfl

theorem list_count_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_list_count_step (__k + 1) (.call_list_count th p) =
      tagOutcome kayo_list_countOut.ret_list_count (KayoProg.run (__kayo_body_list_count th p) (runFuel kayo_list_count_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_count th p) (runFuel kayo_list_count_step __k) kayo_list_countOut.ret_list_count

theorem list_count_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_list_count_fuel (__k + 1) th p = KayoProg.run (__kayo_body_list_count th p) (runFuel kayo_list_count_step __k) := by
  unfold __kayo_fn_list_count_fuel
  rw [list_count_raw_succ]
  cases KayoProg.run (__kayo_body_list_count th p) (runFuel kayo_list_count_step __k) <;> rfl

theorem list_count_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_list_count_step __k (.call_list_count th p) = tagOutcome kayo_list_countOut.ret_list_count (__kayo_fn_list_count_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_count_raw_succ, list_count_succ]

theorem list_count_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_list_countOut)
    (__h : runFuel kayo_list_count_step __k (.call_list_count th p) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_list_count __v ∧ __kayo_fn_list_count_fuel __k th p = .ok __v := by
  rw [list_count_dispatch] at __h
  cases __r : __kayo_fn_list_count_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_count_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_list_count (ε := ε) th p) (runFuel kayo_list_count_step __k) =
      match __kayo_fn_list_count_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_count KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_count_dispatch]
  cases __kayo_fn_list_count_fuel __k th p <;> rfl

theorem list_count_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_list_count (ε := Empty) th p) (runFuel kayo_list_count_step __k) = __kayo_fn_list_count_fuel __k th p := by
  unfold KayoProg.run
  rw [list_count_request_eval]
  cases __kayo_fn_list_count_fuel __k th p <;> rfl


end KayoSpec
