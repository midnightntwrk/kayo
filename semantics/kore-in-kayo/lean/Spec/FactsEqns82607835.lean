module
public import Spec.Facts

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fc_simple_zero (p : KorePattern) :
    __kayo_fn_fc_simple_fuel 0 p = .timeout := rfl

theorem fc_simple_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_simple_step (__k + 1) (.call_fc_simple p) =
      tagOutcome kayo_fc_simpleOut.ret_fc_simple (KayoProg.run (__kayo_body_fc_simple p) (runFuel kayo_fc_simple_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_simple p) (runFuel kayo_fc_simple_step __k) kayo_fc_simpleOut.ret_fc_simple

theorem fc_simple_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_fc_simple_fuel (__k + 1) p = KayoProg.run (__kayo_body_fc_simple p) (runFuel kayo_fc_simple_step __k) := by
  unfold __kayo_fn_fc_simple_fuel
  rw [fc_simple_raw_succ]
  cases KayoProg.run (__kayo_body_fc_simple p) (runFuel kayo_fc_simple_step __k) <;> rfl

theorem fc_simple_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_simple_step __k (.call_fc_simple p) = tagOutcome kayo_fc_simpleOut.ret_fc_simple (__kayo_fn_fc_simple_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_simple_raw_succ, fc_simple_succ]

theorem fc_simple_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_fc_simpleOut)
    (__h : runFuel kayo_fc_simple_step __k (.call_fc_simple p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_fc_simple __v ∧ __kayo_fn_fc_simple_fuel __k p = .ok __v := by
  rw [fc_simple_dispatch] at __h
  cases __r : __kayo_fn_fc_simple_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_simple_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_fc_simple (ε := ε) p) (runFuel kayo_fc_simple_step __k) =
      match __kayo_fn_fc_simple_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_simple KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_simple_dispatch]
  cases __kayo_fn_fc_simple_fuel __k p <;> rfl

theorem fc_simple_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_fc_simple (ε := Empty) p) (runFuel kayo_fc_simple_step __k) = __kayo_fn_fc_simple_fuel __k p := by
  unfold KayoProg.run
  rw [fc_simple_request_eval]
  cases __kayo_fn_fc_simple_fuel __k p <;> rfl


theorem fc_branch_zero (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    __kayo_fn_fc_branch_fuel 0 th nodes fs k steps = .timeout := rfl

theorem fc_branch_raw_succ (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    runFuel kayo_fc_branch_step (__k + 1) (.call_fc_branch th nodes fs k steps) =
      tagOutcome kayo_fc_branchOut.ret_fc_branch (KayoProg.run (__kayo_body_fc_branch th nodes fs k steps) (runFuel kayo_fc_branch_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_branch th nodes fs k steps) (runFuel kayo_fc_branch_step __k) kayo_fc_branchOut.ret_fc_branch

theorem fc_branch_succ (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    __kayo_fn_fc_branch_fuel (__k + 1) th nodes fs k steps = KayoProg.run (__kayo_body_fc_branch th nodes fs k steps) (runFuel kayo_fc_branch_step __k) := by
  unfold __kayo_fn_fc_branch_fuel
  rw [fc_branch_raw_succ]
  cases KayoProg.run (__kayo_body_fc_branch th nodes fs k steps) (runFuel kayo_fc_branch_step __k) <;> rfl

theorem fc_branch_dispatch (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    runFuel kayo_fc_branch_step __k (.call_fc_branch th nodes fs k steps) = tagOutcome kayo_fc_branchOut.ret_fc_branch (__kayo_fn_fc_branch_fuel __k th nodes fs k steps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_branch_raw_succ, fc_branch_succ]

theorem fc_branch_return_tag (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) (__out : kayo_fc_branchOut)
    (__h : runFuel kayo_fc_branch_step __k (.call_fc_branch th nodes fs k steps) = .ok __out) :
    ∃ __v : (Bool × Int), __out = .ret_fc_branch __v ∧ __kayo_fn_fc_branch_fuel __k th nodes fs k steps = .ok __v := by
  rw [fc_branch_dispatch] at __h
  cases __r : __kayo_fn_fc_branch_fuel __k th nodes fs k steps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_branch_request_eval {ε : Type} (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    KayoProg.eval (__kayo_req_fc_branch (ε := ε) th nodes fs k steps) (runFuel kayo_fc_branch_step __k) =
      match __kayo_fn_fc_branch_fuel __k th nodes fs k steps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_branch KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_branch_dispatch]
  cases __kayo_fn_fc_branch_fuel __k th nodes fs k steps <;> rfl

theorem fc_branch_request_run (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    KayoProg.run (__kayo_req_fc_branch (ε := Empty) th nodes fs k steps) (runFuel kayo_fc_branch_step __k) = __kayo_fn_fc_branch_fuel __k th nodes fs k steps := by
  unfold KayoProg.run
  rw [fc_branch_request_eval]
  cases __kayo_fn_fc_branch_fuel __k th nodes fs k steps <;> rfl


theorem fc_refuted_zero (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    __kayo_fn_fc_refuted_fuel 0 th nodes fs k steps = .timeout := rfl

theorem fc_refuted_raw_succ (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    runFuel kayo_fc_branch_step (__k + 1) (.call_fc_refuted th nodes fs k steps) =
      tagOutcome kayo_fc_branchOut.ret_fc_refuted (KayoProg.run (__kayo_body_fc_refuted th nodes fs k steps) (runFuel kayo_fc_branch_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_refuted th nodes fs k steps) (runFuel kayo_fc_branch_step __k) kayo_fc_branchOut.ret_fc_refuted

theorem fc_refuted_succ (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    __kayo_fn_fc_refuted_fuel (__k + 1) th nodes fs k steps = KayoProg.run (__kayo_body_fc_refuted th nodes fs k steps) (runFuel kayo_fc_branch_step __k) := by
  unfold __kayo_fn_fc_refuted_fuel
  rw [fc_refuted_raw_succ]
  cases KayoProg.run (__kayo_body_fc_refuted th nodes fs k steps) (runFuel kayo_fc_branch_step __k) <;> rfl

theorem fc_refuted_dispatch (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    runFuel kayo_fc_branch_step __k (.call_fc_refuted th nodes fs k steps) = tagOutcome kayo_fc_branchOut.ret_fc_refuted (__kayo_fn_fc_refuted_fuel __k th nodes fs k steps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_refuted_raw_succ, fc_refuted_succ]

theorem fc_refuted_return_tag (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) (__out : kayo_fc_branchOut)
    (__h : runFuel kayo_fc_branch_step __k (.call_fc_refuted th nodes fs k steps) = .ok __out) :
    ∃ __v : (Bool × Int), __out = .ret_fc_refuted __v ∧ __kayo_fn_fc_refuted_fuel __k th nodes fs k steps = .ok __v := by
  rw [fc_refuted_dispatch] at __h
  cases __r : __kayo_fn_fc_refuted_fuel __k th nodes fs k steps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_refuted_request_eval {ε : Type} (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    KayoProg.eval (__kayo_req_fc_refuted (ε := ε) th nodes fs k steps) (runFuel kayo_fc_branch_step __k) =
      match __kayo_fn_fc_refuted_fuel __k th nodes fs k steps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_refuted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_refuted_dispatch]
  cases __kayo_fn_fc_refuted_fuel __k th nodes fs k steps <;> rfl

theorem fc_refuted_request_run (__k : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    KayoProg.run (__kayo_req_fc_refuted (ε := Empty) th nodes fs k steps) (runFuel kayo_fc_branch_step __k) = __kayo_fn_fc_refuted_fuel __k th nodes fs k steps := by
  unfold KayoProg.run
  rw [fc_refuted_request_eval]
  cases __kayo_fn_fc_refuted_fuel __k th nodes fs k steps <;> rfl


theorem fc_nodes_zero (th : Theory) (f : Fm) (m : (KayoMap String Node)) :
    __kayo_fn_fc_nodes_fuel 0 th f m = .timeout := rfl

theorem fc_nodes_raw_succ (__k : Nat) (th : Theory) (f : Fm) (m : (KayoMap String Node)) :
    runFuel kayo_fc_nodes_step (__k + 1) (.call_fc_nodes th f m) =
      tagOutcome kayo_fc_nodesOut.ret_fc_nodes (KayoProg.run (__kayo_body_fc_nodes th f m) (runFuel kayo_fc_nodes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_nodes th f m) (runFuel kayo_fc_nodes_step __k) kayo_fc_nodesOut.ret_fc_nodes

theorem fc_nodes_succ (__k : Nat) (th : Theory) (f : Fm) (m : (KayoMap String Node)) :
    __kayo_fn_fc_nodes_fuel (__k + 1) th f m = KayoProg.run (__kayo_body_fc_nodes th f m) (runFuel kayo_fc_nodes_step __k) := by
  unfold __kayo_fn_fc_nodes_fuel
  rw [fc_nodes_raw_succ]
  cases KayoProg.run (__kayo_body_fc_nodes th f m) (runFuel kayo_fc_nodes_step __k) <;> rfl

theorem fc_nodes_dispatch (__k : Nat) (th : Theory) (f : Fm) (m : (KayoMap String Node)) :
    runFuel kayo_fc_nodes_step __k (.call_fc_nodes th f m) = tagOutcome kayo_fc_nodesOut.ret_fc_nodes (__kayo_fn_fc_nodes_fuel __k th f m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_nodes_raw_succ, fc_nodes_succ]

theorem fc_nodes_return_tag (__k : Nat) (th : Theory) (f : Fm) (m : (KayoMap String Node)) (__out : kayo_fc_nodesOut)
    (__h : runFuel kayo_fc_nodes_step __k (.call_fc_nodes th f m) = .ok __out) :
    ∃ __v : (KayoMap String Node), __out = .ret_fc_nodes __v ∧ __kayo_fn_fc_nodes_fuel __k th f m = .ok __v := by
  rw [fc_nodes_dispatch] at __h
  cases __r : __kayo_fn_fc_nodes_fuel __k th f m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_nodes_request_eval {ε : Type} (__k : Nat) (th : Theory) (f : Fm) (m : (KayoMap String Node)) :
    KayoProg.eval (__kayo_req_fc_nodes (ε := ε) th f m) (runFuel kayo_fc_nodes_step __k) =
      match __kayo_fn_fc_nodes_fuel __k th f m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_nodes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_nodes_dispatch]
  cases __kayo_fn_fc_nodes_fuel __k th f m <;> rfl

theorem fc_nodes_request_run (__k : Nat) (th : Theory) (f : Fm) (m : (KayoMap String Node)) :
    KayoProg.run (__kayo_req_fc_nodes (ε := Empty) th f m) (runFuel kayo_fc_nodes_step __k) = __kayo_fn_fc_nodes_fuel __k th f m := by
  unfold KayoProg.run
  rw [fc_nodes_request_eval]
  cases __kayo_fn_fc_nodes_fuel __k th f m <;> rfl


end KayoSpec
