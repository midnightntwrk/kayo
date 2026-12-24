module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem settle_entries_zero (xs : (List KTapeOrInit)) (s : Elab) :
    __kayo_fn_settle_entries_fuel 0 xs s = .timeout := rfl

theorem settle_entries_raw_succ (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    runFuel kayo_settle_entries_step (__k + 1) (.call_settle_entries xs s) =
      tagOutcome kayo_settle_entriesOut.ret_settle_entries (KayoProg.run (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k) kayo_settle_entriesOut.ret_settle_entries

theorem settle_entries_succ (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    __kayo_fn_settle_entries_fuel (__k + 1) xs s = KayoProg.run (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k) := by
  unfold __kayo_fn_settle_entries_fuel
  rw [settle_entries_raw_succ]
  cases KayoProg.run (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k) <;> rfl

theorem settle_entries_dispatch (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    runFuel kayo_settle_entries_step __k (.call_settle_entries xs s) = tagOutcome kayo_settle_entriesOut.ret_settle_entries (__kayo_fn_settle_entries_fuel __k xs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_entries_raw_succ, settle_entries_succ]

theorem settle_entries_return_tag (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) (__out : kayo_settle_entriesOut)
    (__h : runFuel kayo_settle_entries_step __k (.call_settle_entries xs s) = .ok __out) :
    ∃ __v : (List KTapeOrInit), __out = .ret_settle_entries __v ∧ __kayo_fn_settle_entries_fuel __k xs s = .ok __v := by
  rw [settle_entries_dispatch] at __h
  cases __r : __kayo_fn_settle_entries_fuel __k xs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_entries_request_eval {ε : Type} (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_entries (ε := ε) xs s) (runFuel kayo_settle_entries_step __k) =
      match __kayo_fn_settle_entries_fuel __k xs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_entries_dispatch]
  cases __kayo_fn_settle_entries_fuel __k xs s <;> rfl

theorem settle_entries_request_run (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_entries (ε := Empty) xs s) (runFuel kayo_settle_entries_step __k) = __kayo_fn_settle_entries_fuel __k xs s := by
  unfold KayoProg.run
  rw [settle_entries_request_eval]
  cases __kayo_fn_settle_entries_fuel __k xs s <;> rfl


theorem pat_items_zero (ps : KPatList) :
    __kayo_fn_pat_items_fuel 0 ps = .timeout := rfl

theorem pat_items_raw_succ (__k : Nat) (ps : KPatList) :
    runFuel kayo_pat_items_step (__k + 1) (.call_pat_items ps) =
      tagOutcome kayo_pat_itemsOut.ret_pat_items (KayoProg.run (__kayo_body_pat_items ps) (runFuel kayo_pat_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_items ps) (runFuel kayo_pat_items_step __k) kayo_pat_itemsOut.ret_pat_items

theorem pat_items_succ (__k : Nat) (ps : KPatList) :
    __kayo_fn_pat_items_fuel (__k + 1) ps = KayoProg.run (__kayo_body_pat_items ps) (runFuel kayo_pat_items_step __k) := by
  unfold __kayo_fn_pat_items_fuel
  rw [pat_items_raw_succ]
  cases KayoProg.run (__kayo_body_pat_items ps) (runFuel kayo_pat_items_step __k) <;> rfl

theorem pat_items_dispatch (__k : Nat) (ps : KPatList) :
    runFuel kayo_pat_items_step __k (.call_pat_items ps) = tagOutcome kayo_pat_itemsOut.ret_pat_items (__kayo_fn_pat_items_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_items_raw_succ, pat_items_succ]

theorem pat_items_return_tag (__k : Nat) (ps : KPatList) (__out : kayo_pat_itemsOut)
    (__h : runFuel kayo_pat_items_step __k (.call_pat_items ps) = .ok __out) :
    ∃ __v : (List KPat), __out = .ret_pat_items __v ∧ __kayo_fn_pat_items_fuel __k ps = .ok __v := by
  rw [pat_items_dispatch] at __h
  cases __r : __kayo_fn_pat_items_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_items_request_eval {ε : Type} (__k : Nat) (ps : KPatList) :
    KayoProg.eval (__kayo_req_pat_items (ε := ε) ps) (runFuel kayo_pat_items_step __k) =
      match __kayo_fn_pat_items_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_items_dispatch]
  cases __kayo_fn_pat_items_fuel __k ps <;> rfl

theorem pat_items_request_run (__k : Nat) (ps : KPatList) :
    KayoProg.run (__kayo_req_pat_items (ε := Empty) ps) (runFuel kayo_pat_items_step __k) = __kayo_fn_pat_items_fuel __k ps := by
  unfold KayoProg.run
  rw [pat_items_request_eval]
  cases __kayo_fn_pat_items_fuel __k ps <;> rfl


theorem bind_zero (n : String) (t : KType) (s : Elab) :
    __kayo_fn_bind_fuel 0 n t s = .timeout := rfl

theorem bind_raw_succ (__k : Nat) (n : String) (t : KType) (s : Elab) :
    runFuel kayo_bind_step (__k + 1) (.call_bind n t s) =
      tagOutcome kayo_bindOut.ret_bind (KayoProg.run (__kayo_body_bind n t s) (runFuel kayo_bind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind n t s) (runFuel kayo_bind_step __k) kayo_bindOut.ret_bind

theorem bind_succ (__k : Nat) (n : String) (t : KType) (s : Elab) :
    __kayo_fn_bind_fuel (__k + 1) n t s = KayoProg.run (__kayo_body_bind n t s) (runFuel kayo_bind_step __k) := by
  unfold __kayo_fn_bind_fuel
  rw [bind_raw_succ]
  cases KayoProg.run (__kayo_body_bind n t s) (runFuel kayo_bind_step __k) <;> rfl

theorem bind_dispatch (__k : Nat) (n : String) (t : KType) (s : Elab) :
    runFuel kayo_bind_step __k (.call_bind n t s) = tagOutcome kayo_bindOut.ret_bind (__kayo_fn_bind_fuel __k n t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_raw_succ, bind_succ]

theorem bind_return_tag (__k : Nat) (n : String) (t : KType) (s : Elab) (__out : kayo_bindOut)
    (__h : runFuel kayo_bind_step __k (.call_bind n t s) = .ok __out) :
    ∃ __v : (Except String Elab), __out = .ret_bind __v ∧ __kayo_fn_bind_fuel __k n t s = .ok __v := by
  rw [bind_dispatch] at __h
  cases __r : __kayo_fn_bind_fuel __k n t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_request_eval {ε : Type} (__k : Nat) (n : String) (t : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_bind (ε := ε) n t s) (runFuel kayo_bind_step __k) =
      match __kayo_fn_bind_fuel __k n t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_dispatch]
  cases __kayo_fn_bind_fuel __k n t s <;> rfl

theorem bind_request_run (__k : Nat) (n : String) (t : KType) (s : Elab) :
    KayoProg.run (__kayo_req_bind (ε := Empty) n t s) (runFuel kayo_bind_step __k) = __kayo_fn_bind_fuel __k n t s := by
  unfold KayoProg.run
  rw [bind_request_eval]
  cases __kayo_fn_bind_fuel __k n t s <;> rfl


theorem solve_zero (form : NatForm_m7tyforms) (s : Elab) :
    __kayo_fn_solve_fuel 0 form s = .timeout := rfl

theorem solve_raw_succ (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    runFuel kayo_bind_step (__k + 1) (.call_solve form s) =
      tagOutcome kayo_bindOut.ret_solve (KayoProg.run (__kayo_body_solve form s) (runFuel kayo_bind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve form s) (runFuel kayo_bind_step __k) kayo_bindOut.ret_solve

theorem solve_succ (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    __kayo_fn_solve_fuel (__k + 1) form s = KayoProg.run (__kayo_body_solve form s) (runFuel kayo_bind_step __k) := by
  unfold __kayo_fn_solve_fuel
  rw [solve_raw_succ]
  cases KayoProg.run (__kayo_body_solve form s) (runFuel kayo_bind_step __k) <;> rfl

theorem solve_dispatch (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    runFuel kayo_bind_step __k (.call_solve form s) = tagOutcome kayo_bindOut.ret_solve (__kayo_fn_solve_fuel __k form s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_raw_succ, solve_succ]

theorem solve_return_tag (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) (__out : kayo_bindOut)
    (__h : runFuel kayo_bind_step __k (.call_solve form s) = .ok __out) :
    ∃ __v : (Except String Elab), __out = .ret_solve __v ∧ __kayo_fn_solve_fuel __k form s = .ok __v := by
  rw [solve_dispatch] at __h
  cases __r : __kayo_fn_solve_fuel __k form s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_request_eval {ε : Type} (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    KayoProg.eval (__kayo_req_solve (ε := ε) form s) (runFuel kayo_bind_step __k) =
      match __kayo_fn_solve_fuel __k form s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_dispatch]
  cases __kayo_fn_solve_fuel __k form s <;> rfl

theorem solve_request_run (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    KayoProg.run (__kayo_req_solve (ε := Empty) form s) (runFuel kayo_bind_step __k) = __kayo_fn_solve_fuel __k form s := by
  unfold KayoProg.run
  rw [solve_request_eval]
  cases __kayo_fn_solve_fuel __k form s <;> rfl


end KayoSpec
