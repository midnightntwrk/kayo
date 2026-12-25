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


theorem bounded_vars_zero (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) :
    __kayo_fn_bounded_vars_fuel 0 ps ts acc = .timeout := rfl

theorem bounded_vars_raw_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) :
    runFuel kayo_bounded_vars_step (__k + 1) (.call_bounded_vars ps ts acc) =
      tagOutcome kayo_bounded_varsOut.ret_bounded_vars (KayoProg.run (__kayo_body_bounded_vars ps ts acc) (runFuel kayo_bounded_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bounded_vars ps ts acc) (runFuel kayo_bounded_vars_step __k) kayo_bounded_varsOut.ret_bounded_vars

theorem bounded_vars_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) :
    __kayo_fn_bounded_vars_fuel (__k + 1) ps ts acc = KayoProg.run (__kayo_body_bounded_vars ps ts acc) (runFuel kayo_bounded_vars_step __k) := by
  unfold __kayo_fn_bounded_vars_fuel
  rw [bounded_vars_raw_succ]
  cases KayoProg.run (__kayo_body_bounded_vars ps ts acc) (runFuel kayo_bounded_vars_step __k) <;> rfl

theorem bounded_vars_dispatch (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) :
    runFuel kayo_bounded_vars_step __k (.call_bounded_vars ps ts acc) = tagOutcome kayo_bounded_varsOut.ret_bounded_vars (__kayo_fn_bounded_vars_fuel __k ps ts acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bounded_vars_raw_succ, bounded_vars_succ]

theorem bounded_vars_return_tag (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) (__out : kayo_bounded_varsOut)
    (__h : runFuel kayo_bounded_vars_step __k (.call_bounded_vars ps ts acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_bounded_vars __v ∧ __kayo_fn_bounded_vars_fuel __k ps ts acc = .ok __v := by
  rw [bounded_vars_dispatch] at __h
  cases __r : __kayo_fn_bounded_vars_fuel __k ps ts acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bounded_vars_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_bounded_vars (ε := ε) ps ts acc) (runFuel kayo_bounded_vars_step __k) =
      match __kayo_fn_bounded_vars_fuel __k ps ts acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bounded_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bounded_vars_dispatch]
  cases __kayo_fn_bounded_vars_fuel __k ps ts acc <;> rfl

theorem bounded_vars_request_run (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_bounded_vars (ε := Empty) ps ts acc) (runFuel kayo_bounded_vars_step __k) = __kayo_fn_bounded_vars_fuel __k ps ts acc := by
  unfold KayoProg.run
  rw [bounded_vars_request_eval]
  cases __kayo_fn_bounded_vars_fuel __k ps ts acc <;> rfl


end KayoSpec
