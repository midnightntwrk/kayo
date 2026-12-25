module
public import Spec.Usefulness

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem entry_pat_malts_zero (es : (List (String × KPat))) :
    __kayo_fn_entry_pat_malts_fuel 0 es = .timeout := rfl

theorem entry_pat_malts_raw_succ (__k : Nat) (es : (List (String × KPat))) :
    runFuel kayo_entry_pat_malts_step (__k + 1) (.call_entry_pat_malts es) =
      tagOutcome kayo_entry_pat_maltsOut.ret_entry_pat_malts (KayoProg.run (__kayo_body_entry_pat_malts es) (runFuel kayo_entry_pat_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_entry_pat_malts es) (runFuel kayo_entry_pat_malts_step __k) kayo_entry_pat_maltsOut.ret_entry_pat_malts

theorem entry_pat_malts_succ (__k : Nat) (es : (List (String × KPat))) :
    __kayo_fn_entry_pat_malts_fuel (__k + 1) es = KayoProg.run (__kayo_body_entry_pat_malts es) (runFuel kayo_entry_pat_malts_step __k) := by
  unfold __kayo_fn_entry_pat_malts_fuel
  rw [entry_pat_malts_raw_succ]
  cases KayoProg.run (__kayo_body_entry_pat_malts es) (runFuel kayo_entry_pat_malts_step __k) <;> rfl

theorem entry_pat_malts_dispatch (__k : Nat) (es : (List (String × KPat))) :
    runFuel kayo_entry_pat_malts_step __k (.call_entry_pat_malts es) = tagOutcome kayo_entry_pat_maltsOut.ret_entry_pat_malts (__kayo_fn_entry_pat_malts_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [entry_pat_malts_raw_succ, entry_pat_malts_succ]

theorem entry_pat_malts_return_tag (__k : Nat) (es : (List (String × KPat))) (__out : kayo_entry_pat_maltsOut)
    (__h : runFuel kayo_entry_pat_malts_step __k (.call_entry_pat_malts es) = .ok __out) :
    ∃ __v : (List (List (MPat × ((List String) × Bool)))), __out = .ret_entry_pat_malts __v ∧ __kayo_fn_entry_pat_malts_fuel __k es = .ok __v := by
  rw [entry_pat_malts_dispatch] at __h
  cases __r : __kayo_fn_entry_pat_malts_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem entry_pat_malts_request_eval {ε : Type} (__k : Nat) (es : (List (String × KPat))) :
    KayoProg.eval (__kayo_req_entry_pat_malts (ε := ε) es) (runFuel kayo_entry_pat_malts_step __k) =
      match __kayo_fn_entry_pat_malts_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_entry_pat_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, entry_pat_malts_dispatch]
  cases __kayo_fn_entry_pat_malts_fuel __k es <;> rfl

theorem entry_pat_malts_request_run (__k : Nat) (es : (List (String × KPat))) :
    KayoProg.run (__kayo_req_entry_pat_malts (ε := Empty) es) (runFuel kayo_entry_pat_malts_step __k) = __kayo_fn_entry_pat_malts_fuel __k es := by
  unfold KayoProg.run
  rw [entry_pat_malts_request_eval]
  cases __kayo_fn_entry_pat_malts_fuel __k es <;> rfl


theorem list_malts_zero (es : (List KListPatElem)) :
    __kayo_fn_list_malts_fuel 0 es = .timeout := rfl

theorem list_malts_raw_succ (__k : Nat) (es : (List KListPatElem)) :
    runFuel kayo_entry_pat_malts_step (__k + 1) (.call_list_malts es) =
      tagOutcome kayo_entry_pat_maltsOut.ret_list_malts (KayoProg.run (__kayo_body_list_malts es) (runFuel kayo_entry_pat_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_malts es) (runFuel kayo_entry_pat_malts_step __k) kayo_entry_pat_maltsOut.ret_list_malts

theorem list_malts_succ (__k : Nat) (es : (List KListPatElem)) :
    __kayo_fn_list_malts_fuel (__k + 1) es = KayoProg.run (__kayo_body_list_malts es) (runFuel kayo_entry_pat_malts_step __k) := by
  unfold __kayo_fn_list_malts_fuel
  rw [list_malts_raw_succ]
  cases KayoProg.run (__kayo_body_list_malts es) (runFuel kayo_entry_pat_malts_step __k) <;> rfl

theorem list_malts_dispatch (__k : Nat) (es : (List KListPatElem)) :
    runFuel kayo_entry_pat_malts_step __k (.call_list_malts es) = tagOutcome kayo_entry_pat_maltsOut.ret_list_malts (__kayo_fn_list_malts_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_malts_raw_succ, list_malts_succ]

theorem list_malts_return_tag (__k : Nat) (es : (List KListPatElem)) (__out : kayo_entry_pat_maltsOut)
    (__h : runFuel kayo_entry_pat_malts_step __k (.call_list_malts es) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_list_malts __v ∧ __kayo_fn_list_malts_fuel __k es = .ok __v := by
  rw [list_malts_dispatch] at __h
  cases __r : __kayo_fn_list_malts_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_malts_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) :
    KayoProg.eval (__kayo_req_list_malts (ε := ε) es) (runFuel kayo_entry_pat_malts_step __k) =
      match __kayo_fn_list_malts_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_malts_dispatch]
  cases __kayo_fn_list_malts_fuel __k es <;> rfl

theorem list_malts_request_run (__k : Nat) (es : (List KListPatElem)) :
    KayoProg.run (__kayo_req_list_malts (ε := Empty) es) (runFuel kayo_entry_pat_malts_step __k) = __kayo_fn_list_malts_fuel __k es := by
  unfold KayoProg.run
  rw [list_malts_request_eval]
  cases __kayo_fn_list_malts_fuel __k es <;> rfl


theorem normalize_pat_zero (p : KPat) :
    __kayo_fn_normalize_pat_fuel 0 p = .timeout := rfl

theorem normalize_pat_raw_succ (__k : Nat) (p : KPat) :
    runFuel kayo_entry_pat_malts_step (__k + 1) (.call_normalize_pat p) =
      tagOutcome kayo_entry_pat_maltsOut.ret_normalize_pat (KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k) kayo_entry_pat_maltsOut.ret_normalize_pat

theorem normalize_pat_succ (__k : Nat) (p : KPat) :
    __kayo_fn_normalize_pat_fuel (__k + 1) p = KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k) := by
  unfold __kayo_fn_normalize_pat_fuel
  rw [normalize_pat_raw_succ]
  cases KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k) <;> rfl

theorem normalize_pat_dispatch (__k : Nat) (p : KPat) :
    runFuel kayo_entry_pat_malts_step __k (.call_normalize_pat p) = tagOutcome kayo_entry_pat_maltsOut.ret_normalize_pat (__kayo_fn_normalize_pat_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [normalize_pat_raw_succ, normalize_pat_succ]

theorem normalize_pat_return_tag (__k : Nat) (p : KPat) (__out : kayo_entry_pat_maltsOut)
    (__h : runFuel kayo_entry_pat_malts_step __k (.call_normalize_pat p) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_normalize_pat __v ∧ __kayo_fn_normalize_pat_fuel __k p = .ok __v := by
  rw [normalize_pat_dispatch] at __h
  cases __r : __kayo_fn_normalize_pat_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem normalize_pat_request_eval {ε : Type} (__k : Nat) (p : KPat) :
    KayoProg.eval (__kayo_req_normalize_pat (ε := ε) p) (runFuel kayo_entry_pat_malts_step __k) =
      match __kayo_fn_normalize_pat_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_normalize_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, normalize_pat_dispatch]
  cases __kayo_fn_normalize_pat_fuel __k p <;> rfl

theorem normalize_pat_request_run (__k : Nat) (p : KPat) :
    KayoProg.run (__kayo_req_normalize_pat (ε := Empty) p) (runFuel kayo_entry_pat_malts_step __k) = __kayo_fn_normalize_pat_fuel __k p := by
  unfold KayoProg.run
  rw [normalize_pat_request_eval]
  cases __kayo_fn_normalize_pat_fuel __k p <;> rfl


theorem pats_malts_zero (ps : (List KPat)) :
    __kayo_fn_pats_malts_fuel 0 ps = .timeout := rfl

theorem pats_malts_raw_succ (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_entry_pat_malts_step (__k + 1) (.call_pats_malts ps) =
      tagOutcome kayo_entry_pat_maltsOut.ret_pats_malts (KayoProg.run (__kayo_body_pats_malts ps) (runFuel kayo_entry_pat_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pats_malts ps) (runFuel kayo_entry_pat_malts_step __k) kayo_entry_pat_maltsOut.ret_pats_malts

theorem pats_malts_succ (__k : Nat) (ps : (List KPat)) :
    __kayo_fn_pats_malts_fuel (__k + 1) ps = KayoProg.run (__kayo_body_pats_malts ps) (runFuel kayo_entry_pat_malts_step __k) := by
  unfold __kayo_fn_pats_malts_fuel
  rw [pats_malts_raw_succ]
  cases KayoProg.run (__kayo_body_pats_malts ps) (runFuel kayo_entry_pat_malts_step __k) <;> rfl

theorem pats_malts_dispatch (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_entry_pat_malts_step __k (.call_pats_malts ps) = tagOutcome kayo_entry_pat_maltsOut.ret_pats_malts (__kayo_fn_pats_malts_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pats_malts_raw_succ, pats_malts_succ]

theorem pats_malts_return_tag (__k : Nat) (ps : (List KPat)) (__out : kayo_entry_pat_maltsOut)
    (__h : runFuel kayo_entry_pat_malts_step __k (.call_pats_malts ps) = .ok __out) :
    ∃ __v : (List (List (MPat × ((List String) × Bool)))), __out = .ret_pats_malts __v ∧ __kayo_fn_pats_malts_fuel __k ps = .ok __v := by
  rw [pats_malts_dispatch] at __h
  cases __r : __kayo_fn_pats_malts_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pats_malts_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) :
    KayoProg.eval (__kayo_req_pats_malts (ε := ε) ps) (runFuel kayo_entry_pat_malts_step __k) =
      match __kayo_fn_pats_malts_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pats_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pats_malts_dispatch]
  cases __kayo_fn_pats_malts_fuel __k ps <;> rfl

theorem pats_malts_request_run (__k : Nat) (ps : (List KPat)) :
    KayoProg.run (__kayo_req_pats_malts (ε := Empty) ps) (runFuel kayo_entry_pat_malts_step __k) = __kayo_fn_pats_malts_fuel __k ps := by
  unfold KayoProg.run
  rw [pats_malts_request_eval]
  cases __kayo_fn_pats_malts_fuel __k ps <;> rfl


theorem rec_malts_zero (key : String) (fps : KFieldPatList) :
    __kayo_fn_rec_malts_fuel 0 key fps = .timeout := rfl

theorem rec_malts_raw_succ (__k : Nat) (key : String) (fps : KFieldPatList) :
    runFuel kayo_entry_pat_malts_step (__k + 1) (.call_rec_malts key fps) =
      tagOutcome kayo_entry_pat_maltsOut.ret_rec_malts (KayoProg.run (__kayo_body_rec_malts key fps) (runFuel kayo_entry_pat_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rec_malts key fps) (runFuel kayo_entry_pat_malts_step __k) kayo_entry_pat_maltsOut.ret_rec_malts

theorem rec_malts_succ (__k : Nat) (key : String) (fps : KFieldPatList) :
    __kayo_fn_rec_malts_fuel (__k + 1) key fps = KayoProg.run (__kayo_body_rec_malts key fps) (runFuel kayo_entry_pat_malts_step __k) := by
  unfold __kayo_fn_rec_malts_fuel
  rw [rec_malts_raw_succ]
  cases KayoProg.run (__kayo_body_rec_malts key fps) (runFuel kayo_entry_pat_malts_step __k) <;> rfl

theorem rec_malts_dispatch (__k : Nat) (key : String) (fps : KFieldPatList) :
    runFuel kayo_entry_pat_malts_step __k (.call_rec_malts key fps) = tagOutcome kayo_entry_pat_maltsOut.ret_rec_malts (__kayo_fn_rec_malts_fuel __k key fps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rec_malts_raw_succ, rec_malts_succ]

theorem rec_malts_return_tag (__k : Nat) (key : String) (fps : KFieldPatList) (__out : kayo_entry_pat_maltsOut)
    (__h : runFuel kayo_entry_pat_malts_step __k (.call_rec_malts key fps) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_rec_malts __v ∧ __kayo_fn_rec_malts_fuel __k key fps = .ok __v := by
  rw [rec_malts_dispatch] at __h
  cases __r : __kayo_fn_rec_malts_fuel __k key fps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rec_malts_request_eval {ε : Type} (__k : Nat) (key : String) (fps : KFieldPatList) :
    KayoProg.eval (__kayo_req_rec_malts (ε := ε) key fps) (runFuel kayo_entry_pat_malts_step __k) =
      match __kayo_fn_rec_malts_fuel __k key fps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rec_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rec_malts_dispatch]
  cases __kayo_fn_rec_malts_fuel __k key fps <;> rfl

theorem rec_malts_request_run (__k : Nat) (key : String) (fps : KFieldPatList) :
    KayoProg.run (__kayo_req_rec_malts (ε := Empty) key fps) (runFuel kayo_entry_pat_malts_step __k) = __kayo_fn_rec_malts_fuel __k key fps := by
  unfold KayoProg.run
  rw [rec_malts_request_eval]
  cases __kayo_fn_rec_malts_fuel __k key fps <;> rfl


theorem tuple_malts_zero (ps : (List KPat)) :
    __kayo_fn_tuple_malts_fuel 0 ps = .timeout := rfl

theorem tuple_malts_raw_succ (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_entry_pat_malts_step (__k + 1) (.call_tuple_malts ps) =
      tagOutcome kayo_entry_pat_maltsOut.ret_tuple_malts (KayoProg.run (__kayo_body_tuple_malts ps) (runFuel kayo_entry_pat_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tuple_malts ps) (runFuel kayo_entry_pat_malts_step __k) kayo_entry_pat_maltsOut.ret_tuple_malts

theorem tuple_malts_succ (__k : Nat) (ps : (List KPat)) :
    __kayo_fn_tuple_malts_fuel (__k + 1) ps = KayoProg.run (__kayo_body_tuple_malts ps) (runFuel kayo_entry_pat_malts_step __k) := by
  unfold __kayo_fn_tuple_malts_fuel
  rw [tuple_malts_raw_succ]
  cases KayoProg.run (__kayo_body_tuple_malts ps) (runFuel kayo_entry_pat_malts_step __k) <;> rfl

theorem tuple_malts_dispatch (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_entry_pat_malts_step __k (.call_tuple_malts ps) = tagOutcome kayo_entry_pat_maltsOut.ret_tuple_malts (__kayo_fn_tuple_malts_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tuple_malts_raw_succ, tuple_malts_succ]

theorem tuple_malts_return_tag (__k : Nat) (ps : (List KPat)) (__out : kayo_entry_pat_maltsOut)
    (__h : runFuel kayo_entry_pat_malts_step __k (.call_tuple_malts ps) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_tuple_malts __v ∧ __kayo_fn_tuple_malts_fuel __k ps = .ok __v := by
  rw [tuple_malts_dispatch] at __h
  cases __r : __kayo_fn_tuple_malts_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tuple_malts_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) :
    KayoProg.eval (__kayo_req_tuple_malts (ε := ε) ps) (runFuel kayo_entry_pat_malts_step __k) =
      match __kayo_fn_tuple_malts_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tuple_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tuple_malts_dispatch]
  cases __kayo_fn_tuple_malts_fuel __k ps <;> rfl

theorem tuple_malts_request_run (__k : Nat) (ps : (List KPat)) :
    KayoProg.run (__kayo_req_tuple_malts (ε := Empty) ps) (runFuel kayo_entry_pat_malts_step __k) = __kayo_fn_tuple_malts_fuel __k ps := by
  unfold KayoProg.run
  rw [tuple_malts_request_eval]
  cases __kayo_fn_tuple_malts_fuel __k ps <;> rfl


end KayoSpec
