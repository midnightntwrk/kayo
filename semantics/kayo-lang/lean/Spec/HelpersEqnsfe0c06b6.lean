module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem list_elem_to_pat_zero (el : KListElem) :
    __kayo_fn_list_elem_to_pat_fuel 0 el = .timeout := rfl

theorem list_elem_to_pat_raw_succ (__k : Nat) (el : KListElem) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_list_elem_to_pat el) =
      tagOutcome kayo_list_elem_to_patOut.ret_list_elem_to_pat (KayoProg.run (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_list_elem_to_pat

theorem list_elem_to_pat_succ (__k : Nat) (el : KListElem) :
    __kayo_fn_list_elem_to_pat_fuel (__k + 1) el = KayoProg.run (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_list_elem_to_pat_fuel
  rw [list_elem_to_pat_raw_succ]
  cases KayoProg.run (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem list_elem_to_pat_dispatch (__k : Nat) (el : KListElem) :
    runFuel kayo_list_elem_to_pat_step __k (.call_list_elem_to_pat el) = tagOutcome kayo_list_elem_to_patOut.ret_list_elem_to_pat (__kayo_fn_list_elem_to_pat_fuel __k el) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_elem_to_pat_raw_succ, list_elem_to_pat_succ]

theorem list_elem_to_pat_return_tag (__k : Nat) (el : KListElem) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_list_elem_to_pat el) = .ok __out) :
    ∃ __v : KListPatElem, __out = .ret_list_elem_to_pat __v ∧ __kayo_fn_list_elem_to_pat_fuel __k el = .ok __v := by
  rw [list_elem_to_pat_dispatch] at __h
  cases __r : __kayo_fn_list_elem_to_pat_fuel __k el <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_elem_to_pat_request_eval {ε : Type} (__k : Nat) (el : KListElem) :
    KayoProg.eval (__kayo_req_list_elem_to_pat (ε := ε) el) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_list_elem_to_pat_fuel __k el with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_elem_to_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_elem_to_pat_dispatch]
  cases __kayo_fn_list_elem_to_pat_fuel __k el <;> rfl

theorem list_elem_to_pat_request_run (__k : Nat) (el : KListElem) :
    KayoProg.run (__kayo_req_list_elem_to_pat (ε := Empty) el) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_list_elem_to_pat_fuel __k el := by
  unfold KayoProg.run
  rw [list_elem_to_pat_request_eval]
  cases __kayo_fn_list_elem_to_pat_fuel __k el <;> rfl


theorem list_elems_to_pat_list_zero (xs : (List KListElem)) :
    __kayo_fn_list_elems_to_pat_list_fuel 0 xs = .timeout := rfl

theorem list_elems_to_pat_list_raw_succ (__k : Nat) (xs : (List KListElem)) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_list_elems_to_pat_list xs) =
      tagOutcome kayo_list_elem_to_patOut.ret_list_elems_to_pat_list (KayoProg.run (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_list_elems_to_pat_list

theorem list_elems_to_pat_list_succ (__k : Nat) (xs : (List KListElem)) :
    __kayo_fn_list_elems_to_pat_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_list_elems_to_pat_list_fuel
  rw [list_elems_to_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem list_elems_to_pat_list_dispatch (__k : Nat) (xs : (List KListElem)) :
    runFuel kayo_list_elem_to_pat_step __k (.call_list_elems_to_pat_list xs) = tagOutcome kayo_list_elem_to_patOut.ret_list_elems_to_pat_list (__kayo_fn_list_elems_to_pat_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_elems_to_pat_list_raw_succ, list_elems_to_pat_list_succ]

theorem list_elems_to_pat_list_return_tag (__k : Nat) (xs : (List KListElem)) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_list_elems_to_pat_list xs) = .ok __out) :
    ∃ __v : KListPatElemList, __out = .ret_list_elems_to_pat_list __v ∧ __kayo_fn_list_elems_to_pat_list_fuel __k xs = .ok __v := by
  rw [list_elems_to_pat_list_dispatch] at __h
  cases __r : __kayo_fn_list_elems_to_pat_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_elems_to_pat_list_request_eval {ε : Type} (__k : Nat) (xs : (List KListElem)) :
    KayoProg.eval (__kayo_req_list_elems_to_pat_list (ε := ε) xs) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_list_elems_to_pat_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_elems_to_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_elems_to_pat_list_dispatch]
  cases __kayo_fn_list_elems_to_pat_list_fuel __k xs <;> rfl

theorem list_elems_to_pat_list_request_run (__k : Nat) (xs : (List KListElem)) :
    KayoProg.run (__kayo_req_list_elems_to_pat_list (ε := Empty) xs) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_list_elems_to_pat_list_fuel __k xs := by
  unfold KayoProg.run
  rw [list_elems_to_pat_list_request_eval]
  cases __kayo_fn_list_elems_to_pat_list_fuel __k xs <;> rfl


theorem inits_to_field_pat_list_zero (xs : (List KFieldInit)) :
    __kayo_fn_inits_to_field_pat_list_fuel 0 xs = .timeout := rfl

theorem inits_to_field_pat_list_raw_succ (__k : Nat) (xs : (List KFieldInit)) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_inits_to_field_pat_list xs) =
      tagOutcome kayo_list_elem_to_patOut.ret_inits_to_field_pat_list (KayoProg.run (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_inits_to_field_pat_list

theorem inits_to_field_pat_list_succ (__k : Nat) (xs : (List KFieldInit)) :
    __kayo_fn_inits_to_field_pat_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_inits_to_field_pat_list_fuel
  rw [inits_to_field_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem inits_to_field_pat_list_dispatch (__k : Nat) (xs : (List KFieldInit)) :
    runFuel kayo_list_elem_to_pat_step __k (.call_inits_to_field_pat_list xs) = tagOutcome kayo_list_elem_to_patOut.ret_inits_to_field_pat_list (__kayo_fn_inits_to_field_pat_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inits_to_field_pat_list_raw_succ, inits_to_field_pat_list_succ]

theorem inits_to_field_pat_list_return_tag (__k : Nat) (xs : (List KFieldInit)) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_inits_to_field_pat_list xs) = .ok __out) :
    ∃ __v : KFieldPatList, __out = .ret_inits_to_field_pat_list __v ∧ __kayo_fn_inits_to_field_pat_list_fuel __k xs = .ok __v := by
  rw [inits_to_field_pat_list_dispatch] at __h
  cases __r : __kayo_fn_inits_to_field_pat_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inits_to_field_pat_list_request_eval {ε : Type} (__k : Nat) (xs : (List KFieldInit)) :
    KayoProg.eval (__kayo_req_inits_to_field_pat_list (ε := ε) xs) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_inits_to_field_pat_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inits_to_field_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inits_to_field_pat_list_dispatch]
  cases __kayo_fn_inits_to_field_pat_list_fuel __k xs <;> rfl

theorem inits_to_field_pat_list_request_run (__k : Nat) (xs : (List KFieldInit)) :
    KayoProg.run (__kayo_req_inits_to_field_pat_list (ε := Empty) xs) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_inits_to_field_pat_list_fuel __k xs := by
  unfold KayoProg.run
  rw [inits_to_field_pat_list_request_eval]
  cases __kayo_fn_inits_to_field_pat_list_fuel __k xs <;> rfl


theorem exprs_to_pat_list_zero (xs : (List KExpr)) :
    __kayo_fn_exprs_to_pat_list_fuel 0 xs = .timeout := rfl

theorem exprs_to_pat_list_raw_succ (__k : Nat) (xs : (List KExpr)) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_exprs_to_pat_list xs) =
      tagOutcome kayo_list_elem_to_patOut.ret_exprs_to_pat_list (KayoProg.run (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_exprs_to_pat_list

theorem exprs_to_pat_list_succ (__k : Nat) (xs : (List KExpr)) :
    __kayo_fn_exprs_to_pat_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_exprs_to_pat_list_fuel
  rw [exprs_to_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem exprs_to_pat_list_dispatch (__k : Nat) (xs : (List KExpr)) :
    runFuel kayo_list_elem_to_pat_step __k (.call_exprs_to_pat_list xs) = tagOutcome kayo_list_elem_to_patOut.ret_exprs_to_pat_list (__kayo_fn_exprs_to_pat_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_to_pat_list_raw_succ, exprs_to_pat_list_succ]

theorem exprs_to_pat_list_return_tag (__k : Nat) (xs : (List KExpr)) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_exprs_to_pat_list xs) = .ok __out) :
    ∃ __v : KPatList, __out = .ret_exprs_to_pat_list __v ∧ __kayo_fn_exprs_to_pat_list_fuel __k xs = .ok __v := by
  rw [exprs_to_pat_list_dispatch] at __h
  cases __r : __kayo_fn_exprs_to_pat_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_to_pat_list_request_eval {ε : Type} (__k : Nat) (xs : (List KExpr)) :
    KayoProg.eval (__kayo_req_exprs_to_pat_list (ε := ε) xs) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_exprs_to_pat_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_to_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_to_pat_list_dispatch]
  cases __kayo_fn_exprs_to_pat_list_fuel __k xs <;> rfl

theorem exprs_to_pat_list_request_run (__k : Nat) (xs : (List KExpr)) :
    KayoProg.run (__kayo_req_exprs_to_pat_list (ε := Empty) xs) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_exprs_to_pat_list_fuel __k xs := by
  unfold KayoProg.run
  rw [exprs_to_pat_list_request_eval]
  cases __kayo_fn_exprs_to_pat_list_fuel __k xs <;> rfl


theorem expr_to_pat_zero (e : KExpr) :
    __kayo_fn_expr_to_pat_fuel 0 e = .timeout := rfl

theorem expr_to_pat_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_expr_to_pat e) =
      tagOutcome kayo_list_elem_to_patOut.ret_expr_to_pat (KayoProg.run (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_expr_to_pat

theorem expr_to_pat_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_expr_to_pat_fuel (__k + 1) e = KayoProg.run (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_expr_to_pat_fuel
  rw [expr_to_pat_raw_succ]
  cases KayoProg.run (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem expr_to_pat_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_list_elem_to_pat_step __k (.call_expr_to_pat e) = tagOutcome kayo_list_elem_to_patOut.ret_expr_to_pat (__kayo_fn_expr_to_pat_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_to_pat_raw_succ, expr_to_pat_succ]

theorem expr_to_pat_return_tag (__k : Nat) (e : KExpr) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_expr_to_pat e) = .ok __out) :
    ∃ __v : KPat, __out = .ret_expr_to_pat __v ∧ __kayo_fn_expr_to_pat_fuel __k e = .ok __v := by
  rw [expr_to_pat_dispatch] at __h
  cases __r : __kayo_fn_expr_to_pat_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_to_pat_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_expr_to_pat (ε := ε) e) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_expr_to_pat_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_to_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_to_pat_dispatch]
  cases __kayo_fn_expr_to_pat_fuel __k e <;> rfl

theorem expr_to_pat_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_expr_to_pat (ε := Empty) e) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_expr_to_pat_fuel __k e := by
  unfold KayoProg.run
  rw [expr_to_pat_request_eval]
  cases __kayo_fn_expr_to_pat_fuel __k e <;> rfl


end KayoSpec
