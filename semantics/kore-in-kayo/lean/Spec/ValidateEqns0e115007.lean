module
public import Spec.Validate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem names_ok_zero (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    __kayo_fn_names_ok_fuel 0 sorts syms p = .timeout := rfl

theorem names_ok_raw_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    runFuel kayo_names_ok_step (__k + 1) (.call_names_ok sorts syms p) =
      tagOutcome kayo_names_okOut.ret_names_ok (KayoProg.run (__kayo_body_names_ok sorts syms p) (runFuel kayo_names_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_names_ok sorts syms p) (runFuel kayo_names_ok_step __k) kayo_names_okOut.ret_names_ok

theorem names_ok_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    __kayo_fn_names_ok_fuel (__k + 1) sorts syms p = KayoProg.run (__kayo_body_names_ok sorts syms p) (runFuel kayo_names_ok_step __k) := by
  unfold __kayo_fn_names_ok_fuel
  rw [names_ok_raw_succ]
  cases KayoProg.run (__kayo_body_names_ok sorts syms p) (runFuel kayo_names_ok_step __k) <;> rfl

theorem names_ok_dispatch (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    runFuel kayo_names_ok_step __k (.call_names_ok sorts syms p) = tagOutcome kayo_names_okOut.ret_names_ok (__kayo_fn_names_ok_fuel __k sorts syms p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [names_ok_raw_succ, names_ok_succ]

theorem names_ok_return_tag (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) (__out : kayo_names_okOut)
    (__h : runFuel kayo_names_ok_step __k (.call_names_ok sorts syms p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_names_ok __v ∧ __kayo_fn_names_ok_fuel __k sorts syms p = .ok __v := by
  rw [names_ok_dispatch] at __h
  cases __r : __kayo_fn_names_ok_fuel __k sorts syms p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem names_ok_request_eval {ε : Type} (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_names_ok (ε := ε) sorts syms p) (runFuel kayo_names_ok_step __k) =
      match __kayo_fn_names_ok_fuel __k sorts syms p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_names_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, names_ok_dispatch]
  cases __kayo_fn_names_ok_fuel __k sorts syms p <;> rfl

theorem names_ok_request_run (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    KayoProg.run (__kayo_req_names_ok (ε := Empty) sorts syms p) (runFuel kayo_names_ok_step __k) = __kayo_fn_names_ok_fuel __k sorts syms p := by
  unfold KayoProg.run
  rw [names_ok_request_eval]
  cases __kayo_fn_names_ok_fuel __k sorts syms p <;> rfl


theorem checked_zero (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    __kayo_fn_checked_fuel 0 sorts syms params p = .timeout := rfl

theorem checked_raw_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    runFuel kayo_checked_step (__k + 1) (.call_checked sorts syms params p) =
      tagOutcome kayo_checkedOut.ret_checked (KayoProg.run (__kayo_body_checked sorts syms params p) (runFuel kayo_checked_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_checked sorts syms params p) (runFuel kayo_checked_step __k) kayo_checkedOut.ret_checked

theorem checked_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    __kayo_fn_checked_fuel (__k + 1) sorts syms params p = KayoProg.run (__kayo_body_checked sorts syms params p) (runFuel kayo_checked_step __k) := by
  unfold __kayo_fn_checked_fuel
  rw [checked_raw_succ]
  cases KayoProg.run (__kayo_body_checked sorts syms params p) (runFuel kayo_checked_step __k) <;> rfl

theorem checked_dispatch (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    runFuel kayo_checked_step __k (.call_checked sorts syms params p) = tagOutcome kayo_checkedOut.ret_checked (__kayo_fn_checked_fuel __k sorts syms params p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [checked_raw_succ, checked_succ]

theorem checked_return_tag (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) (__out : kayo_checkedOut)
    (__h : runFuel kayo_checked_step __k (.call_checked sorts syms params p) = .ok __out) :
    ∃ __v : (Option KoreSort), __out = .ret_checked __v ∧ __kayo_fn_checked_fuel __k sorts syms params p = .ok __v := by
  rw [checked_dispatch] at __h
  cases __r : __kayo_fn_checked_fuel __k sorts syms params p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem checked_request_eval {ε : Type} (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_checked (ε := ε) sorts syms params p) (runFuel kayo_checked_step __k) =
      match __kayo_fn_checked_fuel __k sorts syms params p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_checked KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, checked_dispatch]
  cases __kayo_fn_checked_fuel __k sorts syms params p <;> rfl

theorem checked_request_run (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_checked (ε := Empty) sorts syms params p) (runFuel kayo_checked_step __k) = __kayo_fn_checked_fuel __k sorts syms params p := by
  unfold KayoProg.run
  rw [checked_request_eval]
  cases __kayo_fn_checked_fuel __k sorts syms params p <;> rfl


theorem no_outside_zero (sig : Sig) (p : KorePattern) :
    __kayo_fn_no_outside_fuel 0 sig p = .timeout := rfl

theorem no_outside_raw_succ (__k : Nat) (sig : Sig) (p : KorePattern) :
    runFuel kayo_no_outside_step (__k + 1) (.call_no_outside sig p) =
      tagOutcome kayo_no_outsideOut.ret_no_outside (KayoProg.run (__kayo_body_no_outside sig p) (runFuel kayo_no_outside_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_no_outside sig p) (runFuel kayo_no_outside_step __k) kayo_no_outsideOut.ret_no_outside

theorem no_outside_succ (__k : Nat) (sig : Sig) (p : KorePattern) :
    __kayo_fn_no_outside_fuel (__k + 1) sig p = KayoProg.run (__kayo_body_no_outside sig p) (runFuel kayo_no_outside_step __k) := by
  unfold __kayo_fn_no_outside_fuel
  rw [no_outside_raw_succ]
  cases KayoProg.run (__kayo_body_no_outside sig p) (runFuel kayo_no_outside_step __k) <;> rfl

theorem no_outside_dispatch (__k : Nat) (sig : Sig) (p : KorePattern) :
    runFuel kayo_no_outside_step __k (.call_no_outside sig p) = tagOutcome kayo_no_outsideOut.ret_no_outside (__kayo_fn_no_outside_fuel __k sig p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [no_outside_raw_succ, no_outside_succ]

theorem no_outside_return_tag (__k : Nat) (sig : Sig) (p : KorePattern) (__out : kayo_no_outsideOut)
    (__h : runFuel kayo_no_outside_step __k (.call_no_outside sig p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_no_outside __v ∧ __kayo_fn_no_outside_fuel __k sig p = .ok __v := by
  rw [no_outside_dispatch] at __h
  cases __r : __kayo_fn_no_outside_fuel __k sig p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem no_outside_request_eval {ε : Type} (__k : Nat) (sig : Sig) (p : KorePattern) :
    KayoProg.eval (__kayo_req_no_outside (ε := ε) sig p) (runFuel kayo_no_outside_step __k) =
      match __kayo_fn_no_outside_fuel __k sig p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_no_outside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, no_outside_dispatch]
  cases __kayo_fn_no_outside_fuel __k sig p <;> rfl

theorem no_outside_request_run (__k : Nat) (sig : Sig) (p : KorePattern) :
    KayoProg.run (__kayo_req_no_outside (ε := Empty) sig p) (runFuel kayo_no_outside_step __k) = __kayo_fn_no_outside_fuel __k sig p := by
  unfold KayoProg.run
  rw [no_outside_request_eval]
  cases __kayo_fn_no_outside_fuel __k sig p <;> rfl


theorem nested_past_zero (p : KorePattern) (room : Int) :
    __kayo_fn_nested_past_fuel 0 p room = .timeout := rfl

theorem nested_past_raw_succ (__k : Nat) (p : KorePattern) (room : Int) :
    runFuel kayo_nested_past_step (__k + 1) (.call_nested_past p room) =
      tagOutcome kayo_nested_pastOut.ret_nested_past (KayoProg.run (__kayo_body_nested_past p room) (runFuel kayo_nested_past_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_nested_past p room) (runFuel kayo_nested_past_step __k) kayo_nested_pastOut.ret_nested_past

theorem nested_past_succ (__k : Nat) (p : KorePattern) (room : Int) :
    __kayo_fn_nested_past_fuel (__k + 1) p room = KayoProg.run (__kayo_body_nested_past p room) (runFuel kayo_nested_past_step __k) := by
  unfold __kayo_fn_nested_past_fuel
  rw [nested_past_raw_succ]
  cases KayoProg.run (__kayo_body_nested_past p room) (runFuel kayo_nested_past_step __k) <;> rfl

theorem nested_past_dispatch (__k : Nat) (p : KorePattern) (room : Int) :
    runFuel kayo_nested_past_step __k (.call_nested_past p room) = tagOutcome kayo_nested_pastOut.ret_nested_past (__kayo_fn_nested_past_fuel __k p room) := by
  cases __k with
  | zero => rfl
  | succ k => rw [nested_past_raw_succ, nested_past_succ]

theorem nested_past_return_tag (__k : Nat) (p : KorePattern) (room : Int) (__out : kayo_nested_pastOut)
    (__h : runFuel kayo_nested_past_step __k (.call_nested_past p room) = .ok __out) :
    ∃ __v : Bool, __out = .ret_nested_past __v ∧ __kayo_fn_nested_past_fuel __k p room = .ok __v := by
  rw [nested_past_dispatch] at __h
  cases __r : __kayo_fn_nested_past_fuel __k p room <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem nested_past_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (room : Int) :
    KayoProg.eval (__kayo_req_nested_past (ε := ε) p room) (runFuel kayo_nested_past_step __k) =
      match __kayo_fn_nested_past_fuel __k p room with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_nested_past KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, nested_past_dispatch]
  cases __kayo_fn_nested_past_fuel __k p room <;> rfl

theorem nested_past_request_run (__k : Nat) (p : KorePattern) (room : Int) :
    KayoProg.run (__kayo_req_nested_past (ε := Empty) p room) (runFuel kayo_nested_past_step __k) = __kayo_fn_nested_past_fuel __k p room := by
  unfold KayoProg.run
  rw [nested_past_request_eval]
  cases __kayo_fn_nested_past_fuel __k p room <;> rfl


theorem free_vars_zero (p : KorePattern) :
    __kayo_fn_free_vars_fuel 0 p = .timeout := rfl

theorem free_vars_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_free_vars_step (__k + 1) (.call_free_vars p) =
      tagOutcome kayo_free_varsOut.ret_free_vars (KayoProg.run (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k) kayo_free_varsOut.ret_free_vars

theorem free_vars_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_free_vars_fuel (__k + 1) p = KayoProg.run (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k) := by
  unfold __kayo_fn_free_vars_fuel
  rw [free_vars_raw_succ]
  cases KayoProg.run (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k) <;> rfl

theorem free_vars_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_free_vars_step __k (.call_free_vars p) = tagOutcome kayo_free_varsOut.ret_free_vars (__kayo_fn_free_vars_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [free_vars_raw_succ, free_vars_succ]

theorem free_vars_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_free_varsOut)
    (__h : runFuel kayo_free_vars_step __k (.call_free_vars p) = .ok __out) :
    ∃ __v : (List (String × KoreSort)), __out = .ret_free_vars __v ∧ __kayo_fn_free_vars_fuel __k p = .ok __v := by
  rw [free_vars_dispatch] at __h
  cases __r : __kayo_fn_free_vars_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem free_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_free_vars (ε := ε) p) (runFuel kayo_free_vars_step __k) =
      match __kayo_fn_free_vars_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_free_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, free_vars_dispatch]
  cases __kayo_fn_free_vars_fuel __k p <;> rfl

theorem free_vars_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_free_vars (ε := Empty) p) (runFuel kayo_free_vars_step __k) = __kayo_fn_free_vars_fuel __k p := by
  unfold KayoProg.run
  rw [free_vars_request_eval]
  cases __kayo_fn_free_vars_fuel __k p <;> rfl


end KayoSpec
