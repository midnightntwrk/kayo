module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem state_parts_zero (st : KStateExpr) :
    __kayo_fn_state_parts_fuel 0 st = .timeout := rfl

theorem state_parts_raw_succ (__k : Nat) (st : KStateExpr) :
    runFuel kayo_state_parts_step (__k + 1) (.call_state_parts st) =
      tagOutcome kayo_state_partsOut.ret_state_parts (KayoProg.run (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k) kayo_state_partsOut.ret_state_parts

theorem state_parts_succ (__k : Nat) (st : KStateExpr) :
    __kayo_fn_state_parts_fuel (__k + 1) st = KayoProg.run (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k) := by
  unfold __kayo_fn_state_parts_fuel
  rw [state_parts_raw_succ]
  cases KayoProg.run (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k) <;> rfl

theorem state_parts_dispatch (__k : Nat) (st : KStateExpr) :
    runFuel kayo_state_parts_step __k (.call_state_parts st) = tagOutcome kayo_state_partsOut.ret_state_parts (__kayo_fn_state_parts_fuel __k st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_parts_raw_succ, state_parts_succ]

theorem state_parts_return_tag (__k : Nat) (st : KStateExpr) (__out : kayo_state_partsOut)
    (__h : runFuel kayo_state_parts_step __k (.call_state_parts st) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_state_parts __v ∧ __kayo_fn_state_parts_fuel __k st = .ok __v := by
  rw [state_parts_dispatch] at __h
  cases __r : __kayo_fn_state_parts_fuel __k st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_parts_request_eval {ε : Type} (__k : Nat) (st : KStateExpr) :
    KayoProg.eval (__kayo_req_state_parts (ε := ε) st) (runFuel kayo_state_parts_step __k) =
      match __kayo_fn_state_parts_fuel __k st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_parts_dispatch]
  cases __kayo_fn_state_parts_fuel __k st <;> rfl

theorem state_parts_request_run (__k : Nat) (st : KStateExpr) :
    KayoProg.run (__kayo_req_state_parts (ε := Empty) st) (runFuel kayo_state_parts_step __k) = __kayo_fn_state_parts_fuel __k st := by
  unfold KayoProg.run
  rw [state_parts_request_eval]
  cases __kayo_fn_state_parts_fuel __k st <;> rfl


theorem settle_attrs_zero (xs : (List KAttr)) (s : Elab) :
    __kayo_fn_settle_attrs_fuel 0 xs s = .timeout := rfl

theorem settle_attrs_raw_succ (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    runFuel kayo_settle_attrs_step (__k + 1) (.call_settle_attrs xs s) =
      tagOutcome kayo_settle_attrsOut.ret_settle_attrs (KayoProg.run (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k) kayo_settle_attrsOut.ret_settle_attrs

theorem settle_attrs_succ (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    __kayo_fn_settle_attrs_fuel (__k + 1) xs s = KayoProg.run (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k) := by
  unfold __kayo_fn_settle_attrs_fuel
  rw [settle_attrs_raw_succ]
  cases KayoProg.run (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k) <;> rfl

theorem settle_attrs_dispatch (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    runFuel kayo_settle_attrs_step __k (.call_settle_attrs xs s) = tagOutcome kayo_settle_attrsOut.ret_settle_attrs (__kayo_fn_settle_attrs_fuel __k xs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_attrs_raw_succ, settle_attrs_succ]

theorem settle_attrs_return_tag (__k : Nat) (xs : (List KAttr)) (s : Elab) (__out : kayo_settle_attrsOut)
    (__h : runFuel kayo_settle_attrs_step __k (.call_settle_attrs xs s) = .ok __out) :
    ∃ __v : (List KAttr), __out = .ret_settle_attrs __v ∧ __kayo_fn_settle_attrs_fuel __k xs s = .ok __v := by
  rw [settle_attrs_dispatch] at __h
  cases __r : __kayo_fn_settle_attrs_fuel __k xs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_attrs_request_eval {ε : Type} (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_attrs (ε := ε) xs s) (runFuel kayo_settle_attrs_step __k) =
      match __kayo_fn_settle_attrs_fuel __k xs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_attrs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_attrs_dispatch]
  cases __kayo_fn_settle_attrs_fuel __k xs s <;> rfl

theorem settle_attrs_request_run (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_attrs (ε := Empty) xs s) (runFuel kayo_settle_attrs_step __k) = __kayo_fn_settle_attrs_fuel __k xs s := by
  unfold KayoProg.run
  rw [settle_attrs_request_eval]
  cases __kayo_fn_settle_attrs_fuel __k xs s <;> rfl


theorem elab_item_zero (env : VerifyEnv) (it : KTopItem) :
    __kayo_fn_elab_item_fuel 0 env it = .timeout := rfl

theorem elab_item_raw_succ (__k : Nat) (env : VerifyEnv) (it : KTopItem) :
    runFuel kayo_elab_item_step (__k + 1) (.call_elab_item env it) =
      tagOutcome kayo_elab_itemOut.ret_elab_item (KayoProg.run (__kayo_body_elab_item env it) (runFuel kayo_elab_item_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_item env it) (runFuel kayo_elab_item_step __k) kayo_elab_itemOut.ret_elab_item

theorem elab_item_succ (__k : Nat) (env : VerifyEnv) (it : KTopItem) :
    __kayo_fn_elab_item_fuel (__k + 1) env it = KayoProg.run (__kayo_body_elab_item env it) (runFuel kayo_elab_item_step __k) := by
  unfold __kayo_fn_elab_item_fuel
  rw [elab_item_raw_succ]
  cases KayoProg.run (__kayo_body_elab_item env it) (runFuel kayo_elab_item_step __k) <;> rfl

theorem elab_item_dispatch (__k : Nat) (env : VerifyEnv) (it : KTopItem) :
    runFuel kayo_elab_item_step __k (.call_elab_item env it) = tagOutcome kayo_elab_itemOut.ret_elab_item (__kayo_fn_elab_item_fuel __k env it) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_item_raw_succ, elab_item_succ]

theorem elab_item_return_tag (__k : Nat) (env : VerifyEnv) (it : KTopItem) (__out : kayo_elab_itemOut)
    (__h : runFuel kayo_elab_item_step __k (.call_elab_item env it) = .ok __out) :
    ∃ __v : (Except String KTopItem), __out = .ret_elab_item __v ∧ __kayo_fn_elab_item_fuel __k env it = .ok __v := by
  rw [elab_item_dispatch] at __h
  cases __r : __kayo_fn_elab_item_fuel __k env it <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_item_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (it : KTopItem) :
    KayoProg.eval (__kayo_req_elab_item (ε := ε) env it) (runFuel kayo_elab_item_step __k) =
      match __kayo_fn_elab_item_fuel __k env it with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_item_dispatch]
  cases __kayo_fn_elab_item_fuel __k env it <;> rfl

theorem elab_item_request_run (__k : Nat) (env : VerifyEnv) (it : KTopItem) :
    KayoProg.run (__kayo_req_elab_item (ε := Empty) env it) (runFuel kayo_elab_item_step __k) = __kayo_fn_elab_item_fuel __k env it := by
  unfold KayoProg.run
  rw [elab_item_request_eval]
  cases __kayo_fn_elab_item_fuel __k env it <;> rfl


end KayoSpec
