module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem occurs_zero (n : String) (t : KType) :
    __kayo_fn_occurs_fuel 0 n t = .timeout := rfl

theorem occurs_raw_succ (__k : Nat) (n : String) (t : KType) :
    runFuel kayo_occurs_step (__k + 1) (.call_occurs n t) =
      tagOutcome kayo_occursOut.ret_occurs (KayoProg.run (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k) kayo_occursOut.ret_occurs

theorem occurs_succ (__k : Nat) (n : String) (t : KType) :
    __kayo_fn_occurs_fuel (__k + 1) n t = KayoProg.run (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k) := by
  unfold __kayo_fn_occurs_fuel
  rw [occurs_raw_succ]
  cases KayoProg.run (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k) <;> rfl

theorem occurs_dispatch (__k : Nat) (n : String) (t : KType) :
    runFuel kayo_occurs_step __k (.call_occurs n t) = tagOutcome kayo_occursOut.ret_occurs (__kayo_fn_occurs_fuel __k n t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [occurs_raw_succ, occurs_succ]

theorem occurs_return_tag (__k : Nat) (n : String) (t : KType) (__out : kayo_occursOut)
    (__h : runFuel kayo_occurs_step __k (.call_occurs n t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_occurs __v ∧ __kayo_fn_occurs_fuel __k n t = .ok __v := by
  rw [occurs_dispatch] at __h
  cases __r : __kayo_fn_occurs_fuel __k n t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem occurs_request_eval {ε : Type} (__k : Nat) (n : String) (t : KType) :
    KayoProg.eval (__kayo_req_occurs (ε := ε) n t) (runFuel kayo_occurs_step __k) =
      match __kayo_fn_occurs_fuel __k n t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_occurs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, occurs_dispatch]
  cases __kayo_fn_occurs_fuel __k n t <;> rfl

theorem occurs_request_run (__k : Nat) (n : String) (t : KType) :
    KayoProg.run (__kayo_req_occurs (ε := Empty) n t) (runFuel kayo_occurs_step __k) = __kayo_fn_occurs_fuel __k n t := by
  unfold KayoProg.run
  rw [occurs_request_eval]
  cases __kayo_fn_occurs_fuel __k n t <;> rfl


end KayoSpec
