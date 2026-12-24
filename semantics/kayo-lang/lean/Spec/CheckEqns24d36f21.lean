module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_field_pats_names_set_zero (fs : (List KFieldPat)) (acc : (KayoSet String)) :
    __kayo_fn_bind_field_pats_names_set_fuel 0 fs acc = .timeout := rfl

theorem bind_field_pats_names_set_raw_succ (__k : Nat) (fs : (List KFieldPat)) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step (__k + 1) (.call_bind_field_pats_names_set fs acc) =
      tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_field_pats_names_set (KayoProg.run (__kayo_body_bind_field_pats_names_set fs acc) (runFuel kayo_bind_field_pats_names_set_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_field_pats_names_set fs acc) (runFuel kayo_bind_field_pats_names_set_step __k) kayo_bind_field_pats_names_setOut.ret_bind_field_pats_names_set

theorem bind_field_pats_names_set_succ (__k : Nat) (fs : (List KFieldPat)) (acc : (KayoSet String)) :
    __kayo_fn_bind_field_pats_names_set_fuel (__k + 1) fs acc = KayoProg.run (__kayo_body_bind_field_pats_names_set fs acc) (runFuel kayo_bind_field_pats_names_set_step __k) := by
  unfold __kayo_fn_bind_field_pats_names_set_fuel
  rw [bind_field_pats_names_set_raw_succ]
  cases KayoProg.run (__kayo_body_bind_field_pats_names_set fs acc) (runFuel kayo_bind_field_pats_names_set_step __k) <;> rfl

theorem bind_field_pats_names_set_dispatch (__k : Nat) (fs : (List KFieldPat)) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_field_pats_names_set fs acc) = tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_field_pats_names_set (__kayo_fn_bind_field_pats_names_set_fuel __k fs acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_field_pats_names_set_raw_succ, bind_field_pats_names_set_succ]

theorem bind_field_pats_names_set_return_tag (__k : Nat) (fs : (List KFieldPat)) (acc : (KayoSet String)) (__out : kayo_bind_field_pats_names_setOut)
    (__h : runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_field_pats_names_set fs acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_bind_field_pats_names_set __v ∧ __kayo_fn_bind_field_pats_names_set_fuel __k fs acc = .ok __v := by
  rw [bind_field_pats_names_set_dispatch] at __h
  cases __r : __kayo_fn_bind_field_pats_names_set_fuel __k fs acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_field_pats_names_set_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_bind_field_pats_names_set (ε := ε) fs acc) (runFuel kayo_bind_field_pats_names_set_step __k) =
      match __kayo_fn_bind_field_pats_names_set_fuel __k fs acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_field_pats_names_set KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_field_pats_names_set_dispatch]
  cases __kayo_fn_bind_field_pats_names_set_fuel __k fs acc <;> rfl

theorem bind_field_pats_names_set_request_run (__k : Nat) (fs : (List KFieldPat)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_bind_field_pats_names_set (ε := Empty) fs acc) (runFuel kayo_bind_field_pats_names_set_step __k) = __kayo_fn_bind_field_pats_names_set_fuel __k fs acc := by
  unfold KayoProg.run
  rw [bind_field_pats_names_set_request_eval]
  cases __kayo_fn_bind_field_pats_names_set_fuel __k fs acc <;> rfl


theorem bind_list_pat_elems_names_set_zero (es : (List KListPatElem)) (acc : (KayoSet String)) :
    __kayo_fn_bind_list_pat_elems_names_set_fuel 0 es acc = .timeout := rfl

theorem bind_list_pat_elems_names_set_raw_succ (__k : Nat) (es : (List KListPatElem)) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step (__k + 1) (.call_bind_list_pat_elems_names_set es acc) =
      tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_list_pat_elems_names_set (KayoProg.run (__kayo_body_bind_list_pat_elems_names_set es acc) (runFuel kayo_bind_field_pats_names_set_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_list_pat_elems_names_set es acc) (runFuel kayo_bind_field_pats_names_set_step __k) kayo_bind_field_pats_names_setOut.ret_bind_list_pat_elems_names_set

theorem bind_list_pat_elems_names_set_succ (__k : Nat) (es : (List KListPatElem)) (acc : (KayoSet String)) :
    __kayo_fn_bind_list_pat_elems_names_set_fuel (__k + 1) es acc = KayoProg.run (__kayo_body_bind_list_pat_elems_names_set es acc) (runFuel kayo_bind_field_pats_names_set_step __k) := by
  unfold __kayo_fn_bind_list_pat_elems_names_set_fuel
  rw [bind_list_pat_elems_names_set_raw_succ]
  cases KayoProg.run (__kayo_body_bind_list_pat_elems_names_set es acc) (runFuel kayo_bind_field_pats_names_set_step __k) <;> rfl

theorem bind_list_pat_elems_names_set_dispatch (__k : Nat) (es : (List KListPatElem)) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_list_pat_elems_names_set es acc) = tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_list_pat_elems_names_set (__kayo_fn_bind_list_pat_elems_names_set_fuel __k es acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_list_pat_elems_names_set_raw_succ, bind_list_pat_elems_names_set_succ]

theorem bind_list_pat_elems_names_set_return_tag (__k : Nat) (es : (List KListPatElem)) (acc : (KayoSet String)) (__out : kayo_bind_field_pats_names_setOut)
    (__h : runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_list_pat_elems_names_set es acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_bind_list_pat_elems_names_set __v ∧ __kayo_fn_bind_list_pat_elems_names_set_fuel __k es acc = .ok __v := by
  rw [bind_list_pat_elems_names_set_dispatch] at __h
  cases __r : __kayo_fn_bind_list_pat_elems_names_set_fuel __k es acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_list_pat_elems_names_set_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_bind_list_pat_elems_names_set (ε := ε) es acc) (runFuel kayo_bind_field_pats_names_set_step __k) =
      match __kayo_fn_bind_list_pat_elems_names_set_fuel __k es acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_list_pat_elems_names_set KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_list_pat_elems_names_set_dispatch]
  cases __kayo_fn_bind_list_pat_elems_names_set_fuel __k es acc <;> rfl

theorem bind_list_pat_elems_names_set_request_run (__k : Nat) (es : (List KListPatElem)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_bind_list_pat_elems_names_set (ε := Empty) es acc) (runFuel kayo_bind_field_pats_names_set_step __k) = __kayo_fn_bind_list_pat_elems_names_set_fuel __k es acc := by
  unfold KayoProg.run
  rw [bind_list_pat_elems_names_set_request_eval]
  cases __kayo_fn_bind_list_pat_elems_names_set_fuel __k es acc <;> rfl


theorem bind_pat_names_set_zero (p : KPat) (acc : (KayoSet String)) :
    __kayo_fn_bind_pat_names_set_fuel 0 p acc = .timeout := rfl

theorem bind_pat_names_set_raw_succ (__k : Nat) (p : KPat) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step (__k + 1) (.call_bind_pat_names_set p acc) =
      tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_pat_names_set (KayoProg.run (__kayo_body_bind_pat_names_set p acc) (runFuel kayo_bind_field_pats_names_set_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_pat_names_set p acc) (runFuel kayo_bind_field_pats_names_set_step __k) kayo_bind_field_pats_names_setOut.ret_bind_pat_names_set

theorem bind_pat_names_set_succ (__k : Nat) (p : KPat) (acc : (KayoSet String)) :
    __kayo_fn_bind_pat_names_set_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_bind_pat_names_set p acc) (runFuel kayo_bind_field_pats_names_set_step __k) := by
  unfold __kayo_fn_bind_pat_names_set_fuel
  rw [bind_pat_names_set_raw_succ]
  cases KayoProg.run (__kayo_body_bind_pat_names_set p acc) (runFuel kayo_bind_field_pats_names_set_step __k) <;> rfl

theorem bind_pat_names_set_dispatch (__k : Nat) (p : KPat) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_pat_names_set p acc) = tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_pat_names_set (__kayo_fn_bind_pat_names_set_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_pat_names_set_raw_succ, bind_pat_names_set_succ]

theorem bind_pat_names_set_return_tag (__k : Nat) (p : KPat) (acc : (KayoSet String)) (__out : kayo_bind_field_pats_names_setOut)
    (__h : runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_pat_names_set p acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_bind_pat_names_set __v ∧ __kayo_fn_bind_pat_names_set_fuel __k p acc = .ok __v := by
  rw [bind_pat_names_set_dispatch] at __h
  cases __r : __kayo_fn_bind_pat_names_set_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_pat_names_set_request_eval {ε : Type} (__k : Nat) (p : KPat) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_bind_pat_names_set (ε := ε) p acc) (runFuel kayo_bind_field_pats_names_set_step __k) =
      match __kayo_fn_bind_pat_names_set_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_pat_names_set KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_pat_names_set_dispatch]
  cases __kayo_fn_bind_pat_names_set_fuel __k p acc <;> rfl

theorem bind_pat_names_set_request_run (__k : Nat) (p : KPat) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_bind_pat_names_set (ε := Empty) p acc) (runFuel kayo_bind_field_pats_names_set_step __k) = __kayo_fn_bind_pat_names_set_fuel __k p acc := by
  unfold KayoProg.run
  rw [bind_pat_names_set_request_eval]
  cases __kayo_fn_bind_pat_names_set_fuel __k p acc <;> rfl


theorem bind_pats_names_set_zero (ps : (List KPat)) (acc : (KayoSet String)) :
    __kayo_fn_bind_pats_names_set_fuel 0 ps acc = .timeout := rfl

theorem bind_pats_names_set_raw_succ (__k : Nat) (ps : (List KPat)) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step (__k + 1) (.call_bind_pats_names_set ps acc) =
      tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_pats_names_set (KayoProg.run (__kayo_body_bind_pats_names_set ps acc) (runFuel kayo_bind_field_pats_names_set_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_pats_names_set ps acc) (runFuel kayo_bind_field_pats_names_set_step __k) kayo_bind_field_pats_names_setOut.ret_bind_pats_names_set

theorem bind_pats_names_set_succ (__k : Nat) (ps : (List KPat)) (acc : (KayoSet String)) :
    __kayo_fn_bind_pats_names_set_fuel (__k + 1) ps acc = KayoProg.run (__kayo_body_bind_pats_names_set ps acc) (runFuel kayo_bind_field_pats_names_set_step __k) := by
  unfold __kayo_fn_bind_pats_names_set_fuel
  rw [bind_pats_names_set_raw_succ]
  cases KayoProg.run (__kayo_body_bind_pats_names_set ps acc) (runFuel kayo_bind_field_pats_names_set_step __k) <;> rfl

theorem bind_pats_names_set_dispatch (__k : Nat) (ps : (List KPat)) (acc : (KayoSet String)) :
    runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_pats_names_set ps acc) = tagOutcome kayo_bind_field_pats_names_setOut.ret_bind_pats_names_set (__kayo_fn_bind_pats_names_set_fuel __k ps acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_pats_names_set_raw_succ, bind_pats_names_set_succ]

theorem bind_pats_names_set_return_tag (__k : Nat) (ps : (List KPat)) (acc : (KayoSet String)) (__out : kayo_bind_field_pats_names_setOut)
    (__h : runFuel kayo_bind_field_pats_names_set_step __k (.call_bind_pats_names_set ps acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_bind_pats_names_set __v ∧ __kayo_fn_bind_pats_names_set_fuel __k ps acc = .ok __v := by
  rw [bind_pats_names_set_dispatch] at __h
  cases __r : __kayo_fn_bind_pats_names_set_fuel __k ps acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_pats_names_set_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_bind_pats_names_set (ε := ε) ps acc) (runFuel kayo_bind_field_pats_names_set_step __k) =
      match __kayo_fn_bind_pats_names_set_fuel __k ps acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_pats_names_set KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_pats_names_set_dispatch]
  cases __kayo_fn_bind_pats_names_set_fuel __k ps acc <;> rfl

theorem bind_pats_names_set_request_run (__k : Nat) (ps : (List KPat)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_bind_pats_names_set (ε := Empty) ps acc) (runFuel kayo_bind_field_pats_names_set_step __k) = __kayo_fn_bind_pats_names_set_fuel __k ps acc := by
  unfold KayoProg.run
  rw [bind_pats_names_set_request_eval]
  cases __kayo_fn_bind_pats_names_set_fuel __k ps acc <;> rfl


theorem least_nats_zero (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_fuel 0 ps args = .timeout := rfl

theorem least_nats_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_step (__k + 1) (.call_least_nats ps args) =
      tagOutcome kayo_least_natsOut.ret_least_nats (KayoProg.run (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k) kayo_least_natsOut.ret_least_nats

theorem least_nats_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_fuel (__k + 1) ps args = KayoProg.run (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k) := by
  unfold __kayo_fn_least_nats_fuel
  rw [least_nats_raw_succ]
  cases KayoProg.run (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k) <;> rfl

theorem least_nats_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_step __k (.call_least_nats ps args) = tagOutcome kayo_least_natsOut.ret_least_nats (__kayo_fn_least_nats_fuel __k ps args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [least_nats_raw_succ, least_nats_succ]

theorem least_nats_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (__out : kayo_least_natsOut)
    (__h : runFuel kayo_least_nats_step __k (.call_least_nats ps args) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_least_nats __v ∧ __kayo_fn_least_nats_fuel __k ps args = .ok __v := by
  rw [least_nats_dispatch] at __h
  cases __r : __kayo_fn_least_nats_fuel __k ps args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem least_nats_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.eval (__kayo_req_least_nats (ε := ε) ps args) (runFuel kayo_least_nats_step __k) =
      match __kayo_fn_least_nats_fuel __k ps args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_least_nats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, least_nats_dispatch]
  cases __kayo_fn_least_nats_fuel __k ps args <;> rfl

theorem least_nats_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.run (__kayo_req_least_nats (ε := Empty) ps args) (runFuel kayo_least_nats_step __k) = __kayo_fn_least_nats_fuel __k ps args := by
  unfold KayoProg.run
  rw [least_nats_request_eval]
  cases __kayo_fn_least_nats_fuel __k ps args <;> rfl


end KayoSpec
