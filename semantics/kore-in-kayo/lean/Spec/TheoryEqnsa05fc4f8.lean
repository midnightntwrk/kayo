module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem unmet_in_zero (heads : (List String)) (p : KorePattern) :
    __kayo_fn_unmet_in_fuel 0 heads p = .timeout := rfl

theorem unmet_in_raw_succ (__k : Nat) (heads : (List String)) (p : KorePattern) :
    runFuel kayo_unmet_in_step (__k + 1) (.call_unmet_in heads p) =
      tagOutcome kayo_unmet_inOut.ret_unmet_in (KayoProg.run (__kayo_body_unmet_in heads p) (runFuel kayo_unmet_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unmet_in heads p) (runFuel kayo_unmet_in_step __k) kayo_unmet_inOut.ret_unmet_in

theorem unmet_in_succ (__k : Nat) (heads : (List String)) (p : KorePattern) :
    __kayo_fn_unmet_in_fuel (__k + 1) heads p = KayoProg.run (__kayo_body_unmet_in heads p) (runFuel kayo_unmet_in_step __k) := by
  unfold __kayo_fn_unmet_in_fuel
  rw [unmet_in_raw_succ]
  cases KayoProg.run (__kayo_body_unmet_in heads p) (runFuel kayo_unmet_in_step __k) <;> rfl

theorem unmet_in_dispatch (__k : Nat) (heads : (List String)) (p : KorePattern) :
    runFuel kayo_unmet_in_step __k (.call_unmet_in heads p) = tagOutcome kayo_unmet_inOut.ret_unmet_in (__kayo_fn_unmet_in_fuel __k heads p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unmet_in_raw_succ, unmet_in_succ]

theorem unmet_in_return_tag (__k : Nat) (heads : (List String)) (p : KorePattern) (__out : kayo_unmet_inOut)
    (__h : runFuel kayo_unmet_in_step __k (.call_unmet_in heads p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_unmet_in __v ∧ __kayo_fn_unmet_in_fuel __k heads p = .ok __v := by
  rw [unmet_in_dispatch] at __h
  cases __r : __kayo_fn_unmet_in_fuel __k heads p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unmet_in_request_eval {ε : Type} (__k : Nat) (heads : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unmet_in (ε := ε) heads p) (runFuel kayo_unmet_in_step __k) =
      match __kayo_fn_unmet_in_fuel __k heads p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unmet_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unmet_in_dispatch]
  cases __kayo_fn_unmet_in_fuel __k heads p <;> rfl

theorem unmet_in_request_run (__k : Nat) (heads : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_unmet_in (ε := Empty) heads p) (runFuel kayo_unmet_in_step __k) = __kayo_fn_unmet_in_fuel __k heads p := by
  unfold KayoProg.run
  rw [unmet_in_request_eval]
  cases __kayo_fn_unmet_in_fuel __k heads p <;> rfl


theorem cover_parts_zero (p : KorePattern) :
    __kayo_fn_cover_parts_fuel 0 p = .timeout := rfl

theorem cover_parts_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_cover_parts_step (__k + 1) (.call_cover_parts p) =
      tagOutcome kayo_cover_partsOut.ret_cover_parts (KayoProg.run (__kayo_body_cover_parts p) (runFuel kayo_cover_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cover_parts p) (runFuel kayo_cover_parts_step __k) kayo_cover_partsOut.ret_cover_parts

theorem cover_parts_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_cover_parts_fuel (__k + 1) p = KayoProg.run (__kayo_body_cover_parts p) (runFuel kayo_cover_parts_step __k) := by
  unfold __kayo_fn_cover_parts_fuel
  rw [cover_parts_raw_succ]
  cases KayoProg.run (__kayo_body_cover_parts p) (runFuel kayo_cover_parts_step __k) <;> rfl

theorem cover_parts_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_cover_parts_step __k (.call_cover_parts p) = tagOutcome kayo_cover_partsOut.ret_cover_parts (__kayo_fn_cover_parts_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cover_parts_raw_succ, cover_parts_succ]

theorem cover_parts_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_cover_partsOut)
    (__h : runFuel kayo_cover_parts_step __k (.call_cover_parts p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_cover_parts __v ∧ __kayo_fn_cover_parts_fuel __k p = .ok __v := by
  rw [cover_parts_dispatch] at __h
  cases __r : __kayo_fn_cover_parts_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cover_parts_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cover_parts (ε := ε) p) (runFuel kayo_cover_parts_step __k) =
      match __kayo_fn_cover_parts_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cover_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cover_parts_dispatch]
  cases __kayo_fn_cover_parts_fuel __k p <;> rfl

theorem cover_parts_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_cover_parts (ε := Empty) p) (runFuel kayo_cover_parts_step __k) = __kayo_fn_cover_parts_fuel __k p := by
  unfold KayoProg.run
  rw [cover_parts_request_eval]
  cases __kayo_fn_cover_parts_fuel __k p <;> rfl


theorem lift_guards_zero (p : KorePattern) :
    __kayo_fn_lift_guards_fuel 0 p = .timeout := rfl

theorem lift_guards_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_lift_guards_step (__k + 1) (.call_lift_guards p) =
      tagOutcome kayo_lift_guardsOut.ret_lift_guards (KayoProg.run (__kayo_body_lift_guards p) (runFuel kayo_lift_guards_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lift_guards p) (runFuel kayo_lift_guards_step __k) kayo_lift_guardsOut.ret_lift_guards

theorem lift_guards_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_lift_guards_fuel (__k + 1) p = KayoProg.run (__kayo_body_lift_guards p) (runFuel kayo_lift_guards_step __k) := by
  unfold __kayo_fn_lift_guards_fuel
  rw [lift_guards_raw_succ]
  cases KayoProg.run (__kayo_body_lift_guards p) (runFuel kayo_lift_guards_step __k) <;> rfl

theorem lift_guards_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_lift_guards_step __k (.call_lift_guards p) = tagOutcome kayo_lift_guardsOut.ret_lift_guards (__kayo_fn_lift_guards_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lift_guards_raw_succ, lift_guards_succ]

theorem lift_guards_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_lift_guardsOut)
    (__h : runFuel kayo_lift_guards_step __k (.call_lift_guards p) = .ok __out) :
    ∃ __v : (KorePattern × (List KorePattern)), __out = .ret_lift_guards __v ∧ __kayo_fn_lift_guards_fuel __k p = .ok __v := by
  rw [lift_guards_dispatch] at __h
  cases __r : __kayo_fn_lift_guards_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lift_guards_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_lift_guards (ε := ε) p) (runFuel kayo_lift_guards_step __k) =
      match __kayo_fn_lift_guards_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lift_guards KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lift_guards_dispatch]
  cases __kayo_fn_lift_guards_fuel __k p <;> rfl

theorem lift_guards_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_lift_guards (ε := Empty) p) (runFuel kayo_lift_guards_step __k) = __kayo_fn_lift_guards_fuel __k p := by
  unfold KayoProg.run
  rw [lift_guards_request_eval]
  cases __kayo_fn_lift_guards_fuel __k p <;> rfl


theorem set_names_zero (p : KorePattern) (acc : (List KoreSetVar)) :
    __kayo_fn_set_names_fuel 0 p acc = .timeout := rfl

theorem set_names_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KoreSetVar)) :
    runFuel kayo_set_names_step (__k + 1) (.call_set_names p acc) =
      tagOutcome kayo_set_namesOut.ret_set_names (KayoProg.run (__kayo_body_set_names p acc) (runFuel kayo_set_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_set_names p acc) (runFuel kayo_set_names_step __k) kayo_set_namesOut.ret_set_names

theorem set_names_succ (__k : Nat) (p : KorePattern) (acc : (List KoreSetVar)) :
    __kayo_fn_set_names_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_set_names p acc) (runFuel kayo_set_names_step __k) := by
  unfold __kayo_fn_set_names_fuel
  rw [set_names_raw_succ]
  cases KayoProg.run (__kayo_body_set_names p acc) (runFuel kayo_set_names_step __k) <;> rfl

theorem set_names_dispatch (__k : Nat) (p : KorePattern) (acc : (List KoreSetVar)) :
    runFuel kayo_set_names_step __k (.call_set_names p acc) = tagOutcome kayo_set_namesOut.ret_set_names (__kayo_fn_set_names_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [set_names_raw_succ, set_names_succ]

theorem set_names_return_tag (__k : Nat) (p : KorePattern) (acc : (List KoreSetVar)) (__out : kayo_set_namesOut)
    (__h : runFuel kayo_set_names_step __k (.call_set_names p acc) = .ok __out) :
    ∃ __v : (List KoreSetVar), __out = .ret_set_names __v ∧ __kayo_fn_set_names_fuel __k p acc = .ok __v := by
  rw [set_names_dispatch] at __h
  cases __r : __kayo_fn_set_names_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem set_names_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KoreSetVar)) :
    KayoProg.eval (__kayo_req_set_names (ε := ε) p acc) (runFuel kayo_set_names_step __k) =
      match __kayo_fn_set_names_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_set_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, set_names_dispatch]
  cases __kayo_fn_set_names_fuel __k p acc <;> rfl

theorem set_names_request_run (__k : Nat) (p : KorePattern) (acc : (List KoreSetVar)) :
    KayoProg.run (__kayo_req_set_names (ε := Empty) p acc) (runFuel kayo_set_names_step __k) = __kayo_fn_set_names_fuel __k p acc := by
  unfold KayoProg.run
  rw [set_names_request_eval]
  cases __kayo_fn_set_names_fuel __k p acc <;> rfl


theorem param_used_zero (params : (List String)) (p : KorePattern) :
    __kayo_fn_param_used_fuel 0 params p = .timeout := rfl

theorem param_used_raw_succ (__k : Nat) (params : (List String)) (p : KorePattern) :
    runFuel kayo_param_used_step (__k + 1) (.call_param_used params p) =
      tagOutcome kayo_param_usedOut.ret_param_used (KayoProg.run (__kayo_body_param_used params p) (runFuel kayo_param_used_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_param_used params p) (runFuel kayo_param_used_step __k) kayo_param_usedOut.ret_param_used

theorem param_used_succ (__k : Nat) (params : (List String)) (p : KorePattern) :
    __kayo_fn_param_used_fuel (__k + 1) params p = KayoProg.run (__kayo_body_param_used params p) (runFuel kayo_param_used_step __k) := by
  unfold __kayo_fn_param_used_fuel
  rw [param_used_raw_succ]
  cases KayoProg.run (__kayo_body_param_used params p) (runFuel kayo_param_used_step __k) <;> rfl

theorem param_used_dispatch (__k : Nat) (params : (List String)) (p : KorePattern) :
    runFuel kayo_param_used_step __k (.call_param_used params p) = tagOutcome kayo_param_usedOut.ret_param_used (__kayo_fn_param_used_fuel __k params p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [param_used_raw_succ, param_used_succ]

theorem param_used_return_tag (__k : Nat) (params : (List String)) (p : KorePattern) (__out : kayo_param_usedOut)
    (__h : runFuel kayo_param_used_step __k (.call_param_used params p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_param_used __v ∧ __kayo_fn_param_used_fuel __k params p = .ok __v := by
  rw [param_used_dispatch] at __h
  cases __r : __kayo_fn_param_used_fuel __k params p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem param_used_request_eval {ε : Type} (__k : Nat) (params : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_param_used (ε := ε) params p) (runFuel kayo_param_used_step __k) =
      match __kayo_fn_param_used_fuel __k params p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_param_used KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, param_used_dispatch]
  cases __kayo_fn_param_used_fuel __k params p <;> rfl

theorem param_used_request_run (__k : Nat) (params : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_param_used (ε := Empty) params p) (runFuel kayo_param_used_step __k) = __kayo_fn_param_used_fuel __k params p := by
  unfold KayoProg.run
  rw [param_used_request_eval]
  cases __kayo_fn_param_used_fuel __k params p <;> rfl


end KayoSpec
