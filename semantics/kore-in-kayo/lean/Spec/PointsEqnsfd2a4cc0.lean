module
public import Spec.Points

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem joins_variable_zero (f : String) (p : KorePattern) :
    __kayo_fn_joins_variable_fuel 0 f p = .timeout := rfl

theorem joins_variable_raw_succ (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_joins_variable_step (__k + 1) (.call_joins_variable f p) =
      tagOutcome kayo_joins_variableOut.ret_joins_variable (KayoProg.run (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k) kayo_joins_variableOut.ret_joins_variable

theorem joins_variable_succ (__k : Nat) (f : String) (p : KorePattern) :
    __kayo_fn_joins_variable_fuel (__k + 1) f p = KayoProg.run (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k) := by
  unfold __kayo_fn_joins_variable_fuel
  rw [joins_variable_raw_succ]
  cases KayoProg.run (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k) <;> rfl

theorem joins_variable_dispatch (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_joins_variable_step __k (.call_joins_variable f p) = tagOutcome kayo_joins_variableOut.ret_joins_variable (__kayo_fn_joins_variable_fuel __k f p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [joins_variable_raw_succ, joins_variable_succ]

theorem joins_variable_return_tag (__k : Nat) (f : String) (p : KorePattern) (__out : kayo_joins_variableOut)
    (__h : runFuel kayo_joins_variable_step __k (.call_joins_variable f p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_joins_variable __v ∧ __kayo_fn_joins_variable_fuel __k f p = .ok __v := by
  rw [joins_variable_dispatch] at __h
  cases __r : __kayo_fn_joins_variable_fuel __k f p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem joins_variable_request_eval {ε : Type} (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_joins_variable (ε := ε) f p) (runFuel kayo_joins_variable_step __k) =
      match __kayo_fn_joins_variable_fuel __k f p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_joins_variable KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, joins_variable_dispatch]
  cases __kayo_fn_joins_variable_fuel __k f p <;> rfl

theorem joins_variable_request_run (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_joins_variable (ε := Empty) f p) (runFuel kayo_joins_variable_step __k) = __kayo_fn_joins_variable_fuel __k f p := by
  unfold KayoProg.run
  rw [joins_variable_request_eval]
  cases __kayo_fn_joins_variable_fuel __k f p <;> rfl


theorem splits_on_fact_zero (p : KorePattern) :
    __kayo_fn_splits_on_fact_fuel 0 p = .timeout := rfl

theorem splits_on_fact_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_splits_on_fact_step (__k + 1) (.call_splits_on_fact p) =
      tagOutcome kayo_splits_on_factOut.ret_splits_on_fact (KayoProg.run (__kayo_body_splits_on_fact p) (runFuel kayo_splits_on_fact_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_splits_on_fact p) (runFuel kayo_splits_on_fact_step __k) kayo_splits_on_factOut.ret_splits_on_fact

theorem splits_on_fact_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_splits_on_fact_fuel (__k + 1) p = KayoProg.run (__kayo_body_splits_on_fact p) (runFuel kayo_splits_on_fact_step __k) := by
  unfold __kayo_fn_splits_on_fact_fuel
  rw [splits_on_fact_raw_succ]
  cases KayoProg.run (__kayo_body_splits_on_fact p) (runFuel kayo_splits_on_fact_step __k) <;> rfl

theorem splits_on_fact_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_splits_on_fact_step __k (.call_splits_on_fact p) = tagOutcome kayo_splits_on_factOut.ret_splits_on_fact (__kayo_fn_splits_on_fact_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [splits_on_fact_raw_succ, splits_on_fact_succ]

theorem splits_on_fact_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_splits_on_factOut)
    (__h : runFuel kayo_splits_on_fact_step __k (.call_splits_on_fact p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_splits_on_fact __v ∧ __kayo_fn_splits_on_fact_fuel __k p = .ok __v := by
  rw [splits_on_fact_dispatch] at __h
  cases __r : __kayo_fn_splits_on_fact_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem splits_on_fact_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_splits_on_fact (ε := ε) p) (runFuel kayo_splits_on_fact_step __k) =
      match __kayo_fn_splits_on_fact_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_splits_on_fact KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, splits_on_fact_dispatch]
  cases __kayo_fn_splits_on_fact_fuel __k p <;> rfl

theorem splits_on_fact_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_splits_on_fact (ε := Empty) p) (runFuel kayo_splits_on_fact_step __k) = __kayo_fn_splits_on_fact_fuel __k p := by
  unfold KayoProg.run
  rw [splits_on_fact_request_eval]
  cases __kayo_fn_splits_on_fact_fuel __k p <;> rfl


theorem casts_collection_zero (sorts : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_casts_collection_fuel 0 sorts p = .timeout := rfl

theorem casts_collection_raw_succ (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_casts_collection_step (__k + 1) (.call_casts_collection sorts p) =
      tagOutcome kayo_casts_collectionOut.ret_casts_collection (KayoProg.run (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k) kayo_casts_collectionOut.ret_casts_collection

theorem casts_collection_succ (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_casts_collection_fuel (__k + 1) sorts p = KayoProg.run (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k) := by
  unfold __kayo_fn_casts_collection_fuel
  rw [casts_collection_raw_succ]
  cases KayoProg.run (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k) <;> rfl

theorem casts_collection_dispatch (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_casts_collection_step __k (.call_casts_collection sorts p) = tagOutcome kayo_casts_collectionOut.ret_casts_collection (__kayo_fn_casts_collection_fuel __k sorts p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [casts_collection_raw_succ, casts_collection_succ]

theorem casts_collection_return_tag (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) (__out : kayo_casts_collectionOut)
    (__h : runFuel kayo_casts_collection_step __k (.call_casts_collection sorts p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_casts_collection __v ∧ __kayo_fn_casts_collection_fuel __k sorts p = .ok __v := by
  rw [casts_collection_dispatch] at __h
  cases __r : __kayo_fn_casts_collection_fuel __k sorts p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem casts_collection_request_eval {ε : Type} (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_casts_collection (ε := ε) sorts p) (runFuel kayo_casts_collection_step __k) =
      match __kayo_fn_casts_collection_fuel __k sorts p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_casts_collection KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, casts_collection_dispatch]
  cases __kayo_fn_casts_collection_fuel __k sorts p <;> rfl

theorem casts_collection_request_run (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    KayoProg.run (__kayo_req_casts_collection (ε := Empty) sorts p) (runFuel kayo_casts_collection_step __k) = __kayo_fn_casts_collection_fuel __k sorts p := by
  unfold KayoProg.run
  rw [casts_collection_request_eval]
  cases __kayo_fn_casts_collection_fuel __k sorts p <;> rfl


end KayoSpec
