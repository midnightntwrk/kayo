module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem render_list_zero (xs : (List CoreVal)) :
    __kayo_fn_render_list_fuel 0 xs = .timeout := rfl

theorem render_list_raw_succ (__k : Nat) (xs : (List CoreVal)) :
    runFuel kayo_render_list_step (__k + 1) (.call_render_list xs) =
      tagOutcome kayo_render_listOut.ret_render_list (KayoProg.run (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render_list

theorem render_list_succ (__k : Nat) (xs : (List CoreVal)) :
    __kayo_fn_render_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_list_fuel
  rw [render_list_raw_succ]
  cases KayoProg.run (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_list_dispatch (__k : Nat) (xs : (List CoreVal)) :
    runFuel kayo_render_list_step __k (.call_render_list xs) = tagOutcome kayo_render_listOut.ret_render_list (__kayo_fn_render_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_list_raw_succ, render_list_succ]

theorem render_list_return_tag (__k : Nat) (xs : (List CoreVal)) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render_list xs) = .ok __out) :
    ∃ __v : String, __out = .ret_render_list __v ∧ __kayo_fn_render_list_fuel __k xs = .ok __v := by
  rw [render_list_dispatch] at __h
  cases __r : __kayo_fn_render_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_list_request_eval {ε : Type} (__k : Nat) (xs : (List CoreVal)) :
    KayoProg.eval (__kayo_req_render_list (ε := ε) xs) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_list_dispatch]
  cases __kayo_fn_render_list_fuel __k xs <;> rfl

theorem render_list_request_run (__k : Nat) (xs : (List CoreVal)) :
    KayoProg.run (__kayo_req_render_list (ε := Empty) xs) (runFuel kayo_render_list_step __k) = __kayo_fn_render_list_fuel __k xs := by
  unfold KayoProg.run
  rw [render_list_request_eval]
  cases __kayo_fn_render_list_fuel __k xs <;> rfl


theorem render_fields_zero (fs : (KayoMap String CoreVal)) :
    __kayo_fn_render_fields_fuel 0 fs = .timeout := rfl

theorem render_fields_raw_succ (__k : Nat) (fs : (KayoMap String CoreVal)) :
    runFuel kayo_render_list_step (__k + 1) (.call_render_fields fs) =
      tagOutcome kayo_render_listOut.ret_render_fields (KayoProg.run (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render_fields

theorem render_fields_succ (__k : Nat) (fs : (KayoMap String CoreVal)) :
    __kayo_fn_render_fields_fuel (__k + 1) fs = KayoProg.run (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_fields_fuel
  rw [render_fields_raw_succ]
  cases KayoProg.run (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_fields_dispatch (__k : Nat) (fs : (KayoMap String CoreVal)) :
    runFuel kayo_render_list_step __k (.call_render_fields fs) = tagOutcome kayo_render_listOut.ret_render_fields (__kayo_fn_render_fields_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_fields_raw_succ, render_fields_succ]

theorem render_fields_return_tag (__k : Nat) (fs : (KayoMap String CoreVal)) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render_fields fs) = .ok __out) :
    ∃ __v : String, __out = .ret_render_fields __v ∧ __kayo_fn_render_fields_fuel __k fs = .ok __v := by
  rw [render_fields_dispatch] at __h
  cases __r : __kayo_fn_render_fields_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_fields_request_eval {ε : Type} (__k : Nat) (fs : (KayoMap String CoreVal)) :
    KayoProg.eval (__kayo_req_render_fields (ε := ε) fs) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_fields_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_fields_dispatch]
  cases __kayo_fn_render_fields_fuel __k fs <;> rfl

theorem render_fields_request_run (__k : Nat) (fs : (KayoMap String CoreVal)) :
    KayoProg.run (__kayo_req_render_fields (ε := Empty) fs) (runFuel kayo_render_list_step __k) = __kayo_fn_render_fields_fuel __k fs := by
  unfold KayoProg.run
  rw [render_fields_request_eval]
  cases __kayo_fn_render_fields_fuel __k fs <;> rfl


theorem render_zero (v : CoreVal) :
    __kayo_fn_render_fuel 0 v = .timeout := rfl

theorem render_raw_succ (__k : Nat) (v : CoreVal) :
    runFuel kayo_render_list_step (__k + 1) (.call_render v) =
      tagOutcome kayo_render_listOut.ret_render (KayoProg.run (__kayo_body_render v) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render v) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render

theorem render_succ (__k : Nat) (v : CoreVal) :
    __kayo_fn_render_fuel (__k + 1) v = KayoProg.run (__kayo_body_render v) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_fuel
  rw [render_raw_succ]
  cases KayoProg.run (__kayo_body_render v) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_dispatch (__k : Nat) (v : CoreVal) :
    runFuel kayo_render_list_step __k (.call_render v) = tagOutcome kayo_render_listOut.ret_render (__kayo_fn_render_fuel __k v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_raw_succ, render_succ]

theorem render_return_tag (__k : Nat) (v : CoreVal) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render v) = .ok __out) :
    ∃ __v : String, __out = .ret_render __v ∧ __kayo_fn_render_fuel __k v = .ok __v := by
  rw [render_dispatch] at __h
  cases __r : __kayo_fn_render_fuel __k v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_request_eval {ε : Type} (__k : Nat) (v : CoreVal) :
    KayoProg.eval (__kayo_req_render (ε := ε) v) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_fuel __k v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_dispatch]
  cases __kayo_fn_render_fuel __k v <;> rfl

theorem render_request_run (__k : Nat) (v : CoreVal) :
    KayoProg.run (__kayo_req_render (ε := Empty) v) (runFuel kayo_render_list_step __k) = __kayo_fn_render_fuel __k v := by
  unfold KayoProg.run
  rw [render_request_eval]
  cases __kayo_fn_render_fuel __k v <;> rfl


end KayoSpec.IrSpec
