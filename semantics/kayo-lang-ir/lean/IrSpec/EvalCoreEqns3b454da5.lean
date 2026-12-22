module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem render_list_zero (ds : (List DataDecl)) (xs : (List CoreVal)) :
    __kayo_fn_render_list_fuel 0 ds xs = .timeout := rfl

theorem render_list_raw_succ (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) :
    runFuel kayo_render_list_step (__k + 1) (.call_render_list ds xs) =
      tagOutcome kayo_render_listOut.ret_render_list (KayoProg.run (__kayo_body_render_list ds xs) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_list ds xs) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render_list

theorem render_list_succ (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) :
    __kayo_fn_render_list_fuel (__k + 1) ds xs = KayoProg.run (__kayo_body_render_list ds xs) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_list_fuel
  rw [render_list_raw_succ]
  cases KayoProg.run (__kayo_body_render_list ds xs) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_list_dispatch (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) :
    runFuel kayo_render_list_step __k (.call_render_list ds xs) = tagOutcome kayo_render_listOut.ret_render_list (__kayo_fn_render_list_fuel __k ds xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_list_raw_succ, render_list_succ]

theorem render_list_return_tag (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render_list ds xs) = .ok __out) :
    ∃ __v : String, __out = .ret_render_list __v ∧ __kayo_fn_render_list_fuel __k ds xs = .ok __v := by
  rw [render_list_dispatch] at __h
  cases __r : __kayo_fn_render_list_fuel __k ds xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_list_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) :
    KayoProg.eval (__kayo_req_render_list (ε := ε) ds xs) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_list_fuel __k ds xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_list_dispatch]
  cases __kayo_fn_render_list_fuel __k ds xs <;> rfl

theorem render_list_request_run (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) :
    KayoProg.run (__kayo_req_render_list (ε := Empty) ds xs) (runFuel kayo_render_list_step __k) = __kayo_fn_render_list_fuel __k ds xs := by
  unfold KayoProg.run
  rw [render_list_request_eval]
  cases __kayo_fn_render_list_fuel __k ds xs <;> rfl


theorem render_fields_zero (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) :
    __kayo_fn_render_fields_fuel 0 ds fs = .timeout := rfl

theorem render_fields_raw_succ (__k : Nat) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) :
    runFuel kayo_render_list_step (__k + 1) (.call_render_fields ds fs) =
      tagOutcome kayo_render_listOut.ret_render_fields (KayoProg.run (__kayo_body_render_fields ds fs) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_fields ds fs) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render_fields

theorem render_fields_succ (__k : Nat) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) :
    __kayo_fn_render_fields_fuel (__k + 1) ds fs = KayoProg.run (__kayo_body_render_fields ds fs) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_fields_fuel
  rw [render_fields_raw_succ]
  cases KayoProg.run (__kayo_body_render_fields ds fs) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_fields_dispatch (__k : Nat) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) :
    runFuel kayo_render_list_step __k (.call_render_fields ds fs) = tagOutcome kayo_render_listOut.ret_render_fields (__kayo_fn_render_fields_fuel __k ds fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_fields_raw_succ, render_fields_succ]

theorem render_fields_return_tag (__k : Nat) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render_fields ds fs) = .ok __out) :
    ∃ __v : String, __out = .ret_render_fields __v ∧ __kayo_fn_render_fields_fuel __k ds fs = .ok __v := by
  rw [render_fields_dispatch] at __h
  cases __r : __kayo_fn_render_fields_fuel __k ds fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_fields_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) :
    KayoProg.eval (__kayo_req_render_fields (ε := ε) ds fs) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_fields_fuel __k ds fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_fields_dispatch]
  cases __kayo_fn_render_fields_fuel __k ds fs <;> rfl

theorem render_fields_request_run (__k : Nat) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) :
    KayoProg.run (__kayo_req_render_fields (ε := Empty) ds fs) (runFuel kayo_render_list_step __k) = __kayo_fn_render_fields_fuel __k ds fs := by
  unfold KayoProg.run
  rw [render_fields_request_eval]
  cases __kayo_fn_render_fields_fuel __k ds fs <;> rfl


theorem render_zero (ds : (List DataDecl)) (v : CoreVal) :
    __kayo_fn_render_fuel 0 ds v = .timeout := rfl

theorem render_raw_succ (__k : Nat) (ds : (List DataDecl)) (v : CoreVal) :
    runFuel kayo_render_list_step (__k + 1) (.call_render ds v) =
      tagOutcome kayo_render_listOut.ret_render (KayoProg.run (__kayo_body_render ds v) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render ds v) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render

theorem render_succ (__k : Nat) (ds : (List DataDecl)) (v : CoreVal) :
    __kayo_fn_render_fuel (__k + 1) ds v = KayoProg.run (__kayo_body_render ds v) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_fuel
  rw [render_raw_succ]
  cases KayoProg.run (__kayo_body_render ds v) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_dispatch (__k : Nat) (ds : (List DataDecl)) (v : CoreVal) :
    runFuel kayo_render_list_step __k (.call_render ds v) = tagOutcome kayo_render_listOut.ret_render (__kayo_fn_render_fuel __k ds v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_raw_succ, render_succ]

theorem render_return_tag (__k : Nat) (ds : (List DataDecl)) (v : CoreVal) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render ds v) = .ok __out) :
    ∃ __v : String, __out = .ret_render __v ∧ __kayo_fn_render_fuel __k ds v = .ok __v := by
  rw [render_dispatch] at __h
  cases __r : __kayo_fn_render_fuel __k ds v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (v : CoreVal) :
    KayoProg.eval (__kayo_req_render (ε := ε) ds v) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_fuel __k ds v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_dispatch]
  cases __kayo_fn_render_fuel __k ds v <;> rfl

theorem render_request_run (__k : Nat) (ds : (List DataDecl)) (v : CoreVal) :
    KayoProg.run (__kayo_req_render (ε := Empty) ds v) (runFuel kayo_render_list_step __k) = __kayo_fn_render_fuel __k ds v := by
  unfold KayoProg.run
  rw [render_request_eval]
  cases __kayo_fn_render_fuel __k ds v <;> rfl


end KayoSpec.IrSpec
