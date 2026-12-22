module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem field_decl_sigs_zero (fs : (List KFieldDecl)) :
    __kayo_fn_field_decl_sigs_fuel 0 fs = .timeout := rfl

theorem field_decl_sigs_raw_succ (__k : Nat) (fs : (List KFieldDecl)) :
    runFuel kayo_field_decl_sigs_step (__k + 1) (.call_field_decl_sigs fs) =
      tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (KayoProg.run (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k) kayo_field_decl_sigsOut.ret_field_decl_sigs

theorem field_decl_sigs_succ (__k : Nat) (fs : (List KFieldDecl)) :
    __kayo_fn_field_decl_sigs_fuel (__k + 1) fs = KayoProg.run (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k) := by
  unfold __kayo_fn_field_decl_sigs_fuel
  rw [field_decl_sigs_raw_succ]
  cases KayoProg.run (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k) <;> rfl

theorem field_decl_sigs_dispatch (__k : Nat) (fs : (List KFieldDecl)) :
    runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs) = tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (__kayo_fn_field_decl_sigs_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [field_decl_sigs_raw_succ, field_decl_sigs_succ]

theorem field_decl_sigs_return_tag (__k : Nat) (fs : (List KFieldDecl)) (__out : kayo_field_decl_sigsOut)
    (__h : runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs) = .ok __out) :
    ∃ __v : (List String), __out = .ret_field_decl_sigs __v ∧ __kayo_fn_field_decl_sigs_fuel __k fs = .ok __v := by
  rw [field_decl_sigs_dispatch] at __h
  cases __r : __kayo_fn_field_decl_sigs_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem field_decl_sigs_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) :
    KayoProg.eval (__kayo_req_field_decl_sigs (ε := ε) fs) (runFuel kayo_field_decl_sigs_step __k) =
      match __kayo_fn_field_decl_sigs_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_field_decl_sigs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, field_decl_sigs_dispatch]
  cases __kayo_fn_field_decl_sigs_fuel __k fs <;> rfl

theorem field_decl_sigs_request_run (__k : Nat) (fs : (List KFieldDecl)) :
    KayoProg.run (__kayo_req_field_decl_sigs (ε := Empty) fs) (runFuel kayo_field_decl_sigs_step __k) = __kayo_fn_field_decl_sigs_fuel __k fs := by
  unfold KayoProg.run
  rw [field_decl_sigs_request_eval]
  cases __kayo_fn_field_decl_sigs_fuel __k fs <;> rfl


end KayoSpec
