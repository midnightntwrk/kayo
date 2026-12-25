module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem elab_entries_zero (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) :
    __kayo_fn_elab_entries_fuel 0 env init xs decls s = .timeout := rfl

theorem elab_entries_raw_succ (__k : Nat) (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) :
    runFuel kayo_elab_entries_step (__k + 1) (.call_elab_entries env init xs decls s) =
      tagOutcome kayo_elab_entriesOut.ret_elab_entries (KayoProg.run (__kayo_body_elab_entries env init xs decls s) (runFuel kayo_elab_entries_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_entries env init xs decls s) (runFuel kayo_elab_entries_step __k) kayo_elab_entriesOut.ret_elab_entries

theorem elab_entries_succ (__k : Nat) (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) :
    __kayo_fn_elab_entries_fuel (__k + 1) env init xs decls s = KayoProg.run (__kayo_body_elab_entries env init xs decls s) (runFuel kayo_elab_entries_step __k) := by
  unfold __kayo_fn_elab_entries_fuel
  rw [elab_entries_raw_succ]
  cases KayoProg.run (__kayo_body_elab_entries env init xs decls s) (runFuel kayo_elab_entries_step __k) <;> rfl

theorem elab_entries_dispatch (__k : Nat) (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) :
    runFuel kayo_elab_entries_step __k (.call_elab_entries env init xs decls s) = tagOutcome kayo_elab_entriesOut.ret_elab_entries (__kayo_fn_elab_entries_fuel __k env init xs decls s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_entries_raw_succ, elab_entries_succ]

theorem elab_entries_return_tag (__k : Nat) (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) (__out : kayo_elab_entriesOut)
    (__h : runFuel kayo_elab_entries_step __k (.call_elab_entries env init xs decls s) = .ok __out) :
    ∃ __v : (Except String ((List KTapeOrInit) × Elab)), __out = .ret_elab_entries __v ∧ __kayo_fn_elab_entries_fuel __k env init xs decls s = .ok __v := by
  rw [elab_entries_dispatch] at __h
  cases __r : __kayo_fn_elab_entries_fuel __k env init xs decls s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_entries_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_entries (ε := ε) env init xs decls s) (runFuel kayo_elab_entries_step __k) =
      match __kayo_fn_elab_entries_fuel __k env init xs decls s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_entries_dispatch]
  cases __kayo_fn_elab_entries_fuel __k env init xs decls s <;> rfl

theorem elab_entries_request_run (__k : Nat) (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_entries (ε := Empty) env init xs decls s) (runFuel kayo_elab_entries_step __k) = __kayo_fn_elab_entries_fuel __k env init xs decls s := by
  unfold KayoProg.run
  rw [elab_entries_request_eval]
  cases __kayo_fn_elab_entries_fuel __k env init xs decls s <;> rfl


theorem elab_diffs_zero (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) :
    __kayo_fn_elab_diffs_fuel 0 env ds decls s = .timeout := rfl

theorem elab_diffs_raw_succ (__k : Nat) (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) :
    runFuel kayo_elab_diffs_step (__k + 1) (.call_elab_diffs env ds decls s) =
      tagOutcome kayo_elab_diffsOut.ret_elab_diffs (KayoProg.run (__kayo_body_elab_diffs env ds decls s) (runFuel kayo_elab_diffs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_diffs env ds decls s) (runFuel kayo_elab_diffs_step __k) kayo_elab_diffsOut.ret_elab_diffs

theorem elab_diffs_succ (__k : Nat) (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) :
    __kayo_fn_elab_diffs_fuel (__k + 1) env ds decls s = KayoProg.run (__kayo_body_elab_diffs env ds decls s) (runFuel kayo_elab_diffs_step __k) := by
  unfold __kayo_fn_elab_diffs_fuel
  rw [elab_diffs_raw_succ]
  cases KayoProg.run (__kayo_body_elab_diffs env ds decls s) (runFuel kayo_elab_diffs_step __k) <;> rfl

theorem elab_diffs_dispatch (__k : Nat) (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) :
    runFuel kayo_elab_diffs_step __k (.call_elab_diffs env ds decls s) = tagOutcome kayo_elab_diffsOut.ret_elab_diffs (__kayo_fn_elab_diffs_fuel __k env ds decls s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_diffs_raw_succ, elab_diffs_succ]

theorem elab_diffs_return_tag (__k : Nat) (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) (__out : kayo_elab_diffsOut)
    (__h : runFuel kayo_elab_diffs_step __k (.call_elab_diffs env ds decls s) = .ok __out) :
    ∃ __v : (Except String ((List KTapeDiff) × Elab)), __out = .ret_elab_diffs __v ∧ __kayo_fn_elab_diffs_fuel __k env ds decls s = .ok __v := by
  rw [elab_diffs_dispatch] at __h
  cases __r : __kayo_fn_elab_diffs_fuel __k env ds decls s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_diffs_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_diffs (ε := ε) env ds decls s) (runFuel kayo_elab_diffs_step __k) =
      match __kayo_fn_elab_diffs_fuel __k env ds decls s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_diffs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_diffs_dispatch]
  cases __kayo_fn_elab_diffs_fuel __k env ds decls s <;> rfl

theorem elab_diffs_request_run (__k : Nat) (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_diffs (ε := Empty) env ds decls s) (runFuel kayo_elab_diffs_step __k) = __kayo_fn_elab_diffs_fuel __k env ds decls s := by
  unfold KayoProg.run
  rw [elab_diffs_request_eval]
  cases __kayo_fn_elab_diffs_fuel __k env ds decls s <;> rfl


end KayoSpec
