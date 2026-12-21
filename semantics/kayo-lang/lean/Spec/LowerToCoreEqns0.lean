module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem pair_ty_zero (xs : (List String)) :
    __kayo_fn_pair_ty_fuel 0 xs = .timeout := rfl

theorem pair_ty_raw_succ (__k : Nat) (xs : (List String)) :
    runFuel kayo_pair_ty_step (__k + 1) (.call_pair_ty xs) =
      tagOutcome kayo_pair_tyOut.ret_pair_ty (KayoProg.run (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k) kayo_pair_tyOut.ret_pair_ty

theorem pair_ty_succ (__k : Nat) (xs : (List String)) :
    __kayo_fn_pair_ty_fuel (__k + 1) xs = KayoProg.run (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k) := by
  unfold __kayo_fn_pair_ty_fuel
  rw [pair_ty_raw_succ]
  cases KayoProg.run (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k) <;> rfl

theorem pair_ty_dispatch (__k : Nat) (xs : (List String)) :
    runFuel kayo_pair_ty_step __k (.call_pair_ty xs) = tagOutcome kayo_pair_tyOut.ret_pair_ty (__kayo_fn_pair_ty_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pair_ty_raw_succ, pair_ty_succ]

theorem pair_ty_return_tag (__k : Nat) (xs : (List String)) (__out : kayo_pair_tyOut)
    (__h : runFuel kayo_pair_ty_step __k (.call_pair_ty xs) = .ok __out) :
    ∃ __v : String, __out = .ret_pair_ty __v ∧ __kayo_fn_pair_ty_fuel __k xs = .ok __v := by
  rw [pair_ty_dispatch] at __h
  cases __r : __kayo_fn_pair_ty_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pair_ty_request_eval {ε : Type} (__k : Nat) (xs : (List String)) :
    KayoProg.eval (__kayo_req_pair_ty (ε := ε) xs) (runFuel kayo_pair_ty_step __k) =
      match __kayo_fn_pair_ty_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pair_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pair_ty_dispatch]
  cases __kayo_fn_pair_ty_fuel __k xs <;> rfl

theorem pair_ty_request_run (__k : Nat) (xs : (List String)) :
    KayoProg.run (__kayo_req_pair_ty (ε := Empty) xs) (runFuel kayo_pair_ty_step __k) = __kayo_fn_pair_ty_fuel __k xs := by
  unfold KayoProg.run
  rw [pair_ty_request_eval]
  cases __kayo_fn_pair_ty_fuel __k xs <;> rfl


theorem expr_ty_zero (t : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_expr_ty_fuel 0 t ctx = .timeout := rfl

theorem expr_ty_raw_succ (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_expr_ty_step (__k + 1) (.call_expr_ty t ctx) =
      tagOutcome kayo_expr_tyOut.ret_expr_ty (KayoProg.run (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k) kayo_expr_tyOut.ret_expr_ty

theorem expr_ty_succ (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_expr_ty_fuel (__k + 1) t ctx = KayoProg.run (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k) := by
  unfold __kayo_fn_expr_ty_fuel
  rw [expr_ty_raw_succ]
  cases KayoProg.run (__kayo_body_expr_ty t ctx) (runFuel kayo_expr_ty_step __k) <;> rfl

theorem expr_ty_dispatch (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_expr_ty_step __k (.call_expr_ty t ctx) = tagOutcome kayo_expr_tyOut.ret_expr_ty (__kayo_fn_expr_ty_fuel __k t ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_ty_raw_succ, expr_ty_succ]

theorem expr_ty_return_tag (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) (__out : kayo_expr_tyOut)
    (__h : runFuel kayo_expr_ty_step __k (.call_expr_ty t ctx) = .ok __out) :
    ∃ __v : String, __out = .ret_expr_ty __v ∧ __kayo_fn_expr_ty_fuel __k t ctx = .ok __v := by
  rw [expr_ty_dispatch] at __h
  cases __r : __kayo_fn_expr_ty_fuel __k t ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_ty_request_eval {ε : Type} (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_expr_ty (ε := ε) t ctx) (runFuel kayo_expr_ty_step __k) =
      match __kayo_fn_expr_ty_fuel __k t ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_ty_dispatch]
  cases __kayo_fn_expr_ty_fuel __k t ctx <;> rfl

theorem expr_ty_request_run (__k : Nat) (t : (Option KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_expr_ty (ε := Empty) t ctx) (runFuel kayo_expr_ty_step __k) = __kayo_fn_expr_ty_fuel __k t ctx := by
  unfold KayoProg.run
  rw [expr_ty_request_eval]
  cases __kayo_fn_expr_ty_fuel __k t ctx <;> rfl


theorem sig_ty_zero (t : KType) :
    __kayo_fn_sig_ty_fuel 0 t = .timeout := rfl

theorem sig_ty_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_sig_ty_step (__k + 1) (.call_sig_ty t) =
      tagOutcome kayo_sig_tyOut.ret_sig_ty (KayoProg.run (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k) kayo_sig_tyOut.ret_sig_ty

theorem sig_ty_succ (__k : Nat) (t : KType) :
    __kayo_fn_sig_ty_fuel (__k + 1) t = KayoProg.run (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k) := by
  unfold __kayo_fn_sig_ty_fuel
  rw [sig_ty_raw_succ]
  cases KayoProg.run (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k) <;> rfl

theorem sig_ty_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_sig_ty_step __k (.call_sig_ty t) = tagOutcome kayo_sig_tyOut.ret_sig_ty (__kayo_fn_sig_ty_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sig_ty_raw_succ, sig_ty_succ]

theorem sig_ty_return_tag (__k : Nat) (t : KType) (__out : kayo_sig_tyOut)
    (__h : runFuel kayo_sig_ty_step __k (.call_sig_ty t) = .ok __out) :
    ∃ __v : String, __out = .ret_sig_ty __v ∧ __kayo_fn_sig_ty_fuel __k t = .ok __v := by
  rw [sig_ty_dispatch] at __h
  cases __r : __kayo_fn_sig_ty_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sig_ty_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_sig_ty (ε := ε) t) (runFuel kayo_sig_ty_step __k) =
      match __kayo_fn_sig_ty_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sig_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sig_ty_dispatch]
  cases __kayo_fn_sig_ty_fuel __k t <;> rfl

theorem sig_ty_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_sig_ty (ε := Empty) t) (runFuel kayo_sig_ty_step __k) = __kayo_fn_sig_ty_fuel __k t := by
  unfold KayoProg.run
  rw [sig_ty_request_eval]
  cases __kayo_fn_sig_ty_fuel __k t <;> rfl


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
