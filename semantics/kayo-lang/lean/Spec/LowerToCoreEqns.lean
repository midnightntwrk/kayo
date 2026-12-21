module
public import Spec.LowerToCore
public import Spec.CheckEqns
public import Spec.HelpersEqns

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


theorem lower_pat_wrap_zero (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) :
    __kayo_fn_lower_pat_wrap_fuel 0 tag items inner ps = .timeout := rfl

theorem lower_pat_wrap_raw_succ (__k : Nat) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step (__k + 1) (.call_lower_pat_wrap tag items inner ps) =
      tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_wrap (KayoProg.run (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_pat_wrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_pat_wrap_step __k) kayo_lower_pat_wrapOut.ret_lower_pat_wrap

theorem lower_pat_wrap_succ (__k : Nat) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) :
    __kayo_fn_lower_pat_wrap_fuel (__k + 1) tag items inner ps = KayoProg.run (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_pat_wrap_step __k) := by
  unfold __kayo_fn_lower_pat_wrap_fuel
  rw [lower_pat_wrap_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_pat_wrap_step __k) <;> rfl

theorem lower_pat_wrap_dispatch (__k : Nat) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_wrap tag items inner ps) = tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_wrap (__kayo_fn_lower_pat_wrap_fuel __k tag items inner ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_wrap_raw_succ, lower_pat_wrap_succ]

theorem lower_pat_wrap_return_tag (__k : Nat) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) (__out : kayo_lower_pat_wrapOut)
    (__h : runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_wrap tag items inner ps) = .ok __out) :
    ∃ __v : (Except String (String × PatScope)), __out = .ret_lower_pat_wrap __v ∧ __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps = .ok __v := by
  rw [lower_pat_wrap_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_wrap_request_eval {ε : Type} (__k : Nat) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_wrap (ε := ε) tag items inner ps) (runFuel kayo_lower_pat_wrap_step __k) =
      match __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_wrap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_wrap_dispatch]
  cases __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps <;> rfl

theorem lower_pat_wrap_request_run (__k : Nat) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_wrap (ε := Empty) tag items inner ps) (runFuel kayo_lower_pat_wrap_step __k) = __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps := by
  unfold KayoProg.run
  rw [lower_pat_wrap_request_eval]
  cases __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps <;> rfl


theorem lower_pat_tuple_zero (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_tuple_fuel 0 items tys ps = .timeout := rfl

theorem lower_pat_tuple_raw_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step (__k + 1) (.call_lower_pat_tuple items tys ps) =
      tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_tuple (KayoProg.run (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_pat_wrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_pat_wrap_step __k) kayo_lower_pat_wrapOut.ret_lower_pat_tuple

theorem lower_pat_tuple_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_tuple_fuel (__k + 1) items tys ps = KayoProg.run (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_pat_wrap_step __k) := by
  unfold __kayo_fn_lower_pat_tuple_fuel
  rw [lower_pat_tuple_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_pat_wrap_step __k) <;> rfl

theorem lower_pat_tuple_dispatch (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_tuple items tys ps) = tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_tuple (__kayo_fn_lower_pat_tuple_fuel __k items tys ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_tuple_raw_succ, lower_pat_tuple_succ]

theorem lower_pat_tuple_return_tag (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (__out : kayo_lower_pat_wrapOut)
    (__h : runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_tuple items tys ps) = .ok __out) :
    ∃ __v : (Except String (String × PatScope)), __out = .ret_lower_pat_tuple __v ∧ __kayo_fn_lower_pat_tuple_fuel __k items tys ps = .ok __v := by
  rw [lower_pat_tuple_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_tuple_fuel __k items tys ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_tuple_request_eval {ε : Type} (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_tuple (ε := ε) items tys ps) (runFuel kayo_lower_pat_wrap_step __k) =
      match __kayo_fn_lower_pat_tuple_fuel __k items tys ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_tuple KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_tuple_dispatch]
  cases __kayo_fn_lower_pat_tuple_fuel __k items tys ps <;> rfl

theorem lower_pat_tuple_request_run (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_tuple (ε := Empty) items tys ps) (runFuel kayo_lower_pat_wrap_step __k) = __kayo_fn_lower_pat_tuple_fuel __k items tys ps := by
  unfold KayoProg.run
  rw [lower_pat_tuple_request_eval]
  cases __kayo_fn_lower_pat_tuple_fuel __k items tys ps <;> rfl


theorem lower_pat_seq_zero (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) :
    __kayo_fn_lower_pat_seq_fuel 0 items tys ps acc = .timeout := rfl

theorem lower_pat_seq_raw_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) :
    runFuel kayo_lower_pat_wrap_step (__k + 1) (.call_lower_pat_seq items tys ps acc) =
      tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_seq (KayoProg.run (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_pat_wrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_pat_wrap_step __k) kayo_lower_pat_wrapOut.ret_lower_pat_seq

theorem lower_pat_seq_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) :
    __kayo_fn_lower_pat_seq_fuel (__k + 1) items tys ps acc = KayoProg.run (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_pat_wrap_step __k) := by
  unfold __kayo_fn_lower_pat_seq_fuel
  rw [lower_pat_seq_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_pat_wrap_step __k) <;> rfl

theorem lower_pat_seq_dispatch (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) :
    runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_seq items tys ps acc) = tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_seq (__kayo_fn_lower_pat_seq_fuel __k items tys ps acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_seq_raw_succ, lower_pat_seq_succ]

theorem lower_pat_seq_return_tag (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) (__out : kayo_lower_pat_wrapOut)
    (__h : runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_seq items tys ps acc) = .ok __out) :
    ∃ __v : (Except String ((List String) × PatScope)), __out = .ret_lower_pat_seq __v ∧ __kayo_fn_lower_pat_seq_fuel __k items tys ps acc = .ok __v := by
  rw [lower_pat_seq_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_seq_fuel __k items tys ps acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_seq_request_eval {ε : Type} (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) :
    KayoProg.eval (__kayo_req_lower_pat_seq (ε := ε) items tys ps acc) (runFuel kayo_lower_pat_wrap_step __k) =
      match __kayo_fn_lower_pat_seq_fuel __k items tys ps acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_seq_dispatch]
  cases __kayo_fn_lower_pat_seq_fuel __k items tys ps acc <;> rfl

theorem lower_pat_seq_request_run (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) :
    KayoProg.run (__kayo_req_lower_pat_seq (ε := Empty) items tys ps acc) (runFuel kayo_lower_pat_wrap_step __k) = __kayo_fn_lower_pat_seq_fuel __k items tys ps acc := by
  unfold KayoProg.run
  rw [lower_pat_seq_request_eval]
  cases __kayo_fn_lower_pat_seq_fuel __k items tys ps acc <;> rfl


theorem lower_pat_list_zero (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_list_fuel 0 elems elem whole ps = .timeout := rfl

theorem lower_pat_list_raw_succ (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step (__k + 1) (.call_lower_pat_list elems elem whole ps) =
      tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_list (KayoProg.run (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_pat_wrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_pat_wrap_step __k) kayo_lower_pat_wrapOut.ret_lower_pat_list

theorem lower_pat_list_succ (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_list_fuel (__k + 1) elems elem whole ps = KayoProg.run (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_pat_wrap_step __k) := by
  unfold __kayo_fn_lower_pat_list_fuel
  rw [lower_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_pat_wrap_step __k) <;> rfl

theorem lower_pat_list_dispatch (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_list elems elem whole ps) = tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_list (__kayo_fn_lower_pat_list_fuel __k elems elem whole ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_list_raw_succ, lower_pat_list_succ]

theorem lower_pat_list_return_tag (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) (__out : kayo_lower_pat_wrapOut)
    (__h : runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_list elems elem whole ps) = .ok __out) :
    ∃ __v : (Except String (String × PatScope)), __out = .ret_lower_pat_list __v ∧ __kayo_fn_lower_pat_list_fuel __k elems elem whole ps = .ok __v := by
  rw [lower_pat_list_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_list_fuel __k elems elem whole ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_list_request_eval {ε : Type} (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_list (ε := ε) elems elem whole ps) (runFuel kayo_lower_pat_wrap_step __k) =
      match __kayo_fn_lower_pat_list_fuel __k elems elem whole ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_list_dispatch]
  cases __kayo_fn_lower_pat_list_fuel __k elems elem whole ps <;> rfl

theorem lower_pat_list_request_run (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_list (ε := Empty) elems elem whole ps) (runFuel kayo_lower_pat_wrap_step __k) = __kayo_fn_lower_pat_list_fuel __k elems elem whole ps := by
  unfold KayoProg.run
  rw [lower_pat_list_request_eval]
  cases __kayo_fn_lower_pat_list_fuel __k elems elem whole ps <;> rfl


theorem lower_field_pat_seq_zero (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) :
    __kayo_fn_lower_field_pat_seq_fuel 0 fs decls ps acc = .timeout := rfl

theorem lower_field_pat_seq_raw_succ (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) :
    runFuel kayo_lower_pat_wrap_step (__k + 1) (.call_lower_field_pat_seq fs decls ps acc) =
      tagOutcome kayo_lower_pat_wrapOut.ret_lower_field_pat_seq (KayoProg.run (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_pat_wrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_pat_wrap_step __k) kayo_lower_pat_wrapOut.ret_lower_field_pat_seq

theorem lower_field_pat_seq_succ (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) :
    __kayo_fn_lower_field_pat_seq_fuel (__k + 1) fs decls ps acc = KayoProg.run (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_pat_wrap_step __k) := by
  unfold __kayo_fn_lower_field_pat_seq_fuel
  rw [lower_field_pat_seq_raw_succ]
  cases KayoProg.run (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_pat_wrap_step __k) <;> rfl

theorem lower_field_pat_seq_dispatch (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) :
    runFuel kayo_lower_pat_wrap_step __k (.call_lower_field_pat_seq fs decls ps acc) = tagOutcome kayo_lower_pat_wrapOut.ret_lower_field_pat_seq (__kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_field_pat_seq_raw_succ, lower_field_pat_seq_succ]

theorem lower_field_pat_seq_return_tag (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) (__out : kayo_lower_pat_wrapOut)
    (__h : runFuel kayo_lower_pat_wrap_step __k (.call_lower_field_pat_seq fs decls ps acc) = .ok __out) :
    ∃ __v : (Except String ((List String) × PatScope)), __out = .ret_lower_field_pat_seq __v ∧ __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc = .ok __v := by
  rw [lower_field_pat_seq_dispatch] at __h
  cases __r : __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_field_pat_seq_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) :
    KayoProg.eval (__kayo_req_lower_field_pat_seq (ε := ε) fs decls ps acc) (runFuel kayo_lower_pat_wrap_step __k) =
      match __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_field_pat_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_field_pat_seq_dispatch]
  cases __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc <;> rfl

theorem lower_field_pat_seq_request_run (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) :
    KayoProg.run (__kayo_req_lower_field_pat_seq (ε := Empty) fs decls ps acc) (runFuel kayo_lower_pat_wrap_step __k) = __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc := by
  unfold KayoProg.run
  rw [lower_field_pat_seq_request_eval]
  cases __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc <;> rfl


theorem lower_field_pats_zero (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    __kayo_fn_lower_field_pats_fuel 0 fps decls ps = .timeout := rfl

theorem lower_field_pats_raw_succ (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step (__k + 1) (.call_lower_field_pats fps decls ps) =
      tagOutcome kayo_lower_pat_wrapOut.ret_lower_field_pats (KayoProg.run (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_pat_wrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_pat_wrap_step __k) kayo_lower_pat_wrapOut.ret_lower_field_pats

theorem lower_field_pats_succ (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    __kayo_fn_lower_field_pats_fuel (__k + 1) fps decls ps = KayoProg.run (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_pat_wrap_step __k) := by
  unfold __kayo_fn_lower_field_pats_fuel
  rw [lower_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_pat_wrap_step __k) <;> rfl

theorem lower_field_pats_dispatch (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step __k (.call_lower_field_pats fps decls ps) = tagOutcome kayo_lower_pat_wrapOut.ret_lower_field_pats (__kayo_fn_lower_field_pats_fuel __k fps decls ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_field_pats_raw_succ, lower_field_pats_succ]

theorem lower_field_pats_return_tag (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) (__out : kayo_lower_pat_wrapOut)
    (__h : runFuel kayo_lower_pat_wrap_step __k (.call_lower_field_pats fps decls ps) = .ok __out) :
    ∃ __v : (Except String ((List String) × PatScope)), __out = .ret_lower_field_pats __v ∧ __kayo_fn_lower_field_pats_fuel __k fps decls ps = .ok __v := by
  rw [lower_field_pats_dispatch] at __h
  cases __r : __kayo_fn_lower_field_pats_fuel __k fps decls ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_field_pats_request_eval {ε : Type} (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_field_pats (ε := ε) fps decls ps) (runFuel kayo_lower_pat_wrap_step __k) =
      match __kayo_fn_lower_field_pats_fuel __k fps decls ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_field_pats_dispatch]
  cases __kayo_fn_lower_field_pats_fuel __k fps decls ps <;> rfl

theorem lower_field_pats_request_run (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_field_pats (ε := Empty) fps decls ps) (runFuel kayo_lower_pat_wrap_step __k) = __kayo_fn_lower_field_pats_fuel __k fps decls ps := by
  unfold KayoProg.run
  rw [lower_field_pats_request_eval]
  cases __kayo_fn_lower_field_pats_fuel __k fps decls ps <;> rfl


theorem lower_pat_in_zero (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_in_fuel 0 p hint ps = .timeout := rfl

theorem lower_pat_in_raw_succ (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step (__k + 1) (.call_lower_pat_in p hint ps) =
      tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_in (KayoProg.run (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_pat_wrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_pat_wrap_step __k) kayo_lower_pat_wrapOut.ret_lower_pat_in

theorem lower_pat_in_succ (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_in_fuel (__k + 1) p hint ps = KayoProg.run (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_pat_wrap_step __k) := by
  unfold __kayo_fn_lower_pat_in_fuel
  rw [lower_pat_in_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_pat_wrap_step __k) <;> rfl

theorem lower_pat_in_dispatch (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_in p hint ps) = tagOutcome kayo_lower_pat_wrapOut.ret_lower_pat_in (__kayo_fn_lower_pat_in_fuel __k p hint ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_in_raw_succ, lower_pat_in_succ]

theorem lower_pat_in_return_tag (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) (__out : kayo_lower_pat_wrapOut)
    (__h : runFuel kayo_lower_pat_wrap_step __k (.call_lower_pat_in p hint ps) = .ok __out) :
    ∃ __v : (Except String (String × PatScope)), __out = .ret_lower_pat_in __v ∧ __kayo_fn_lower_pat_in_fuel __k p hint ps = .ok __v := by
  rw [lower_pat_in_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_in_fuel __k p hint ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_in_request_eval {ε : Type} (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_in (ε := ε) p hint ps) (runFuel kayo_lower_pat_wrap_step __k) =
      match __kayo_fn_lower_pat_in_fuel __k p hint ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_in_dispatch]
  cases __kayo_fn_lower_pat_in_fuel __k p hint ps <;> rfl

theorem lower_pat_in_request_run (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_in (ε := Empty) p hint ps) (runFuel kayo_lower_pat_wrap_step __k) = __kayo_fn_lower_pat_in_fuel __k p hint ps := by
  unfold KayoProg.run
  rw [lower_pat_in_request_eval]
  cases __kayo_fn_lower_pat_in_fuel __k p hint ps <;> rfl


theorem lower_pattern_zero (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel 0 p ty ctx = .timeout := rfl

theorem lower_pattern_raw_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step (__k + 1) (.call_lower_pattern p ty ctx) =
      tagOutcome kayo_lower_patternOut.ret_lower_pattern (KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) kayo_lower_patternOut.ret_lower_pattern

theorem lower_pattern_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel (__k + 1) p ty ctx = KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) := by
  unfold __kayo_fn_lower_pattern_fuel
  rw [lower_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) <;> rfl

theorem lower_pattern_dispatch (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = tagOutcome kayo_lower_patternOut.ret_lower_pattern (__kayo_fn_lower_pattern_fuel __k p ty ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pattern_raw_succ, lower_pattern_succ]

theorem lower_pattern_return_tag (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) (__out : kayo_lower_patternOut)
    (__h : runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = .ok __out) :
    ∃ __v : (Except String (String × LowerCtx)), __out = .ret_lower_pattern __v ∧ __kayo_fn_lower_pattern_fuel __k p ty ctx = .ok __v := by
  rw [lower_pattern_dispatch] at __h
  cases __r : __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_pattern (ε := ε) p ty ctx) (runFuel kayo_lower_pattern_step __k) =
      match __kayo_fn_lower_pattern_fuel __k p ty ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pattern_dispatch]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl

theorem lower_pattern_request_run (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_pattern (ε := Empty) p ty ctx) (runFuel kayo_lower_pattern_step __k) = __kayo_fn_lower_pattern_fuel __k p ty ctx := by
  unfold KayoProg.run
  rw [lower_pattern_request_eval]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl


theorem ones_zero (k : Int) (s : String) :
    __kayo_fn_ones_fuel 0 k s = .timeout := rfl

theorem ones_raw_succ (__k : Nat) (k : Int) (s : String) :
    runFuel kayo_ones_step (__k + 1) (.call_ones k s) =
      tagOutcome kayo_onesOut.ret_ones (KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ones k s) (runFuel kayo_ones_step __k) kayo_onesOut.ret_ones

theorem ones_succ (__k : Nat) (k : Int) (s : String) :
    __kayo_fn_ones_fuel (__k + 1) k s = KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k) := by
  unfold __kayo_fn_ones_fuel
  rw [ones_raw_succ]
  cases KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k) <;> rfl

theorem ones_dispatch (__k : Nat) (k : Int) (s : String) :
    runFuel kayo_ones_step __k (.call_ones k s) = tagOutcome kayo_onesOut.ret_ones (__kayo_fn_ones_fuel __k k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ones_raw_succ, ones_succ]

theorem ones_return_tag (__k : Nat) (k : Int) (s : String) (__out : kayo_onesOut)
    (__h : runFuel kayo_ones_step __k (.call_ones k s) = .ok __out) :
    ∃ __v : String, __out = .ret_ones __v ∧ __kayo_fn_ones_fuel __k k s = .ok __v := by
  rw [ones_dispatch] at __h
  cases __r : __kayo_fn_ones_fuel __k k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ones_request_eval {ε : Type} (__k : Nat) (k : Int) (s : String) :
    KayoProg.eval (__kayo_req_ones (ε := ε) k s) (runFuel kayo_ones_step __k) =
      match __kayo_fn_ones_fuel __k k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ones KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ones_dispatch]
  cases __kayo_fn_ones_fuel __k k s <;> rfl

theorem ones_request_run (__k : Nat) (k : Int) (s : String) :
    KayoProg.run (__kayo_req_ones (ε := Empty) k s) (runFuel kayo_ones_step __k) = __kayo_fn_ones_fuel __k k s := by
  unfold KayoProg.run
  rw [ones_request_eval]
  cases __kayo_fn_ones_fuel __k k s <;> rfl


theorem lower_tuple_expr_zero (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_tuple_expr_fuel 0 xs tys ctx = .timeout := rfl

theorem lower_tuple_expr_raw_succ (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_tuple_expr xs tys ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_tuple_expr (KayoProg.run (__kayo_body_lower_tuple_expr xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_tuple_expr xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_tuple_expr

theorem lower_tuple_expr_succ (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_tuple_expr_fuel (__k + 1) xs tys ctx = KayoProg.run (__kayo_body_lower_tuple_expr xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_tuple_expr_fuel
  rw [lower_tuple_expr_raw_succ]
  cases KayoProg.run (__kayo_body_lower_tuple_expr xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_tuple_expr_dispatch (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_tuple_expr xs tys ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_tuple_expr (__kayo_fn_lower_tuple_expr_fuel __k xs tys ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_tuple_expr_raw_succ, lower_tuple_expr_succ]

theorem lower_tuple_expr_return_tag (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_tuple_expr xs tys ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_tuple_expr __v ∧ __kayo_fn_lower_tuple_expr_fuel __k xs tys ctx = .ok __v := by
  rw [lower_tuple_expr_dispatch] at __h
  cases __r : __kayo_fn_lower_tuple_expr_fuel __k xs tys ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_tuple_expr_request_eval {ε : Type} (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_tuple_expr (ε := ε) xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_tuple_expr_fuel __k xs tys ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_tuple_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_tuple_expr_dispatch]
  cases __kayo_fn_lower_tuple_expr_fuel __k xs tys ctx <;> rfl

theorem lower_tuple_expr_request_run (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_tuple_expr (ε := Empty) xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_tuple_expr_fuel __k xs tys ctx := by
  unfold KayoProg.run
  rw [lower_tuple_expr_request_eval]
  cases __kayo_fn_lower_tuple_expr_fuel __k xs tys ctx <;> rfl


theorem lower_try_zero (inner : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_try_fuel 0 inner ctx = .timeout := rfl

theorem lower_try_raw_succ (__k : Nat) (inner : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_try inner ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_try (KayoProg.run (__kayo_body_lower_try inner ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_try inner ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_try

theorem lower_try_succ (__k : Nat) (inner : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_try_fuel (__k + 1) inner ctx = KayoProg.run (__kayo_body_lower_try inner ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_try_fuel
  rw [lower_try_raw_succ]
  cases KayoProg.run (__kayo_body_lower_try inner ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_try_dispatch (__k : Nat) (inner : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_try inner ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_try (__kayo_fn_lower_try_fuel __k inner ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_try_raw_succ, lower_try_succ]

theorem lower_try_return_tag (__k : Nat) (inner : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_try inner ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_try __v ∧ __kayo_fn_lower_try_fuel __k inner ctx = .ok __v := by
  rw [lower_try_dispatch] at __h
  cases __r : __kayo_fn_lower_try_fuel __k inner ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_try_request_eval {ε : Type} (__k : Nat) (inner : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_try (ε := ε) inner ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_try_fuel __k inner ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_try KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_try_dispatch]
  cases __kayo_fn_lower_try_fuel __k inner ctx <;> rfl

theorem lower_try_request_run (__k : Nat) (inner : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_try (ε := Empty) inner ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_try_fuel __k inner ctx := by
  unfold KayoProg.run
  rw [lower_try_request_eval]
  cases __kayo_fn_lower_try_fuel __k inner ctx <;> rfl


theorem lower_quant_zero (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_quant_fuel 0 universal v xs body ctx = .timeout := rfl

theorem lower_quant_raw_succ (__k : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_quant universal v xs body ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_quant (KayoProg.run (__kayo_body_lower_quant universal v xs body ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_quant universal v xs body ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_quant

theorem lower_quant_succ (__k : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_quant_fuel (__k + 1) universal v xs body ctx = KayoProg.run (__kayo_body_lower_quant universal v xs body ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_quant_fuel
  rw [lower_quant_raw_succ]
  cases KayoProg.run (__kayo_body_lower_quant universal v xs body ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_quant_dispatch (__k : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_quant universal v xs body ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_quant (__kayo_fn_lower_quant_fuel __k universal v xs body ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_quant_raw_succ, lower_quant_succ]

theorem lower_quant_return_tag (__k : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_quant universal v xs body ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_quant __v ∧ __kayo_fn_lower_quant_fuel __k universal v xs body ctx = .ok __v := by
  rw [lower_quant_dispatch] at __h
  cases __r : __kayo_fn_lower_quant_fuel __k universal v xs body ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_quant_request_eval {ε : Type} (__k : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_quant (ε := ε) universal v xs body ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_quant_fuel __k universal v xs body ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_quant KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_quant_dispatch]
  cases __kayo_fn_lower_quant_fuel __k universal v xs body ctx <;> rfl

theorem lower_quant_request_run (__k : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_quant (ε := Empty) universal v xs body ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_quant_fuel __k universal v xs body ctx := by
  unfold KayoProg.run
  rw [lower_quant_request_eval]
  cases __kayo_fn_lower_quant_fuel __k universal v xs body ctx <;> rfl


theorem lower_wrap_zero (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) :
    __kayo_fn_lower_wrap_fuel 0 tag args inner ctx = .timeout := rfl

theorem lower_wrap_raw_succ (__k : Nat) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_wrap tag args inner ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_wrap (KayoProg.run (__kayo_body_lower_wrap tag args inner ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_wrap tag args inner ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_wrap

theorem lower_wrap_succ (__k : Nat) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) :
    __kayo_fn_lower_wrap_fuel (__k + 1) tag args inner ctx = KayoProg.run (__kayo_body_lower_wrap tag args inner ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_wrap_fuel
  rw [lower_wrap_raw_succ]
  cases KayoProg.run (__kayo_body_lower_wrap tag args inner ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_wrap_dispatch (__k : Nat) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_wrap tag args inner ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_wrap (__kayo_fn_lower_wrap_fuel __k tag args inner ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_wrap_raw_succ, lower_wrap_succ]

theorem lower_wrap_return_tag (__k : Nat) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_wrap tag args inner ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_wrap __v ∧ __kayo_fn_lower_wrap_fuel __k tag args inner ctx = .ok __v := by
  rw [lower_wrap_dispatch] at __h
  cases __r : __kayo_fn_lower_wrap_fuel __k tag args inner ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_wrap_request_eval {ε : Type} (__k : Nat) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_wrap (ε := ε) tag args inner ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_wrap_fuel __k tag args inner ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_wrap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_wrap_dispatch]
  cases __kayo_fn_lower_wrap_fuel __k tag args inner ctx <;> rfl

theorem lower_wrap_request_run (__k : Nat) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_wrap (ε := Empty) tag args inner ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_wrap_fuel __k tag args inner ctx := by
  unfold KayoProg.run
  rw [lower_wrap_request_eval]
  cases __kayo_fn_lower_wrap_fuel __k tag args inner ctx <;> rfl


theorem lower_fold_zero (args : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_fold_fuel 0 args ctx = .timeout := rfl

theorem lower_fold_raw_succ (__k : Nat) (args : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_fold args ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_fold (KayoProg.run (__kayo_body_lower_fold args ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fold args ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_fold

theorem lower_fold_succ (__k : Nat) (args : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_fold_fuel (__k + 1) args ctx = KayoProg.run (__kayo_body_lower_fold args ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_fold_fuel
  rw [lower_fold_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fold args ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_fold_dispatch (__k : Nat) (args : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_fold args ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_fold (__kayo_fn_lower_fold_fuel __k args ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fold_raw_succ, lower_fold_succ]

theorem lower_fold_return_tag (__k : Nat) (args : (List KExpr)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_fold args ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_fold __v ∧ __kayo_fn_lower_fold_fuel __k args ctx = .ok __v := by
  rw [lower_fold_dispatch] at __h
  cases __r : __kayo_fn_lower_fold_fuel __k args ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fold_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fold (ε := ε) args ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_fold_fuel __k args ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fold_dispatch]
  cases __kayo_fn_lower_fold_fuel __k args ctx <;> rfl

theorem lower_fold_request_run (__k : Nat) (args : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fold (ε := Empty) args ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_fold_fuel __k args ctx := by
  unfold KayoProg.run
  rw [lower_fold_request_eval]
  cases __kayo_fn_lower_fold_fuel __k args ctx <;> rfl


theorem lower_qual_call_zero (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_qual_call_fuel 0 ns op args ctx = .timeout := rfl

theorem lower_qual_call_raw_succ (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_qual_call ns op args ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_qual_call (KayoProg.run (__kayo_body_lower_qual_call ns op args ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_qual_call ns op args ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_qual_call

theorem lower_qual_call_succ (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_qual_call_fuel (__k + 1) ns op args ctx = KayoProg.run (__kayo_body_lower_qual_call ns op args ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_qual_call_fuel
  rw [lower_qual_call_raw_succ]
  cases KayoProg.run (__kayo_body_lower_qual_call ns op args ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_qual_call_dispatch (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_qual_call ns op args ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_qual_call (__kayo_fn_lower_qual_call_fuel __k ns op args ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_qual_call_raw_succ, lower_qual_call_succ]

theorem lower_qual_call_return_tag (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_qual_call ns op args ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_qual_call __v ∧ __kayo_fn_lower_qual_call_fuel __k ns op args ctx = .ok __v := by
  rw [lower_qual_call_dispatch] at __h
  cases __r : __kayo_fn_lower_qual_call_fuel __k ns op args ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_qual_call_request_eval {ε : Type} (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_qual_call (ε := ε) ns op args ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_qual_call_fuel __k ns op args ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_qual_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_qual_call_dispatch]
  cases __kayo_fn_lower_qual_call_fuel __k ns op args ctx <;> rfl

theorem lower_qual_call_request_run (__k : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_qual_call (ε := Empty) ns op args ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_qual_call_fuel __k ns op args ctx := by
  unfold KayoProg.run
  rw [lower_qual_call_request_eval]
  cases __kayo_fn_lower_qual_call_fuel __k ns op args ctx <;> rfl


theorem lower_where_zero (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) :
    __kayo_fn_lower_where_fuel 0 b body fall t ctx = .timeout := rfl

theorem lower_where_raw_succ (__k : Nat) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_where b body fall t ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_where (KayoProg.run (__kayo_body_lower_where b body fall t ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_where b body fall t ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_where

theorem lower_where_succ (__k : Nat) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) :
    __kayo_fn_lower_where_fuel (__k + 1) b body fall t ctx = KayoProg.run (__kayo_body_lower_where b body fall t ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_where_fuel
  rw [lower_where_raw_succ]
  cases KayoProg.run (__kayo_body_lower_where b body fall t ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_where_dispatch (__k : Nat) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_where b body fall t ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_where (__kayo_fn_lower_where_fuel __k b body fall t ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_where_raw_succ, lower_where_succ]

theorem lower_where_return_tag (__k : Nat) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_where b body fall t ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_where __v ∧ __kayo_fn_lower_where_fuel __k b body fall t ctx = .ok __v := by
  rw [lower_where_dispatch] at __h
  cases __r : __kayo_fn_lower_where_fuel __k b body fall t ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_where_request_eval {ε : Type} (__k : Nat) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_where (ε := ε) b body fall t ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_where_fuel __k b body fall t ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_where KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_where_dispatch]
  cases __kayo_fn_lower_where_fuel __k b body fall t ctx <;> rfl

theorem lower_where_request_run (__k : Nat) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_where (ε := Empty) b body fall t ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_where_fuel __k b body fall t ctx := by
  unfold KayoProg.run
  rw [lower_where_request_eval]
  cases __kayo_fn_lower_where_fuel __k b body fall t ctx <;> rfl


theorem lower_guarded_zero (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) :
    __kayo_fn_lower_guarded_fuel 0 arms sref sty t ctx = .timeout := rfl

theorem lower_guarded_raw_succ (__k : Nat) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_guarded arms sref sty t ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_guarded (KayoProg.run (__kayo_body_lower_guarded arms sref sty t ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_guarded arms sref sty t ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_guarded

theorem lower_guarded_succ (__k : Nat) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) :
    __kayo_fn_lower_guarded_fuel (__k + 1) arms sref sty t ctx = KayoProg.run (__kayo_body_lower_guarded arms sref sty t ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_guarded_fuel
  rw [lower_guarded_raw_succ]
  cases KayoProg.run (__kayo_body_lower_guarded arms sref sty t ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_guarded_dispatch (__k : Nat) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_guarded arms sref sty t ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_guarded (__kayo_fn_lower_guarded_fuel __k arms sref sty t ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_guarded_raw_succ, lower_guarded_succ]

theorem lower_guarded_return_tag (__k : Nat) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_guarded arms sref sty t ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_guarded __v ∧ __kayo_fn_lower_guarded_fuel __k arms sref sty t ctx = .ok __v := by
  rw [lower_guarded_dispatch] at __h
  cases __r : __kayo_fn_lower_guarded_fuel __k arms sref sty t ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_guarded_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_guarded (ε := ε) arms sref sty t ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_guarded_fuel __k arms sref sty t ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_guarded KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_guarded_dispatch]
  cases __kayo_fn_lower_guarded_fuel __k arms sref sty t ctx <;> rfl

theorem lower_guarded_request_run (__k : Nat) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_guarded (ε := Empty) arms sref sty t ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_guarded_fuel __k arms sref sty t ctx := by
  unfold KayoProg.run
  rw [lower_guarded_request_eval]
  cases __kayo_fn_lower_guarded_fuel __k arms sref sty t ctx <;> rfl


theorem lower_arms_zero (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_arms_fuel 0 arms sty ctx = .timeout := rfl

theorem lower_arms_raw_succ (__k : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_arms arms sty ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_arms (KayoProg.run (__kayo_body_lower_arms arms sty ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_arms arms sty ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_arms

theorem lower_arms_succ (__k : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_arms_fuel (__k + 1) arms sty ctx = KayoProg.run (__kayo_body_lower_arms arms sty ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_arms_fuel
  rw [lower_arms_raw_succ]
  cases KayoProg.run (__kayo_body_lower_arms arms sty ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_arms_dispatch (__k : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_arms arms sty ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_arms (__kayo_fn_lower_arms_fuel __k arms sty ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_arms_raw_succ, lower_arms_succ]

theorem lower_arms_return_tag (__k : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_arms arms sty ctx) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_lower_arms __v ∧ __kayo_fn_lower_arms_fuel __k arms sty ctx = .ok __v := by
  rw [lower_arms_dispatch] at __h
  cases __r : __kayo_fn_lower_arms_fuel __k arms sty ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_arms (ε := ε) arms sty ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_arms_fuel __k arms sty ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_arms_dispatch]
  cases __kayo_fn_lower_arms_fuel __k arms sty ctx <;> rfl

theorem lower_arms_request_run (__k : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_arms (ε := Empty) arms sty ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_arms_fuel __k arms sty ctx := by
  unfold KayoProg.run
  rw [lower_arms_request_eval]
  cases __kayo_fn_lower_arms_fuel __k arms sty ctx <;> rfl


theorem lower_match_zero (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) :
    __kayo_fn_lower_match_fuel 0 e scrut arms ctx = .timeout := rfl

theorem lower_match_raw_succ (__k : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_match e scrut arms ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_match (KayoProg.run (__kayo_body_lower_match e scrut arms ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_match e scrut arms ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_match

theorem lower_match_succ (__k : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) :
    __kayo_fn_lower_match_fuel (__k + 1) e scrut arms ctx = KayoProg.run (__kayo_body_lower_match e scrut arms ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_match_fuel
  rw [lower_match_raw_succ]
  cases KayoProg.run (__kayo_body_lower_match e scrut arms ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_match_dispatch (__k : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_match e scrut arms ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_match (__kayo_fn_lower_match_fuel __k e scrut arms ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_match_raw_succ, lower_match_succ]

theorem lower_match_return_tag (__k : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_match e scrut arms ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_match __v ∧ __kayo_fn_lower_match_fuel __k e scrut arms ctx = .ok __v := by
  rw [lower_match_dispatch] at __h
  cases __r : __kayo_fn_lower_match_fuel __k e scrut arms ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_match_request_eval {ε : Type} (__k : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_match (ε := ε) e scrut arms ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_match_fuel __k e scrut arms ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_match KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_match_dispatch]
  cases __kayo_fn_lower_match_fuel __k e scrut arms ctx <;> rfl

theorem lower_match_request_run (__k : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_match (ε := Empty) e scrut arms ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_match_fuel __k e scrut arms ctx := by
  unfold KayoProg.run
  rw [lower_match_request_eval]
  cases __kayo_fn_lower_match_fuel __k e scrut arms ctx <;> rfl


theorem lower_logical_zero (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_logical_fuel 0 op a b ctx = .timeout := rfl

theorem lower_logical_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_logical op a b ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_logical (KayoProg.run (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_logical

theorem lower_logical_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_logical_fuel (__k + 1) op a b ctx = KayoProg.run (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_logical_fuel
  rw [lower_logical_raw_succ]
  cases KayoProg.run (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_logical_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_logical op a b ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_logical (__kayo_fn_lower_logical_fuel __k op a b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_logical_raw_succ, lower_logical_succ]

theorem lower_logical_return_tag (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_logical op a b ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_logical __v ∧ __kayo_fn_lower_logical_fuel __k op a b ctx = .ok __v := by
  rw [lower_logical_dispatch] at __h
  cases __r : __kayo_fn_lower_logical_fuel __k op a b ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_logical_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_logical (ε := ε) op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_logical_fuel __k op a b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_logical KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_logical_dispatch]
  cases __kayo_fn_lower_logical_fuel __k op a b ctx <;> rfl

theorem lower_logical_request_run (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_logical (ε := Empty) op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_logical_fuel __k op a b ctx := by
  unfold KayoProg.run
  rw [lower_logical_request_eval]
  cases __kayo_fn_lower_logical_fuel __k op a b ctx <;> rfl


theorem lower_list_spread_zero (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) :
    __kayo_fn_lower_list_spread_fuel 0 items whole elem = .timeout := rfl

theorem lower_list_spread_raw_succ (__k : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_list_spread items whole elem) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_list_spread (KayoProg.run (__kayo_body_lower_list_spread items whole elem) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_list_spread items whole elem) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_list_spread

theorem lower_list_spread_succ (__k : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) :
    __kayo_fn_lower_list_spread_fuel (__k + 1) items whole elem = KayoProg.run (__kayo_body_lower_list_spread items whole elem) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_list_spread_fuel
  rw [lower_list_spread_raw_succ]
  cases KayoProg.run (__kayo_body_lower_list_spread items whole elem) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_list_spread_dispatch (__k : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_list_spread items whole elem) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_list_spread (__kayo_fn_lower_list_spread_fuel __k items whole elem) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_list_spread_raw_succ, lower_list_spread_succ]

theorem lower_list_spread_return_tag (__k : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_list_spread items whole elem) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_list_spread __v ∧ __kayo_fn_lower_list_spread_fuel __k items whole elem = .ok __v := by
  rw [lower_list_spread_dispatch] at __h
  cases __r : __kayo_fn_lower_list_spread_fuel __k items whole elem <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_list_spread_request_eval {ε : Type} (__k : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_list_spread (ε := ε) items whole elem) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_list_spread_fuel __k items whole elem with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_list_spread KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_list_spread_dispatch]
  cases __kayo_fn_lower_list_spread_fuel __k items whole elem <;> rfl

theorem lower_list_spread_request_run (__k : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) :
    KayoProg.run (__kayo_req_lower_list_spread (ε := Empty) items whole elem) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_list_spread_fuel __k items whole elem := by
  unfold KayoProg.run
  rw [lower_list_spread_request_eval]
  cases __kayo_fn_lower_list_spread_fuel __k items whole elem <;> rfl


theorem lower_list_zero (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) :
    __kayo_fn_lower_list_fuel 0 e items ctx = .timeout := rfl

theorem lower_list_raw_succ (__k : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_list e items ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_list (KayoProg.run (__kayo_body_lower_list e items ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_list e items ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_list

theorem lower_list_succ (__k : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) :
    __kayo_fn_lower_list_fuel (__k + 1) e items ctx = KayoProg.run (__kayo_body_lower_list e items ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_list_fuel
  rw [lower_list_raw_succ]
  cases KayoProg.run (__kayo_body_lower_list e items ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_list_dispatch (__k : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_list e items ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_list (__kayo_fn_lower_list_fuel __k e items ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_list_raw_succ, lower_list_succ]

theorem lower_list_return_tag (__k : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_list e items ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_list __v ∧ __kayo_fn_lower_list_fuel __k e items ctx = .ok __v := by
  rw [lower_list_dispatch] at __h
  cases __r : __kayo_fn_lower_list_fuel __k e items ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_list_request_eval {ε : Type} (__k : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_list (ε := ε) e items ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_list_fuel __k e items ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_list_dispatch]
  cases __kayo_fn_lower_list_fuel __k e items ctx <;> rfl

theorem lower_list_request_run (__k : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_list (ε := Empty) e items ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_list_fuel __k e items ctx := by
  unfold KayoProg.run
  rw [lower_list_request_eval]
  cases __kayo_fn_lower_list_fuel __k e items ctx <;> rfl


theorem lower_index_zero (base : KExpr) (idx : Int) (ctx : LowerCtx) :
    __kayo_fn_lower_index_fuel 0 base idx ctx = .timeout := rfl

theorem lower_index_raw_succ (__k : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_index base idx ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_index (KayoProg.run (__kayo_body_lower_index base idx ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_index base idx ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_index

theorem lower_index_succ (__k : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) :
    __kayo_fn_lower_index_fuel (__k + 1) base idx ctx = KayoProg.run (__kayo_body_lower_index base idx ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_index_fuel
  rw [lower_index_raw_succ]
  cases KayoProg.run (__kayo_body_lower_index base idx ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_index_dispatch (__k : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_index base idx ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_index (__kayo_fn_lower_index_fuel __k base idx ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_index_raw_succ, lower_index_succ]

theorem lower_index_return_tag (__k : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_index base idx ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_index __v ∧ __kayo_fn_lower_index_fuel __k base idx ctx = .ok __v := by
  rw [lower_index_dispatch] at __h
  cases __r : __kayo_fn_lower_index_fuel __k base idx ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_index_request_eval {ε : Type} (__k : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_index (ε := ε) base idx ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_index_fuel __k base idx ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_index KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_index_dispatch]
  cases __kayo_fn_lower_index_fuel __k base idx ctx <;> rfl

theorem lower_index_request_run (__k : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_index (ε := Empty) base idx ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_index_fuel __k base idx ctx := by
  unfold KayoProg.run
  rw [lower_index_request_eval]
  cases __kayo_fn_lower_index_fuel __k base idx ctx <;> rfl


theorem lower_if_zero (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_if_fuel 0 e «cond» then_b else_opt ctx = .timeout := rfl

theorem lower_if_raw_succ (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_if e «cond» then_b else_opt ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_if (KayoProg.run (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_if

theorem lower_if_succ (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_if_fuel (__k + 1) e «cond» then_b else_opt ctx = KayoProg.run (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_if_fuel
  rw [lower_if_raw_succ]
  cases KayoProg.run (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_if_dispatch (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_if e «cond» then_b else_opt ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_if (__kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_if_raw_succ, lower_if_succ]

theorem lower_if_return_tag (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_if e «cond» then_b else_opt ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_if __v ∧ __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx = .ok __v := by
  rw [lower_if_dispatch] at __h
  cases __r : __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_if_request_eval {ε : Type} (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_if (ε := ε) e «cond» then_b else_opt ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_if KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_if_dispatch]
  cases __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx <;> rfl

theorem lower_if_request_run (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_if (ε := Empty) e «cond» then_b else_opt ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx := by
  unfold KayoProg.run
  rw [lower_if_request_eval]
  cases __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx <;> rfl


theorem lower_field_inits_zero (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) :
    __kayo_fn_lower_field_inits_fuel 0 fs decls ctx base acc = .timeout := rfl

theorem lower_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_field_inits fs decls ctx base acc) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_field_inits (KayoProg.run (__kayo_body_lower_field_inits fs decls ctx base acc) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_field_inits fs decls ctx base acc) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_field_inits

theorem lower_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) :
    __kayo_fn_lower_field_inits_fuel (__k + 1) fs decls ctx base acc = KayoProg.run (__kayo_body_lower_field_inits fs decls ctx base acc) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_field_inits_fuel
  rw [lower_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_lower_field_inits fs decls ctx base acc) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_field_inits fs decls ctx base acc) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_field_inits (__kayo_fn_lower_field_inits_fuel __k fs decls ctx base acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_field_inits_raw_succ, lower_field_inits_succ]

theorem lower_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_field_inits fs decls ctx base acc) = .ok __out) :
    ∃ __v : (Except String (String × (List String))), __out = .ret_lower_field_inits __v ∧ __kayo_fn_lower_field_inits_fuel __k fs decls ctx base acc = .ok __v := by
  rw [lower_field_inits_dispatch] at __h
  cases __r : __kayo_fn_lower_field_inits_fuel __k fs decls ctx base acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) :
    KayoProg.eval (__kayo_req_lower_field_inits (ε := ε) fs decls ctx base acc) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_field_inits_fuel __k fs decls ctx base acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_field_inits_dispatch]
  cases __kayo_fn_lower_field_inits_fuel __k fs decls ctx base acc <;> rfl

theorem lower_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) :
    KayoProg.run (__kayo_req_lower_field_inits (ε := Empty) fs decls ctx base acc) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_field_inits_fuel __k fs decls ctx base acc := by
  unfold KayoProg.run
  rw [lower_field_inits_request_eval]
  cases __kayo_fn_lower_field_inits_fuel __k fs decls ctx base acc <;> rfl


theorem lower_concat_zero (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_concat_fuel 0 e a b ctx = .timeout := rfl

theorem lower_concat_raw_succ (__k : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_concat e a b ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_concat (KayoProg.run (__kayo_body_lower_concat e a b ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_concat e a b ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_concat

theorem lower_concat_succ (__k : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_concat_fuel (__k + 1) e a b ctx = KayoProg.run (__kayo_body_lower_concat e a b ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_concat_fuel
  rw [lower_concat_raw_succ]
  cases KayoProg.run (__kayo_body_lower_concat e a b ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_concat_dispatch (__k : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_concat e a b ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_concat (__kayo_fn_lower_concat_fuel __k e a b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_concat_raw_succ, lower_concat_succ]

theorem lower_concat_return_tag (__k : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_concat e a b ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_concat __v ∧ __kayo_fn_lower_concat_fuel __k e a b ctx = .ok __v := by
  rw [lower_concat_dispatch] at __h
  cases __r : __kayo_fn_lower_concat_fuel __k e a b ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_concat_request_eval {ε : Type} (__k : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_concat (ε := ε) e a b ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_concat_fuel __k e a b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_concat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_concat_dispatch]
  cases __kayo_fn_lower_concat_fuel __k e a b ctx <;> rfl

theorem lower_concat_request_run (__k : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_concat (ε := Empty) e a b ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_concat_fuel __k e a b ctx := by
  unfold KayoProg.run
  rw [lower_concat_request_eval]
  cases __kayo_fn_lower_concat_fuel __k e a b ctx <;> rfl


theorem lower_compare_zero (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_compare_fuel 0 op a b ctx = .timeout := rfl

theorem lower_compare_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_compare op a b ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_compare (KayoProg.run (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_compare

theorem lower_compare_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_compare_fuel (__k + 1) op a b ctx = KayoProg.run (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_compare_fuel
  rw [lower_compare_raw_succ]
  cases KayoProg.run (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_compare_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_compare op a b ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_compare (__kayo_fn_lower_compare_fuel __k op a b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_compare_raw_succ, lower_compare_succ]

theorem lower_compare_return_tag (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_compare op a b ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_compare __v ∧ __kayo_fn_lower_compare_fuel __k op a b ctx = .ok __v := by
  rw [lower_compare_dispatch] at __h
  cases __r : __kayo_fn_lower_compare_fuel __k op a b ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_compare_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_compare (ε := ε) op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_compare_fuel __k op a b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_compare KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_compare_dispatch]
  cases __kayo_fn_lower_compare_fuel __k op a b ctx <;> rfl

theorem lower_compare_request_run (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_compare (ε := Empty) op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_compare_fuel __k op a b ctx := by
  unfold KayoProg.run
  rw [lower_compare_request_eval]
  cases __kayo_fn_lower_compare_fuel __k op a b ctx <;> rfl


theorem lower_args_zero (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_args_fuel 0 xs tys ctx = .timeout := rfl

theorem lower_args_raw_succ (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_args xs tys ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_args (KayoProg.run (__kayo_body_lower_args xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_args xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_args

theorem lower_args_succ (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_args_fuel (__k + 1) xs tys ctx = KayoProg.run (__kayo_body_lower_args xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_args_fuel
  rw [lower_args_raw_succ]
  cases KayoProg.run (__kayo_body_lower_args xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_args_dispatch (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_args xs tys ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_args (__kayo_fn_lower_args_fuel __k xs tys ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_args_raw_succ, lower_args_succ]

theorem lower_args_return_tag (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_args xs tys ctx) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_lower_args __v ∧ __kayo_fn_lower_args_fuel __k xs tys ctx = .ok __v := by
  rw [lower_args_dispatch] at __h
  cases __r : __kayo_fn_lower_args_fuel __k xs tys ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_args_request_eval {ε : Type} (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_args (ε := ε) xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_args_fuel __k xs tys ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_args_dispatch]
  cases __kayo_fn_lower_args_fuel __k xs tys ctx <;> rfl

theorem lower_args_request_run (__k : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_args (ε := Empty) xs tys ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_args_fuel __k xs tys ctx := by
  unfold KayoProg.run
  rw [lower_args_request_eval]
  cases __kayo_fn_lower_args_fuel __k xs tys ctx <;> rfl


theorem lower_call_zero (name : String) (args : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_call_fuel 0 name args ctx = .timeout := rfl

theorem lower_call_raw_succ (__k : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_call name args ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_call (KayoProg.run (__kayo_body_lower_call name args ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_call name args ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_call

theorem lower_call_succ (__k : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_call_fuel (__k + 1) name args ctx = KayoProg.run (__kayo_body_lower_call name args ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_call_fuel
  rw [lower_call_raw_succ]
  cases KayoProg.run (__kayo_body_lower_call name args ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_call_dispatch (__k : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_call name args ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_call (__kayo_fn_lower_call_fuel __k name args ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_call_raw_succ, lower_call_succ]

theorem lower_call_return_tag (__k : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_call name args ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_call __v ∧ __kayo_fn_lower_call_fuel __k name args ctx = .ok __v := by
  rw [lower_call_dispatch] at __h
  cases __r : __kayo_fn_lower_call_fuel __k name args ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_call_request_eval {ε : Type} (__k : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_call (ε := ε) name args ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_call_fuel __k name args ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_call_dispatch]
  cases __kayo_fn_lower_call_fuel __k name args ctx <;> rfl

theorem lower_call_request_run (__k : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_call (ε := Empty) name args ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_call_fuel __k name args ctx := by
  unfold KayoProg.run
  rw [lower_call_request_eval]
  cases __kayo_fn_lower_call_fuel __k name args ctx <;> rfl


theorem lower_let_head_zero (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_let_head_fuel 0 p ann rhs ctx = .timeout := rfl

theorem lower_let_head_raw_succ (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_let_head p ann rhs ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_let_head (KayoProg.run (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_let_head

theorem lower_let_head_succ (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_let_head_fuel (__k + 1) p ann rhs ctx = KayoProg.run (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_let_head_fuel
  rw [lower_let_head_raw_succ]
  cases KayoProg.run (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_let_head_dispatch (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_let_head p ann rhs ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_let_head (__kayo_fn_lower_let_head_fuel __k p ann rhs ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_let_head_raw_succ, lower_let_head_succ]

theorem lower_let_head_return_tag (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_let_head p ann rhs ctx) = .ok __out) :
    ∃ __v : (Except String (String × (String × (String × LowerCtx)))), __out = .ret_lower_let_head __v ∧ __kayo_fn_lower_let_head_fuel __k p ann rhs ctx = .ok __v := by
  rw [lower_let_head_dispatch] at __h
  cases __r : __kayo_fn_lower_let_head_fuel __k p ann rhs ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_let_head_request_eval {ε : Type} (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_let_head (ε := ε) p ann rhs ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_let_head_fuel __k p ann rhs ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_let_head KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_let_head_dispatch]
  cases __kayo_fn_lower_let_head_fuel __k p ann rhs ctx <;> rfl

theorem lower_let_head_request_run (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_let_head (ε := Empty) p ann rhs ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_let_head_fuel __k p ann rhs ctx := by
  unfold KayoProg.run
  rw [lower_let_head_request_eval]
  cases __kayo_fn_lower_let_head_fuel __k p ann rhs ctx <;> rfl


theorem lower_block_zero (b : KBlock) (ctx : LowerCtx) :
    __kayo_fn_lower_block_fuel 0 b ctx = .timeout := rfl

theorem lower_block_raw_succ (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_block b ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_block (KayoProg.run (__kayo_body_lower_block b ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_block b ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_block

theorem lower_block_succ (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    __kayo_fn_lower_block_fuel (__k + 1) b ctx = KayoProg.run (__kayo_body_lower_block b ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_block_fuel
  rw [lower_block_raw_succ]
  cases KayoProg.run (__kayo_body_lower_block b ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_block_dispatch (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_block b ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_block (__kayo_fn_lower_block_fuel __k b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_block_raw_succ, lower_block_succ]

theorem lower_block_return_tag (__k : Nat) (b : KBlock) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_block b ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_block __v ∧ __kayo_fn_lower_block_fuel __k b ctx = .ok __v := by
  rw [lower_block_dispatch] at __h
  cases __r : __kayo_fn_lower_block_fuel __k b ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_block (ε := ε) b ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_block_fuel __k b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_block_dispatch]
  cases __kayo_fn_lower_block_fuel __k b ctx <;> rfl

theorem lower_block_request_run (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_block (ε := Empty) b ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_block_fuel __k b ctx := by
  unfold KayoProg.run
  rw [lower_block_request_eval]
  cases __kayo_fn_lower_block_fuel __k b ctx <;> rfl


theorem lower_arith_zero (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_arith_fuel 0 op a b ctx = .timeout := rfl

theorem lower_arith_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_arith op a b ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_arith (KayoProg.run (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_arith

theorem lower_arith_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_arith_fuel (__k + 1) op a b ctx = KayoProg.run (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_arith_fuel
  rw [lower_arith_raw_succ]
  cases KayoProg.run (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_arith_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_arith op a b ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_arith (__kayo_fn_lower_arith_fuel __k op a b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_arith_raw_succ, lower_arith_succ]

theorem lower_arith_return_tag (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_arith op a b ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_arith __v ∧ __kayo_fn_lower_arith_fuel __k op a b ctx = .ok __v := by
  rw [lower_arith_dispatch] at __h
  cases __r : __kayo_fn_lower_arith_fuel __k op a b ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_arith_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_arith (ε := ε) op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_arith_fuel __k op a b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_arith KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_arith_dispatch]
  cases __kayo_fn_lower_arith_fuel __k op a b ctx <;> rfl

theorem lower_arith_request_run (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_arith (ε := Empty) op a b ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_arith_fuel __k op a b ctx := by
  unfold KayoProg.run
  rw [lower_arith_request_eval]
  cases __kayo_fn_lower_arith_fuel __k op a b ctx <;> rfl


theorem lower_expr_zero (e : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_expr_fuel 0 e ctx = .timeout := rfl

theorem lower_expr_raw_succ (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_expr e ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_expr (KayoProg.run (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_expr

theorem lower_expr_succ (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_expr_fuel (__k + 1) e ctx = KayoProg.run (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_expr_fuel
  rw [lower_expr_raw_succ]
  cases KayoProg.run (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_expr_dispatch (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_expr e ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_expr (__kayo_fn_lower_expr_fuel __k e ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_expr_raw_succ, lower_expr_succ]

theorem lower_expr_return_tag (__k : Nat) (e : KExpr) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_expr e ctx) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_expr __v ∧ __kayo_fn_lower_expr_fuel __k e ctx = .ok __v := by
  rw [lower_expr_dispatch] at __h
  cases __r : __kayo_fn_lower_expr_fuel __k e ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_expr (ε := ε) e ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_expr_fuel __k e ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_expr_dispatch]
  cases __kayo_fn_lower_expr_fuel __k e ctx <;> rfl

theorem lower_expr_request_run (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_expr (ε := Empty) e ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_expr_fuel __k e ctx := by
  unfold KayoProg.run
  rw [lower_expr_request_eval]
  cases __kayo_fn_lower_expr_fuel __k e ctx <;> rfl


theorem lower_all_zero (xs : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_all_fuel 0 xs ctx = .timeout := rfl

theorem lower_all_raw_succ (__k : Nat) (xs : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step (__k + 1) (.call_lower_all xs ctx) =
      tagOutcome kayo_lower_tuple_exprOut.ret_lower_all (KayoProg.run (__kayo_body_lower_all xs ctx) (runFuel kayo_lower_tuple_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_all xs ctx) (runFuel kayo_lower_tuple_expr_step __k) kayo_lower_tuple_exprOut.ret_lower_all

theorem lower_all_succ (__k : Nat) (xs : (List KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_all_fuel (__k + 1) xs ctx = KayoProg.run (__kayo_body_lower_all xs ctx) (runFuel kayo_lower_tuple_expr_step __k) := by
  unfold __kayo_fn_lower_all_fuel
  rw [lower_all_raw_succ]
  cases KayoProg.run (__kayo_body_lower_all xs ctx) (runFuel kayo_lower_tuple_expr_step __k) <;> rfl

theorem lower_all_dispatch (__k : Nat) (xs : (List KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_tuple_expr_step __k (.call_lower_all xs ctx) = tagOutcome kayo_lower_tuple_exprOut.ret_lower_all (__kayo_fn_lower_all_fuel __k xs ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_all_raw_succ, lower_all_succ]

theorem lower_all_return_tag (__k : Nat) (xs : (List KExpr)) (ctx : LowerCtx) (__out : kayo_lower_tuple_exprOut)
    (__h : runFuel kayo_lower_tuple_expr_step __k (.call_lower_all xs ctx) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_lower_all __v ∧ __kayo_fn_lower_all_fuel __k xs ctx = .ok __v := by
  rw [lower_all_dispatch] at __h
  cases __r : __kayo_fn_lower_all_fuel __k xs ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_all_request_eval {ε : Type} (__k : Nat) (xs : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_all (ε := ε) xs ctx) (runFuel kayo_lower_tuple_expr_step __k) =
      match __kayo_fn_lower_all_fuel __k xs ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_all_dispatch]
  cases __kayo_fn_lower_all_fuel __k xs ctx <;> rfl

theorem lower_all_request_run (__k : Nat) (xs : (List KExpr)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_all (ε := Empty) xs ctx) (runFuel kayo_lower_tuple_expr_step __k) = __kayo_fn_lower_all_fuel __k xs ctx := by
  unfold KayoProg.run
  rw [lower_all_request_eval]
  cases __kayo_fn_lower_all_fuel __k xs ctx <;> rfl


theorem lower_fn_params_zero (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    __kayo_fn_lower_fn_params_fuel 0 ps ctx acc = .timeout := rfl

theorem lower_fn_params_raw_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    runFuel kayo_lower_fn_params_step (__k + 1) (.call_lower_fn_params ps ctx acc) =
      tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) kayo_lower_fn_paramsOut.ret_lower_fn_params

theorem lower_fn_params_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    __kayo_fn_lower_fn_params_fuel (__k + 1) ps ctx acc = KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) := by
  unfold __kayo_fn_lower_fn_params_fuel
  rw [lower_fn_params_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) <;> rfl

theorem lower_fn_params_dispatch (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (__kayo_fn_lower_fn_params_fuel __k ps ctx acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_params_raw_succ, lower_fn_params_succ]

theorem lower_fn_params_return_tag (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) (__out : kayo_lower_fn_paramsOut)
    (__h : runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = .ok __out) :
    ∃ __v : ((List String) × LowerCtx), __out = .ret_lower_fn_params __v ∧ __kayo_fn_lower_fn_params_fuel __k ps ctx acc = .ok __v := by
  rw [lower_fn_params_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_params_request_eval {ε : Type} (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    KayoProg.eval (__kayo_req_lower_fn_params (ε := ε) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) =
      match __kayo_fn_lower_fn_params_fuel __k ps ctx acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_params_dispatch]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl

theorem lower_fn_params_request_run (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    KayoProg.run (__kayo_req_lower_fn_params (ε := Empty) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) = __kayo_fn_lower_fn_params_fuel __k ps ctx acc := by
  unfold KayoProg.run
  rw [lower_fn_params_request_eval]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl


theorem lower_fn_parts_zero (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel 0 is_partial attrs name tps ps ret_ty req_opt body base = .timeout := rfl

theorem lower_fn_parts_raw_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step (__k + 1) (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) =
      tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) kayo_lower_fn_partsOut.ret_lower_fn_parts

theorem lower_fn_parts_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel (__k + 1) is_partial attrs name tps ps ret_ty req_opt body base = KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) := by
  unfold __kayo_fn_lower_fn_parts_fuel
  rw [lower_fn_parts_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) <;> rfl

theorem lower_fn_parts_dispatch (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (__kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_parts_raw_succ, lower_fn_parts_succ]

theorem lower_fn_parts_return_tag (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) (__out : kayo_lower_fn_partsOut)
    (__h : runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_fn_parts __v ∧ __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base = .ok __v := by
  rw [lower_fn_parts_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_parts_request_eval {ε : Type} (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_parts (ε := ε) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) =
      match __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_parts_dispatch]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl

theorem lower_fn_parts_request_run (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_parts (ε := Empty) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) = __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base := by
  unfold KayoProg.run
  rw [lower_fn_parts_request_eval]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl


theorem lower_fn_decl_zero (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel 0 f base = .timeout := rfl

theorem lower_fn_decl_raw_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step (__k + 1) (.call_lower_fn_decl f base) =
      tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) kayo_lower_fn_declOut.ret_lower_fn_decl

theorem lower_fn_decl_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel (__k + 1) f base = KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) := by
  unfold __kayo_fn_lower_fn_decl_fuel
  rw [lower_fn_decl_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) <;> rfl

theorem lower_fn_decl_dispatch (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (__kayo_fn_lower_fn_decl_fuel __k f base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_decl_raw_succ, lower_fn_decl_succ]

theorem lower_fn_decl_return_tag (__k : Nat) (f : KFnDecl) (base : LowerCtx) (__out : kayo_lower_fn_declOut)
    (__h : runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_fn_decl __v ∧ __kayo_fn_lower_fn_decl_fuel __k f base = .ok __v := by
  rw [lower_fn_decl_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_decl_fuel __k f base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_decl_request_eval {ε : Type} (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_decl (ε := ε) f base) (runFuel kayo_lower_fn_decl_step __k) =
      match __kayo_fn_lower_fn_decl_fuel __k f base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_decl KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_decl_dispatch]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl

theorem lower_fn_decl_request_run (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_decl (ε := Empty) f base) (runFuel kayo_lower_fn_decl_step __k) = __kayo_fn_lower_fn_decl_fuel __k f base := by
  unfold KayoProg.run
  rw [lower_fn_decl_request_eval]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl


theorem variant_sig_zero (vd : KVariantDecl) :
    __kayo_fn_variant_sig_fuel 0 vd = .timeout := rfl

theorem variant_sig_raw_succ (__k : Nat) (vd : KVariantDecl) :
    runFuel kayo_variant_sig_step (__k + 1) (.call_variant_sig vd) =
      tagOutcome kayo_variant_sigOut.ret_variant_sig (KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) kayo_variant_sigOut.ret_variant_sig

theorem variant_sig_succ (__k : Nat) (vd : KVariantDecl) :
    __kayo_fn_variant_sig_fuel (__k + 1) vd = KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) := by
  unfold __kayo_fn_variant_sig_fuel
  rw [variant_sig_raw_succ]
  cases KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) <;> rfl

theorem variant_sig_dispatch (__k : Nat) (vd : KVariantDecl) :
    runFuel kayo_variant_sig_step __k (.call_variant_sig vd) = tagOutcome kayo_variant_sigOut.ret_variant_sig (__kayo_fn_variant_sig_fuel __k vd) := by
  cases __k with
  | zero => rfl
  | succ k => rw [variant_sig_raw_succ, variant_sig_succ]

theorem variant_sig_return_tag (__k : Nat) (vd : KVariantDecl) (__out : kayo_variant_sigOut)
    (__h : runFuel kayo_variant_sig_step __k (.call_variant_sig vd) = .ok __out) :
    ∃ __v : String, __out = .ret_variant_sig __v ∧ __kayo_fn_variant_sig_fuel __k vd = .ok __v := by
  rw [variant_sig_dispatch] at __h
  cases __r : __kayo_fn_variant_sig_fuel __k vd <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem variant_sig_request_eval {ε : Type} (__k : Nat) (vd : KVariantDecl) :
    KayoProg.eval (__kayo_req_variant_sig (ε := ε) vd) (runFuel kayo_variant_sig_step __k) =
      match __kayo_fn_variant_sig_fuel __k vd with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_variant_sig KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, variant_sig_dispatch]
  cases __kayo_fn_variant_sig_fuel __k vd <;> rfl

theorem variant_sig_request_run (__k : Nat) (vd : KVariantDecl) :
    KayoProg.run (__kayo_req_variant_sig (ε := Empty) vd) (runFuel kayo_variant_sig_step __k) = __kayo_fn_variant_sig_fuel __k vd := by
  unfold KayoProg.run
  rw [variant_sig_request_eval]
  cases __kayo_fn_variant_sig_fuel __k vd <;> rfl


theorem lower_items_zero (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    __kayo_fn_lower_items_fuel 0 items base datas c_decls f_decls = .timeout := rfl

theorem lower_items_raw_succ (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    runFuel kayo_lower_items_step (__k + 1) (.call_lower_items items base datas c_decls f_decls) =
      tagOutcome kayo_lower_itemsOut.ret_lower_items (KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) kayo_lower_itemsOut.ret_lower_items

theorem lower_items_succ (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    __kayo_fn_lower_items_fuel (__k + 1) items base datas c_decls f_decls = KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) := by
  unfold __kayo_fn_lower_items_fuel
  rw [lower_items_raw_succ]
  cases KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) <;> rfl

theorem lower_items_dispatch (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    runFuel kayo_lower_items_step __k (.call_lower_items items base datas c_decls f_decls) = tagOutcome kayo_lower_itemsOut.ret_lower_items (__kayo_fn_lower_items_fuel __k items base datas c_decls f_decls) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_items_raw_succ, lower_items_succ]

theorem lower_items_return_tag (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) (__out : kayo_lower_itemsOut)
    (__h : runFuel kayo_lower_items_step __k (.call_lower_items items base datas c_decls f_decls) = .ok __out) :
    ∃ __v : (Except String ((List String) × ((List String) × (List String)))), __out = .ret_lower_items __v ∧ __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls = .ok __v := by
  rw [lower_items_dispatch] at __h
  cases __r : __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_items_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    KayoProg.eval (__kayo_req_lower_items (ε := ε) items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) =
      match __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_items_dispatch]
  cases __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rfl

theorem lower_items_request_run (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    KayoProg.run (__kayo_req_lower_items (ε := Empty) items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) = __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls := by
  unfold KayoProg.run
  rw [lower_items_request_eval]
  cases __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rfl


theorem lower_tests_zero (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel 0 ts base = .timeout := rfl

theorem lower_tests_raw_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step (__k + 1) (.call_lower_tests ts base) =
      tagOutcome kayo_lower_testsOut.ret_lower_tests (KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) kayo_lower_testsOut.ret_lower_tests

theorem lower_tests_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel (__k + 1) ts base = KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) := by
  unfold __kayo_fn_lower_tests_fuel
  rw [lower_tests_raw_succ]
  cases KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) <;> rfl

theorem lower_tests_dispatch (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = tagOutcome kayo_lower_testsOut.ret_lower_tests (__kayo_fn_lower_tests_fuel __k ts base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_tests_raw_succ, lower_tests_succ]

theorem lower_tests_return_tag (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) (__out : kayo_lower_testsOut)
    (__h : runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_lower_tests __v ∧ __kayo_fn_lower_tests_fuel __k ts base = .ok __v := by
  rw [lower_tests_dispatch] at __h
  cases __r : __kayo_fn_lower_tests_fuel __k ts base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_tests_request_eval {ε : Type} (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_tests (ε := ε) ts base) (runFuel kayo_lower_tests_step __k) =
      match __kayo_fn_lower_tests_fuel __k ts base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_tests KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_tests_dispatch]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl

theorem lower_tests_request_run (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_tests (ε := Empty) ts base) (runFuel kayo_lower_tests_step __k) = __kayo_fn_lower_tests_fuel __k ts base := by
  unfold KayoProg.run
  rw [lower_tests_request_eval]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl


end KayoSpec
