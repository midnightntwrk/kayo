module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_bind_field_pats_zero (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_field_pats_fuel 0 fs decls locals bound st = .timeout := rfl

theorem hm_bind_field_pats_raw_succ (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step (__k + 1) (.call_hm_bind_field_pats fs decls locals bound st) =
      tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_field_pats (KayoProg.run (__kayo_body_hm_bind_field_pats fs decls locals bound st) (runFuel kayo_hm_bind_field_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_bind_field_pats fs decls locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) kayo_hm_bind_field_patsOut.ret_hm_bind_field_pats

theorem hm_bind_field_pats_succ (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_field_pats_fuel (__k + 1) fs decls locals bound st = KayoProg.run (__kayo_body_hm_bind_field_pats fs decls locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) := by
  unfold __kayo_fn_hm_bind_field_pats_fuel
  rw [hm_bind_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_hm_bind_field_pats fs decls locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) <;> rfl

theorem hm_bind_field_pats_dispatch (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_field_pats fs decls locals bound st) = tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_field_pats (__kayo_fn_hm_bind_field_pats_fuel __k fs decls locals bound st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_bind_field_pats_raw_succ, hm_bind_field_pats_succ]

theorem hm_bind_field_pats_return_tag (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_bind_field_patsOut)
    (__h : runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_field_pats fs decls locals bound st) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × ((KayoMap String KType) × HmState)), __out = .ret_hm_bind_field_pats __v ∧ __kayo_fn_hm_bind_field_pats_fuel __k fs decls locals bound st = .ok __v := by
  rw [hm_bind_field_pats_dispatch] at __h
  cases __r : __kayo_fn_hm_bind_field_pats_fuel __k fs decls locals bound st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_bind_field_pats_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_bind_field_pats (ε := ε) fs decls locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) =
      match __kayo_fn_hm_bind_field_pats_fuel __k fs decls locals bound st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_bind_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_bind_field_pats_dispatch]
  cases __kayo_fn_hm_bind_field_pats_fuel __k fs decls locals bound st <;> rfl

theorem hm_bind_field_pats_request_run (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_bind_field_pats (ε := Empty) fs decls locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) = __kayo_fn_hm_bind_field_pats_fuel __k fs decls locals bound st := by
  unfold KayoProg.run
  rw [hm_bind_field_pats_request_eval]
  cases __kayo_fn_hm_bind_field_pats_fuel __k fs decls locals bound st <;> rfl


theorem hm_bind_list_pats_zero (es : (List KListPatElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_list_pats_fuel 0 es elem_ty list_ty locals bound st = .timeout := rfl

theorem hm_bind_list_pats_raw_succ (__k : Nat) (es : (List KListPatElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step (__k + 1) (.call_hm_bind_list_pats es elem_ty list_ty locals bound st) =
      tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_list_pats (KayoProg.run (__kayo_body_hm_bind_list_pats es elem_ty list_ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_bind_list_pats es elem_ty list_ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) kayo_hm_bind_field_patsOut.ret_hm_bind_list_pats

theorem hm_bind_list_pats_succ (__k : Nat) (es : (List KListPatElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_list_pats_fuel (__k + 1) es elem_ty list_ty locals bound st = KayoProg.run (__kayo_body_hm_bind_list_pats es elem_ty list_ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) := by
  unfold __kayo_fn_hm_bind_list_pats_fuel
  rw [hm_bind_list_pats_raw_succ]
  cases KayoProg.run (__kayo_body_hm_bind_list_pats es elem_ty list_ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) <;> rfl

theorem hm_bind_list_pats_dispatch (__k : Nat) (es : (List KListPatElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_list_pats es elem_ty list_ty locals bound st) = tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_list_pats (__kayo_fn_hm_bind_list_pats_fuel __k es elem_ty list_ty locals bound st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_bind_list_pats_raw_succ, hm_bind_list_pats_succ]

theorem hm_bind_list_pats_return_tag (__k : Nat) (es : (List KListPatElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_bind_field_patsOut)
    (__h : runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_list_pats es elem_ty list_ty locals bound st) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × ((KayoMap String KType) × HmState)), __out = .ret_hm_bind_list_pats __v ∧ __kayo_fn_hm_bind_list_pats_fuel __k es elem_ty list_ty locals bound st = .ok __v := by
  rw [hm_bind_list_pats_dispatch] at __h
  cases __r : __kayo_fn_hm_bind_list_pats_fuel __k es elem_ty list_ty locals bound st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_bind_list_pats_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_bind_list_pats (ε := ε) es elem_ty list_ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) =
      match __kayo_fn_hm_bind_list_pats_fuel __k es elem_ty list_ty locals bound st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_bind_list_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_bind_list_pats_dispatch]
  cases __kayo_fn_hm_bind_list_pats_fuel __k es elem_ty list_ty locals bound st <;> rfl

theorem hm_bind_list_pats_request_run (__k : Nat) (es : (List KListPatElem)) (elem_ty : KType) (list_ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_bind_list_pats (ε := Empty) es elem_ty list_ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) = __kayo_fn_hm_bind_list_pats_fuel __k es elem_ty list_ty locals bound st := by
  unfold KayoProg.run
  rw [hm_bind_list_pats_request_eval]
  cases __kayo_fn_hm_bind_list_pats_fuel __k es elem_ty list_ty locals bound st <;> rfl


theorem hm_bind_pat_in_zero (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_pat_in_fuel 0 p ty locals bound st = .timeout := rfl

theorem hm_bind_pat_in_raw_succ (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step (__k + 1) (.call_hm_bind_pat_in p ty locals bound st) =
      tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_pat_in (KayoProg.run (__kayo_body_hm_bind_pat_in p ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_bind_pat_in p ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) kayo_hm_bind_field_patsOut.ret_hm_bind_pat_in

theorem hm_bind_pat_in_succ (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_pat_in_fuel (__k + 1) p ty locals bound st = KayoProg.run (__kayo_body_hm_bind_pat_in p ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) := by
  unfold __kayo_fn_hm_bind_pat_in_fuel
  rw [hm_bind_pat_in_raw_succ]
  cases KayoProg.run (__kayo_body_hm_bind_pat_in p ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) <;> rfl

theorem hm_bind_pat_in_dispatch (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_pat_in p ty locals bound st) = tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_pat_in (__kayo_fn_hm_bind_pat_in_fuel __k p ty locals bound st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_bind_pat_in_raw_succ, hm_bind_pat_in_succ]

theorem hm_bind_pat_in_return_tag (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_bind_field_patsOut)
    (__h : runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_pat_in p ty locals bound st) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × ((KayoMap String KType) × HmState)), __out = .ret_hm_bind_pat_in __v ∧ __kayo_fn_hm_bind_pat_in_fuel __k p ty locals bound st = .ok __v := by
  rw [hm_bind_pat_in_dispatch] at __h
  cases __r : __kayo_fn_hm_bind_pat_in_fuel __k p ty locals bound st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_bind_pat_in_request_eval {ε : Type} (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_bind_pat_in (ε := ε) p ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) =
      match __kayo_fn_hm_bind_pat_in_fuel __k p ty locals bound st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_bind_pat_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_bind_pat_in_dispatch]
  cases __kayo_fn_hm_bind_pat_in_fuel __k p ty locals bound st <;> rfl

theorem hm_bind_pat_in_request_run (__k : Nat) (p : KPat) (ty : KType) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_bind_pat_in (ε := Empty) p ty locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) = __kayo_fn_hm_bind_pat_in_fuel __k p ty locals bound st := by
  unfold KayoProg.run
  rw [hm_bind_pat_in_request_eval]
  cases __kayo_fn_hm_bind_pat_in_fuel __k p ty locals bound st <;> rfl


theorem hm_bind_pats_zero (ps : (List KPat)) (tys : (List KType)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_pats_fuel 0 ps tys locals bound st = .timeout := rfl

theorem hm_bind_pats_raw_succ (__k : Nat) (ps : (List KPat)) (tys : (List KType)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step (__k + 1) (.call_hm_bind_pats ps tys locals bound st) =
      tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_pats (KayoProg.run (__kayo_body_hm_bind_pats ps tys locals bound st) (runFuel kayo_hm_bind_field_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_bind_pats ps tys locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) kayo_hm_bind_field_patsOut.ret_hm_bind_pats

theorem hm_bind_pats_succ (__k : Nat) (ps : (List KPat)) (tys : (List KType)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_pats_fuel (__k + 1) ps tys locals bound st = KayoProg.run (__kayo_body_hm_bind_pats ps tys locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) := by
  unfold __kayo_fn_hm_bind_pats_fuel
  rw [hm_bind_pats_raw_succ]
  cases KayoProg.run (__kayo_body_hm_bind_pats ps tys locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) <;> rfl

theorem hm_bind_pats_dispatch (__k : Nat) (ps : (List KPat)) (tys : (List KType)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_pats ps tys locals bound st) = tagOutcome kayo_hm_bind_field_patsOut.ret_hm_bind_pats (__kayo_fn_hm_bind_pats_fuel __k ps tys locals bound st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_bind_pats_raw_succ, hm_bind_pats_succ]

theorem hm_bind_pats_return_tag (__k : Nat) (ps : (List KPat)) (tys : (List KType)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_bind_field_patsOut)
    (__h : runFuel kayo_hm_bind_field_pats_step __k (.call_hm_bind_pats ps tys locals bound st) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × ((KayoMap String KType) × HmState)), __out = .ret_hm_bind_pats __v ∧ __kayo_fn_hm_bind_pats_fuel __k ps tys locals bound st = .ok __v := by
  rw [hm_bind_pats_dispatch] at __h
  cases __r : __kayo_fn_hm_bind_pats_fuel __k ps tys locals bound st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_bind_pats_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (tys : (List KType)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_bind_pats (ε := ε) ps tys locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) =
      match __kayo_fn_hm_bind_pats_fuel __k ps tys locals bound st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_bind_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_bind_pats_dispatch]
  cases __kayo_fn_hm_bind_pats_fuel __k ps tys locals bound st <;> rfl

theorem hm_bind_pats_request_run (__k : Nat) (ps : (List KPat)) (tys : (List KType)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_bind_pats (ε := Empty) ps tys locals bound st) (runFuel kayo_hm_bind_field_pats_step __k) = __kayo_fn_hm_bind_pats_fuel __k ps tys locals bound st := by
  unfold KayoProg.run
  rw [hm_bind_pats_request_eval]
  cases __kayo_fn_hm_bind_pats_fuel __k ps tys locals bound st <;> rfl


end KayoSpec
