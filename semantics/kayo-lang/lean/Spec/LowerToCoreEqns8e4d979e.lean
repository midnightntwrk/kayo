module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec

theorem lower_field_pat_seq_zero (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) :
    __kayo_fn_lower_field_pat_seq_fuel 0 fs decls ps acc = .timeout := rfl

theorem lower_field_pat_seq_raw_succ (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) :
    runFuel kayo_lower_field_pat_seq_step (__k + 1) (.call_lower_field_pat_seq fs decls ps acc) =
      tagOutcome kayo_lower_field_pat_seqOut.ret_lower_field_pat_seq (KayoProg.run (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_field_pat_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_field_pat_seq_step __k) kayo_lower_field_pat_seqOut.ret_lower_field_pat_seq

theorem lower_field_pat_seq_succ (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) :
    __kayo_fn_lower_field_pat_seq_fuel (__k + 1) fs decls ps acc = KayoProg.run (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_field_pat_seq_step __k) := by
  unfold __kayo_fn_lower_field_pat_seq_fuel
  rw [lower_field_pat_seq_raw_succ]
  cases KayoProg.run (__kayo_body_lower_field_pat_seq fs decls ps acc) (runFuel kayo_lower_field_pat_seq_step __k) <;> rfl

theorem lower_field_pat_seq_dispatch (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) :
    runFuel kayo_lower_field_pat_seq_step __k (.call_lower_field_pat_seq fs decls ps acc) = tagOutcome kayo_lower_field_pat_seqOut.ret_lower_field_pat_seq (__kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_field_pat_seq_raw_succ, lower_field_pat_seq_succ]

theorem lower_field_pat_seq_return_tag (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) (__out : kayo_lower_field_pat_seqOut)
    (__h : runFuel kayo_lower_field_pat_seq_step __k (.call_lower_field_pat_seq fs decls ps acc) = .ok __out) :
    ∃ __v : (Except String ((List FieldPat) × PatScope)), __out = .ret_lower_field_pat_seq __v ∧ __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc = .ok __v := by
  rw [lower_field_pat_seq_dispatch] at __h
  cases __r : __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_field_pat_seq_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) :
    KayoProg.eval (__kayo_req_lower_field_pat_seq (ε := ε) fs decls ps acc) (runFuel kayo_lower_field_pat_seq_step __k) =
      match __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_field_pat_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_field_pat_seq_dispatch]
  cases __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc <;> rfl

theorem lower_field_pat_seq_request_run (__k : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) :
    KayoProg.run (__kayo_req_lower_field_pat_seq (ε := Empty) fs decls ps acc) (runFuel kayo_lower_field_pat_seq_step __k) = __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc := by
  unfold KayoProg.run
  rw [lower_field_pat_seq_request_eval]
  cases __kayo_fn_lower_field_pat_seq_fuel __k fs decls ps acc <;> rfl


theorem lower_field_pats_zero (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    __kayo_fn_lower_field_pats_fuel 0 fps decls ps = .timeout := rfl

theorem lower_field_pats_raw_succ (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step (__k + 1) (.call_lower_field_pats fps decls ps) =
      tagOutcome kayo_lower_field_pat_seqOut.ret_lower_field_pats (KayoProg.run (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_field_pat_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_field_pat_seq_step __k) kayo_lower_field_pat_seqOut.ret_lower_field_pats

theorem lower_field_pats_succ (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    __kayo_fn_lower_field_pats_fuel (__k + 1) fps decls ps = KayoProg.run (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_field_pat_seq_step __k) := by
  unfold __kayo_fn_lower_field_pats_fuel
  rw [lower_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_lower_field_pats fps decls ps) (runFuel kayo_lower_field_pat_seq_step __k) <;> rfl

theorem lower_field_pats_dispatch (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step __k (.call_lower_field_pats fps decls ps) = tagOutcome kayo_lower_field_pat_seqOut.ret_lower_field_pats (__kayo_fn_lower_field_pats_fuel __k fps decls ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_field_pats_raw_succ, lower_field_pats_succ]

theorem lower_field_pats_return_tag (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) (__out : kayo_lower_field_pat_seqOut)
    (__h : runFuel kayo_lower_field_pat_seq_step __k (.call_lower_field_pats fps decls ps) = .ok __out) :
    ∃ __v : (Except String ((List FieldPat) × PatScope)), __out = .ret_lower_field_pats __v ∧ __kayo_fn_lower_field_pats_fuel __k fps decls ps = .ok __v := by
  rw [lower_field_pats_dispatch] at __h
  cases __r : __kayo_fn_lower_field_pats_fuel __k fps decls ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_field_pats_request_eval {ε : Type} (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_field_pats (ε := ε) fps decls ps) (runFuel kayo_lower_field_pat_seq_step __k) =
      match __kayo_fn_lower_field_pats_fuel __k fps decls ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_field_pats_dispatch]
  cases __kayo_fn_lower_field_pats_fuel __k fps decls ps <;> rfl

theorem lower_field_pats_request_run (__k : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_field_pats (ε := Empty) fps decls ps) (runFuel kayo_lower_field_pat_seq_step __k) = __kayo_fn_lower_field_pats_fuel __k fps decls ps := by
  unfold KayoProg.run
  rw [lower_field_pats_request_eval]
  cases __kayo_fn_lower_field_pats_fuel __k fps decls ps <;> rfl


theorem lower_pat_in_zero (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_in_fuel 0 p hint ps = .timeout := rfl

theorem lower_pat_in_raw_succ (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step (__k + 1) (.call_lower_pat_in p hint ps) =
      tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_in (KayoProg.run (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_field_pat_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_field_pat_seq_step __k) kayo_lower_field_pat_seqOut.ret_lower_pat_in

theorem lower_pat_in_succ (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_in_fuel (__k + 1) p hint ps = KayoProg.run (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_field_pat_seq_step __k) := by
  unfold __kayo_fn_lower_pat_in_fuel
  rw [lower_pat_in_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_in p hint ps) (runFuel kayo_lower_field_pat_seq_step __k) <;> rfl

theorem lower_pat_in_dispatch (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_in p hint ps) = tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_in (__kayo_fn_lower_pat_in_fuel __k p hint ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_in_raw_succ, lower_pat_in_succ]

theorem lower_pat_in_return_tag (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) (__out : kayo_lower_field_pat_seqOut)
    (__h : runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_in p hint ps) = .ok __out) :
    ∃ __v : (Except String (CorePat × PatScope)), __out = .ret_lower_pat_in __v ∧ __kayo_fn_lower_pat_in_fuel __k p hint ps = .ok __v := by
  rw [lower_pat_in_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_in_fuel __k p hint ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_in_request_eval {ε : Type} (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_in (ε := ε) p hint ps) (runFuel kayo_lower_field_pat_seq_step __k) =
      match __kayo_fn_lower_pat_in_fuel __k p hint ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_in_dispatch]
  cases __kayo_fn_lower_pat_in_fuel __k p hint ps <;> rfl

theorem lower_pat_in_request_run (__k : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_in (ε := Empty) p hint ps) (runFuel kayo_lower_field_pat_seq_step __k) = __kayo_fn_lower_pat_in_fuel __k p hint ps := by
  unfold KayoProg.run
  rw [lower_pat_in_request_eval]
  cases __kayo_fn_lower_pat_in_fuel __k p hint ps <;> rfl


theorem lower_pat_list_zero (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_list_fuel 0 elems elem whole ps = .timeout := rfl

theorem lower_pat_list_raw_succ (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step (__k + 1) (.call_lower_pat_list elems elem whole ps) =
      tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_list (KayoProg.run (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_field_pat_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_field_pat_seq_step __k) kayo_lower_field_pat_seqOut.ret_lower_pat_list

theorem lower_pat_list_succ (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_list_fuel (__k + 1) elems elem whole ps = KayoProg.run (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_field_pat_seq_step __k) := by
  unfold __kayo_fn_lower_pat_list_fuel
  rw [lower_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_list elems elem whole ps) (runFuel kayo_lower_field_pat_seq_step __k) <;> rfl

theorem lower_pat_list_dispatch (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_list elems elem whole ps) = tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_list (__kayo_fn_lower_pat_list_fuel __k elems elem whole ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_list_raw_succ, lower_pat_list_succ]

theorem lower_pat_list_return_tag (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) (__out : kayo_lower_field_pat_seqOut)
    (__h : runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_list elems elem whole ps) = .ok __out) :
    ∃ __v : (Except String (CorePat × PatScope)), __out = .ret_lower_pat_list __v ∧ __kayo_fn_lower_pat_list_fuel __k elems elem whole ps = .ok __v := by
  rw [lower_pat_list_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_list_fuel __k elems elem whole ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_list_request_eval {ε : Type} (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_list (ε := ε) elems elem whole ps) (runFuel kayo_lower_field_pat_seq_step __k) =
      match __kayo_fn_lower_pat_list_fuel __k elems elem whole ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_list_dispatch]
  cases __kayo_fn_lower_pat_list_fuel __k elems elem whole ps <;> rfl

theorem lower_pat_list_request_run (__k : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_list (ε := Empty) elems elem whole ps) (runFuel kayo_lower_field_pat_seq_step __k) = __kayo_fn_lower_pat_list_fuel __k elems elem whole ps := by
  unfold KayoProg.run
  rw [lower_pat_list_request_eval]
  cases __kayo_fn_lower_pat_list_fuel __k elems elem whole ps <;> rfl


theorem lower_pat_seq_zero (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) :
    __kayo_fn_lower_pat_seq_fuel 0 items tys ps acc = .timeout := rfl

theorem lower_pat_seq_raw_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) :
    runFuel kayo_lower_field_pat_seq_step (__k + 1) (.call_lower_pat_seq items tys ps acc) =
      tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_seq (KayoProg.run (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_field_pat_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_field_pat_seq_step __k) kayo_lower_field_pat_seqOut.ret_lower_pat_seq

theorem lower_pat_seq_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) :
    __kayo_fn_lower_pat_seq_fuel (__k + 1) items tys ps acc = KayoProg.run (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_field_pat_seq_step __k) := by
  unfold __kayo_fn_lower_pat_seq_fuel
  rw [lower_pat_seq_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_seq items tys ps acc) (runFuel kayo_lower_field_pat_seq_step __k) <;> rfl

theorem lower_pat_seq_dispatch (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) :
    runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_seq items tys ps acc) = tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_seq (__kayo_fn_lower_pat_seq_fuel __k items tys ps acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_seq_raw_succ, lower_pat_seq_succ]

theorem lower_pat_seq_return_tag (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) (__out : kayo_lower_field_pat_seqOut)
    (__h : runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_seq items tys ps acc) = .ok __out) :
    ∃ __v : (Except String ((List CorePat) × PatScope)), __out = .ret_lower_pat_seq __v ∧ __kayo_fn_lower_pat_seq_fuel __k items tys ps acc = .ok __v := by
  rw [lower_pat_seq_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_seq_fuel __k items tys ps acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_seq_request_eval {ε : Type} (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) :
    KayoProg.eval (__kayo_req_lower_pat_seq (ε := ε) items tys ps acc) (runFuel kayo_lower_field_pat_seq_step __k) =
      match __kayo_fn_lower_pat_seq_fuel __k items tys ps acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_seq_dispatch]
  cases __kayo_fn_lower_pat_seq_fuel __k items tys ps acc <;> rfl

theorem lower_pat_seq_request_run (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) :
    KayoProg.run (__kayo_req_lower_pat_seq (ε := Empty) items tys ps acc) (runFuel kayo_lower_field_pat_seq_step __k) = __kayo_fn_lower_pat_seq_fuel __k items tys ps acc := by
  unfold KayoProg.run
  rw [lower_pat_seq_request_eval]
  cases __kayo_fn_lower_pat_seq_fuel __k items tys ps acc <;> rfl


theorem lower_pat_tuple_zero (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_tuple_fuel 0 items tys ps = .timeout := rfl

theorem lower_pat_tuple_raw_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step (__k + 1) (.call_lower_pat_tuple items tys ps) =
      tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_tuple (KayoProg.run (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_field_pat_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_field_pat_seq_step __k) kayo_lower_field_pat_seqOut.ret_lower_pat_tuple

theorem lower_pat_tuple_succ (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_tuple_fuel (__k + 1) items tys ps = KayoProg.run (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_field_pat_seq_step __k) := by
  unfold __kayo_fn_lower_pat_tuple_fuel
  rw [lower_pat_tuple_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_tuple items tys ps) (runFuel kayo_lower_field_pat_seq_step __k) <;> rfl

theorem lower_pat_tuple_dispatch (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_tuple items tys ps) = tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_tuple (__kayo_fn_lower_pat_tuple_fuel __k items tys ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_tuple_raw_succ, lower_pat_tuple_succ]

theorem lower_pat_tuple_return_tag (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (__out : kayo_lower_field_pat_seqOut)
    (__h : runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_tuple items tys ps) = .ok __out) :
    ∃ __v : (Except String (CorePat × PatScope)), __out = .ret_lower_pat_tuple __v ∧ __kayo_fn_lower_pat_tuple_fuel __k items tys ps = .ok __v := by
  rw [lower_pat_tuple_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_tuple_fuel __k items tys ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_tuple_request_eval {ε : Type} (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_tuple (ε := ε) items tys ps) (runFuel kayo_lower_field_pat_seq_step __k) =
      match __kayo_fn_lower_pat_tuple_fuel __k items tys ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_tuple KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_tuple_dispatch]
  cases __kayo_fn_lower_pat_tuple_fuel __k items tys ps <;> rfl

theorem lower_pat_tuple_request_run (__k : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_tuple (ε := Empty) items tys ps) (runFuel kayo_lower_field_pat_seq_step __k) = __kayo_fn_lower_pat_tuple_fuel __k items tys ps := by
  unfold KayoProg.run
  rw [lower_pat_tuple_request_eval]
  cases __kayo_fn_lower_pat_tuple_fuel __k items tys ps <;> rfl


theorem lower_pat_wrap_zero (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_wrap_fuel 0 tag items inner ps = .timeout := rfl

theorem lower_pat_wrap_raw_succ (__k : Nat) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step (__k + 1) (.call_lower_pat_wrap tag items inner ps) =
      tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_wrap (KayoProg.run (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_field_pat_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_field_pat_seq_step __k) kayo_lower_field_pat_seqOut.ret_lower_pat_wrap

theorem lower_pat_wrap_succ (__k : Nat) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) :
    __kayo_fn_lower_pat_wrap_fuel (__k + 1) tag items inner ps = KayoProg.run (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_field_pat_seq_step __k) := by
  unfold __kayo_fn_lower_pat_wrap_fuel
  rw [lower_pat_wrap_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pat_wrap tag items inner ps) (runFuel kayo_lower_field_pat_seq_step __k) <;> rfl

theorem lower_pat_wrap_dispatch (__k : Nat) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) :
    runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_wrap tag items inner ps) = tagOutcome kayo_lower_field_pat_seqOut.ret_lower_pat_wrap (__kayo_fn_lower_pat_wrap_fuel __k tag items inner ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pat_wrap_raw_succ, lower_pat_wrap_succ]

theorem lower_pat_wrap_return_tag (__k : Nat) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) (__out : kayo_lower_field_pat_seqOut)
    (__h : runFuel kayo_lower_field_pat_seq_step __k (.call_lower_pat_wrap tag items inner ps) = .ok __out) :
    ∃ __v : (Except String (CorePat × PatScope)), __out = .ret_lower_pat_wrap __v ∧ __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps = .ok __v := by
  rw [lower_pat_wrap_dispatch] at __h
  cases __r : __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pat_wrap_request_eval {ε : Type} (__k : Nat) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) :
    KayoProg.eval (__kayo_req_lower_pat_wrap (ε := ε) tag items inner ps) (runFuel kayo_lower_field_pat_seq_step __k) =
      match __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pat_wrap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pat_wrap_dispatch]
  cases __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps <;> rfl

theorem lower_pat_wrap_request_run (__k : Nat) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) :
    KayoProg.run (__kayo_req_lower_pat_wrap (ε := Empty) tag items inner ps) (runFuel kayo_lower_field_pat_seq_step __k) = __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps := by
  unfold KayoProg.run
  rw [lower_pat_wrap_request_eval]
  cases __kayo_fn_lower_pat_wrap_fuel __k tag items inner ps <;> rfl


end KayoSpec
