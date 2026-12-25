module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem check_shape_zero (p : KPat) (whole : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_shape_fuel 0 p whole env locals = .timeout := rfl

theorem check_shape_raw_succ (__k : Nat) (p : KPat) (whole : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step (__k + 1) (.call_check_shape p whole env locals) =
      tagOutcome kayo_check_shapeOut.ret_check_shape (KayoProg.run (__kayo_body_check_shape p whole env locals) (runFuel kayo_check_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_shape p whole env locals) (runFuel kayo_check_shape_step __k) kayo_check_shapeOut.ret_check_shape

theorem check_shape_succ (__k : Nat) (p : KPat) (whole : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_shape_fuel (__k + 1) p whole env locals = KayoProg.run (__kayo_body_check_shape p whole env locals) (runFuel kayo_check_shape_step __k) := by
  unfold __kayo_fn_check_shape_fuel
  rw [check_shape_raw_succ]
  cases KayoProg.run (__kayo_body_check_shape p whole env locals) (runFuel kayo_check_shape_step __k) <;> rfl

theorem check_shape_dispatch (__k : Nat) (p : KPat) (whole : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step __k (.call_check_shape p whole env locals) = tagOutcome kayo_check_shapeOut.ret_check_shape (__kayo_fn_check_shape_fuel __k p whole env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_shape_raw_succ, check_shape_succ]

theorem check_shape_return_tag (__k : Nat) (p : KPat) (whole : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_check_shapeOut)
    (__h : runFuel kayo_check_shape_step __k (.call_check_shape p whole env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_check_shape __v ∧ __kayo_fn_check_shape_fuel __k p whole env locals = .ok __v := by
  rw [check_shape_dispatch] at __h
  cases __r : __kayo_fn_check_shape_fuel __k p whole env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_shape_request_eval {ε : Type} (__k : Nat) (p : KPat) (whole : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_shape (ε := ε) p whole env locals) (runFuel kayo_check_shape_step __k) =
      match __kayo_fn_check_shape_fuel __k p whole env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_shape_dispatch]
  cases __kayo_fn_check_shape_fuel __k p whole env locals <;> rfl

theorem check_shape_request_run (__k : Nat) (p : KPat) (whole : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_shape (ε := Empty) p whole env locals) (runFuel kayo_check_shape_step __k) = __kayo_fn_check_shape_fuel __k p whole env locals := by
  unfold KayoProg.run
  rw [check_shape_request_eval]
  cases __kayo_fn_check_shape_fuel __k p whole env locals <;> rfl


theorem check_variant_shape_zero (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_variant_shape_fuel 0 p name vs subst env locals = .timeout := rfl

theorem check_variant_shape_raw_succ (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step (__k + 1) (.call_check_variant_shape p name vs subst env locals) =
      tagOutcome kayo_check_shapeOut.ret_check_variant_shape (KayoProg.run (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_check_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_check_shape_step __k) kayo_check_shapeOut.ret_check_variant_shape

theorem check_variant_shape_succ (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_variant_shape_fuel (__k + 1) p name vs subst env locals = KayoProg.run (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_check_shape_step __k) := by
  unfold __kayo_fn_check_variant_shape_fuel
  rw [check_variant_shape_raw_succ]
  cases KayoProg.run (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_check_shape_step __k) <;> rfl

theorem check_variant_shape_dispatch (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step __k (.call_check_variant_shape p name vs subst env locals) = tagOutcome kayo_check_shapeOut.ret_check_variant_shape (__kayo_fn_check_variant_shape_fuel __k p name vs subst env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_variant_shape_raw_succ, check_variant_shape_succ]

theorem check_variant_shape_return_tag (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_check_shapeOut)
    (__h : runFuel kayo_check_shape_step __k (.call_check_variant_shape p name vs subst env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_check_variant_shape __v ∧ __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals = .ok __v := by
  rw [check_variant_shape_dispatch] at __h
  cases __r : __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_variant_shape_request_eval {ε : Type} (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_variant_shape (ε := ε) p name vs subst env locals) (runFuel kayo_check_shape_step __k) =
      match __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_variant_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_variant_shape_dispatch]
  cases __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals <;> rfl

theorem check_variant_shape_request_run (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_variant_shape (ε := Empty) p name vs subst env locals) (runFuel kayo_check_shape_step __k) = __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals := by
  unfold KayoProg.run
  rw [check_variant_shape_request_eval]
  cases __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals <;> rfl


theorem shape_fields_zero (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_fuel 0 fs ds env locals = .timeout := rfl

theorem shape_fields_raw_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step (__k + 1) (.call_shape_fields fs ds env locals) =
      tagOutcome kayo_check_shapeOut.ret_shape_fields (KayoProg.run (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_check_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_check_shape_step __k) kayo_check_shapeOut.ret_shape_fields

theorem shape_fields_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_fuel (__k + 1) fs ds env locals = KayoProg.run (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_check_shape_step __k) := by
  unfold __kayo_fn_shape_fields_fuel
  rw [shape_fields_raw_succ]
  cases KayoProg.run (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_check_shape_step __k) <;> rfl

theorem shape_fields_dispatch (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step __k (.call_shape_fields fs ds env locals) = tagOutcome kayo_check_shapeOut.ret_shape_fields (__kayo_fn_shape_fields_fuel __k fs ds env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_fields_raw_succ, shape_fields_succ]

theorem shape_fields_return_tag (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_check_shapeOut)
    (__h : runFuel kayo_check_shape_step __k (.call_shape_fields fs ds env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_fields __v ∧ __kayo_fn_shape_fields_fuel __k fs ds env locals = .ok __v := by
  rw [shape_fields_dispatch] at __h
  cases __r : __kayo_fn_shape_fields_fuel __k fs ds env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_fields_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_shape_fields (ε := ε) fs ds env locals) (runFuel kayo_check_shape_step __k) =
      match __kayo_fn_shape_fields_fuel __k fs ds env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_fields_dispatch]
  cases __kayo_fn_shape_fields_fuel __k fs ds env locals <;> rfl

theorem shape_fields_request_run (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_shape_fields (ε := Empty) fs ds env locals) (runFuel kayo_check_shape_step __k) = __kayo_fn_shape_fields_fuel __k fs ds env locals := by
  unfold KayoProg.run
  rw [shape_fields_request_eval]
  cases __kayo_fn_shape_fields_fuel __k fs ds env locals <;> rfl


theorem shape_fields_inner_zero (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_inner_fuel 0 fs ds env locals = .timeout := rfl

theorem shape_fields_inner_raw_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step (__k + 1) (.call_shape_fields_inner fs ds env locals) =
      tagOutcome kayo_check_shapeOut.ret_shape_fields_inner (KayoProg.run (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_check_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_check_shape_step __k) kayo_check_shapeOut.ret_shape_fields_inner

theorem shape_fields_inner_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_inner_fuel (__k + 1) fs ds env locals = KayoProg.run (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_check_shape_step __k) := by
  unfold __kayo_fn_shape_fields_inner_fuel
  rw [shape_fields_inner_raw_succ]
  cases KayoProg.run (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_check_shape_step __k) <;> rfl

theorem shape_fields_inner_dispatch (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step __k (.call_shape_fields_inner fs ds env locals) = tagOutcome kayo_check_shapeOut.ret_shape_fields_inner (__kayo_fn_shape_fields_inner_fuel __k fs ds env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_fields_inner_raw_succ, shape_fields_inner_succ]

theorem shape_fields_inner_return_tag (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_check_shapeOut)
    (__h : runFuel kayo_check_shape_step __k (.call_shape_fields_inner fs ds env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_fields_inner __v ∧ __kayo_fn_shape_fields_inner_fuel __k fs ds env locals = .ok __v := by
  rw [shape_fields_inner_dispatch] at __h
  cases __r : __kayo_fn_shape_fields_inner_fuel __k fs ds env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_fields_inner_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_shape_fields_inner (ε := ε) fs ds env locals) (runFuel kayo_check_shape_step __k) =
      match __kayo_fn_shape_fields_inner_fuel __k fs ds env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_fields_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_fields_inner_dispatch]
  cases __kayo_fn_shape_fields_inner_fuel __k fs ds env locals <;> rfl

theorem shape_fields_inner_request_run (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_shape_fields_inner (ε := Empty) fs ds env locals) (runFuel kayo_check_shape_step __k) = __kayo_fn_shape_fields_inner_fuel __k fs ds env locals := by
  unfold KayoProg.run
  rw [shape_fields_inner_request_eval]
  cases __kayo_fn_shape_fields_inner_fuel __k fs ds env locals <;> rfl


theorem shape_items_zero (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    __kayo_fn_shape_items_fuel 0 ps ts env locals code = .timeout := rfl

theorem shape_items_raw_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    runFuel kayo_check_shape_step (__k + 1) (.call_shape_items ps ts env locals code) =
      tagOutcome kayo_check_shapeOut.ret_shape_items (KayoProg.run (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_check_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_check_shape_step __k) kayo_check_shapeOut.ret_shape_items

theorem shape_items_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    __kayo_fn_shape_items_fuel (__k + 1) ps ts env locals code = KayoProg.run (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_check_shape_step __k) := by
  unfold __kayo_fn_shape_items_fuel
  rw [shape_items_raw_succ]
  cases KayoProg.run (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_check_shape_step __k) <;> rfl

theorem shape_items_dispatch (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    runFuel kayo_check_shape_step __k (.call_shape_items ps ts env locals code) = tagOutcome kayo_check_shapeOut.ret_shape_items (__kayo_fn_shape_items_fuel __k ps ts env locals code) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_items_raw_succ, shape_items_succ]

theorem shape_items_return_tag (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) (__out : kayo_check_shapeOut)
    (__h : runFuel kayo_check_shape_step __k (.call_shape_items ps ts env locals code) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_items __v ∧ __kayo_fn_shape_items_fuel __k ps ts env locals code = .ok __v := by
  rw [shape_items_dispatch] at __h
  cases __r : __kayo_fn_shape_items_fuel __k ps ts env locals code <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_items_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    KayoProg.eval (__kayo_req_shape_items (ε := ε) ps ts env locals code) (runFuel kayo_check_shape_step __k) =
      match __kayo_fn_shape_items_fuel __k ps ts env locals code with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_items_dispatch]
  cases __kayo_fn_shape_items_fuel __k ps ts env locals code <;> rfl

theorem shape_items_request_run (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    KayoProg.run (__kayo_req_shape_items (ε := Empty) ps ts env locals code) (runFuel kayo_check_shape_step __k) = __kayo_fn_shape_items_fuel __k ps ts env locals code := by
  unfold KayoProg.run
  rw [shape_items_request_eval]
  cases __kayo_fn_shape_items_fuel __k ps ts env locals code <;> rfl


theorem shape_list_zero (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_list_fuel 0 es t env locals = .timeout := rfl

theorem shape_list_raw_succ (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step (__k + 1) (.call_shape_list es t env locals) =
      tagOutcome kayo_check_shapeOut.ret_shape_list (KayoProg.run (__kayo_body_shape_list es t env locals) (runFuel kayo_check_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_list es t env locals) (runFuel kayo_check_shape_step __k) kayo_check_shapeOut.ret_shape_list

theorem shape_list_succ (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_list_fuel (__k + 1) es t env locals = KayoProg.run (__kayo_body_shape_list es t env locals) (runFuel kayo_check_shape_step __k) := by
  unfold __kayo_fn_shape_list_fuel
  rw [shape_list_raw_succ]
  cases KayoProg.run (__kayo_body_shape_list es t env locals) (runFuel kayo_check_shape_step __k) <;> rfl

theorem shape_list_dispatch (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_check_shape_step __k (.call_shape_list es t env locals) = tagOutcome kayo_check_shapeOut.ret_shape_list (__kayo_fn_shape_list_fuel __k es t env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_list_raw_succ, shape_list_succ]

theorem shape_list_return_tag (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_check_shapeOut)
    (__h : runFuel kayo_check_shape_step __k (.call_shape_list es t env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_list __v ∧ __kayo_fn_shape_list_fuel __k es t env locals = .ok __v := by
  rw [shape_list_dispatch] at __h
  cases __r : __kayo_fn_shape_list_fuel __k es t env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_list_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_shape_list (ε := ε) es t env locals) (runFuel kayo_check_shape_step __k) =
      match __kayo_fn_shape_list_fuel __k es t env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_list_dispatch]
  cases __kayo_fn_shape_list_fuel __k es t env locals <;> rfl

theorem shape_list_request_run (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_shape_list (ε := Empty) es t env locals) (runFuel kayo_check_shape_step __k) = __kayo_fn_shape_list_fuel __k es t env locals := by
  unfold KayoProg.run
  rw [shape_list_request_eval]
  cases __kayo_fn_shape_list_fuel __k es t env locals <;> rfl


end KayoSpec
