module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem match_bit_fields_zero (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    __kayo_fn_match_bit_fields_fuel 0 bs rem raw w env = .timeout := rfl

theorem match_bit_fields_raw_succ (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step (__k + 1) (.call_match_bit_fields bs rem raw w env) =
      tagOutcome kayo_match_bit_fieldsOut.ret_match_bit_fields (KayoProg.run (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_bit_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_bit_fields_step __k) kayo_match_bit_fieldsOut.ret_match_bit_fields

theorem match_bit_fields_succ (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    __kayo_fn_match_bit_fields_fuel (__k + 1) bs rem raw w env = KayoProg.run (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_bit_fields_step __k) := by
  unfold __kayo_fn_match_bit_fields_fuel
  rw [match_bit_fields_raw_succ]
  cases KayoProg.run (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_bit_fields_step __k) <;> rfl

theorem match_bit_fields_dispatch (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step __k (.call_match_bit_fields bs rem raw w env) = tagOutcome kayo_match_bit_fieldsOut.ret_match_bit_fields (__kayo_fn_match_bit_fields_fuel __k bs rem raw w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_bit_fields_raw_succ, match_bit_fields_succ]

theorem match_bit_fields_return_tag (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) (__out : kayo_match_bit_fieldsOut)
    (__h : runFuel kayo_match_bit_fields_step __k (.call_match_bit_fields bs rem raw w env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_bit_fields __v ∧ __kayo_fn_match_bit_fields_fuel __k bs rem raw w env = .ok __v := by
  rw [match_bit_fields_dispatch] at __h
  cases __r : __kayo_fn_match_bit_fields_fuel __k bs rem raw w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_bit_fields_request_eval {ε : Type} (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_bit_fields (ε := ε) bs rem raw w env) (runFuel kayo_match_bit_fields_step __k) =
      match __kayo_fn_match_bit_fields_fuel __k bs rem raw w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_bit_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_bit_fields_dispatch]
  cases __kayo_fn_match_bit_fields_fuel __k bs rem raw w env <;> rfl

theorem match_bit_fields_request_run (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_bit_fields (ε := Empty) bs rem raw w env) (runFuel kayo_match_bit_fields_step __k) = __kayo_fn_match_bit_fields_fuel __k bs rem raw w env := by
  unfold KayoProg.run
  rw [match_bit_fields_request_eval]
  cases __kayo_fn_match_bit_fields_fuel __k bs rem raw w env <;> rfl


theorem match_field_pats_zero (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_field_pats_fuel 0 fps fs env = .timeout := rfl

theorem match_field_pats_raw_succ (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step (__k + 1) (.call_match_field_pats fps fs env) =
      tagOutcome kayo_match_bit_fieldsOut.ret_match_field_pats (KayoProg.run (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_bit_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_bit_fields_step __k) kayo_match_bit_fieldsOut.ret_match_field_pats

theorem match_field_pats_succ (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_field_pats_fuel (__k + 1) fps fs env = KayoProg.run (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_bit_fields_step __k) := by
  unfold __kayo_fn_match_field_pats_fuel
  rw [match_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_bit_fields_step __k) <;> rfl

theorem match_field_pats_dispatch (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step __k (.call_match_field_pats fps fs env) = tagOutcome kayo_match_bit_fieldsOut.ret_match_field_pats (__kayo_fn_match_field_pats_fuel __k fps fs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_field_pats_raw_succ, match_field_pats_succ]

theorem match_field_pats_return_tag (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) (__out : kayo_match_bit_fieldsOut)
    (__h : runFuel kayo_match_bit_fields_step __k (.call_match_field_pats fps fs env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_field_pats __v ∧ __kayo_fn_match_field_pats_fuel __k fps fs env = .ok __v := by
  rw [match_field_pats_dispatch] at __h
  cases __r : __kayo_fn_match_field_pats_fuel __k fps fs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_field_pats_request_eval {ε : Type} (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_field_pats (ε := ε) fps fs env) (runFuel kayo_match_bit_fields_step __k) =
      match __kayo_fn_match_field_pats_fuel __k fps fs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_field_pats_dispatch]
  cases __kayo_fn_match_field_pats_fuel __k fps fs env <;> rfl

theorem match_field_pats_request_run (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_field_pats (ε := Empty) fps fs env) (runFuel kayo_match_bit_fields_step __k) = __kayo_fn_match_field_pats_fuel __k fps fs env := by
  unfold KayoProg.run
  rw [match_field_pats_request_eval]
  cases __kayo_fn_match_field_pats_fuel __k fps fs env <;> rfl


theorem match_list_pat_elems_zero (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_list_pat_elems_fuel 0 es vs env = .timeout := rfl

theorem match_list_pat_elems_raw_succ (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step (__k + 1) (.call_match_list_pat_elems es vs env) =
      tagOutcome kayo_match_bit_fieldsOut.ret_match_list_pat_elems (KayoProg.run (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_bit_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_bit_fields_step __k) kayo_match_bit_fieldsOut.ret_match_list_pat_elems

theorem match_list_pat_elems_succ (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_list_pat_elems_fuel (__k + 1) es vs env = KayoProg.run (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_bit_fields_step __k) := by
  unfold __kayo_fn_match_list_pat_elems_fuel
  rw [match_list_pat_elems_raw_succ]
  cases KayoProg.run (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_bit_fields_step __k) <;> rfl

theorem match_list_pat_elems_dispatch (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step __k (.call_match_list_pat_elems es vs env) = tagOutcome kayo_match_bit_fieldsOut.ret_match_list_pat_elems (__kayo_fn_match_list_pat_elems_fuel __k es vs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_list_pat_elems_raw_succ, match_list_pat_elems_succ]

theorem match_list_pat_elems_return_tag (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) (__out : kayo_match_bit_fieldsOut)
    (__h : runFuel kayo_match_bit_fields_step __k (.call_match_list_pat_elems es vs env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_list_pat_elems __v ∧ __kayo_fn_match_list_pat_elems_fuel __k es vs env = .ok __v := by
  rw [match_list_pat_elems_dispatch] at __h
  cases __r : __kayo_fn_match_list_pat_elems_fuel __k es vs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_list_pat_elems_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_list_pat_elems (ε := ε) es vs env) (runFuel kayo_match_bit_fields_step __k) =
      match __kayo_fn_match_list_pat_elems_fuel __k es vs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_list_pat_elems KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_list_pat_elems_dispatch]
  cases __kayo_fn_match_list_pat_elems_fuel __k es vs env <;> rfl

theorem match_list_pat_elems_request_run (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_list_pat_elems (ε := Empty) es vs env) (runFuel kayo_match_bit_fields_step __k) = __kayo_fn_match_list_pat_elems_fuel __k es vs env := by
  unfold KayoProg.run
  rw [match_list_pat_elems_request_eval]
  cases __kayo_fn_match_list_pat_elems_fuel __k es vs env <;> rfl


theorem match_pat_zero (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_fuel 0 pat val env = .timeout := rfl

theorem match_pat_raw_succ (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step (__k + 1) (.call_match_pat pat val env) =
      tagOutcome kayo_match_bit_fieldsOut.ret_match_pat (KayoProg.run (__kayo_body_match_pat pat val env) (runFuel kayo_match_bit_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_pat pat val env) (runFuel kayo_match_bit_fields_step __k) kayo_match_bit_fieldsOut.ret_match_pat

theorem match_pat_succ (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_fuel (__k + 1) pat val env = KayoProg.run (__kayo_body_match_pat pat val env) (runFuel kayo_match_bit_fields_step __k) := by
  unfold __kayo_fn_match_pat_fuel
  rw [match_pat_raw_succ]
  cases KayoProg.run (__kayo_body_match_pat pat val env) (runFuel kayo_match_bit_fields_step __k) <;> rfl

theorem match_pat_dispatch (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step __k (.call_match_pat pat val env) = tagOutcome kayo_match_bit_fieldsOut.ret_match_pat (__kayo_fn_match_pat_fuel __k pat val env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_pat_raw_succ, match_pat_succ]

theorem match_pat_return_tag (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) (__out : kayo_match_bit_fieldsOut)
    (__h : runFuel kayo_match_bit_fields_step __k (.call_match_pat pat val env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_pat __v ∧ __kayo_fn_match_pat_fuel __k pat val env = .ok __v := by
  rw [match_pat_dispatch] at __h
  cases __r : __kayo_fn_match_pat_fuel __k pat val env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_pat (ε := ε) pat val env) (runFuel kayo_match_bit_fields_step __k) =
      match __kayo_fn_match_pat_fuel __k pat val env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_pat_dispatch]
  cases __kayo_fn_match_pat_fuel __k pat val env <;> rfl

theorem match_pat_request_run (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_pat (ε := Empty) pat val env) (runFuel kayo_match_bit_fields_step __k) = __kayo_fn_match_pat_fuel __k pat val env := by
  unfold KayoProg.run
  rw [match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel __k pat val env <;> rfl


theorem match_pat_list_zero (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_list_fuel 0 ps vs env = .timeout := rfl

theorem match_pat_list_raw_succ (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step (__k + 1) (.call_match_pat_list ps vs env) =
      tagOutcome kayo_match_bit_fieldsOut.ret_match_pat_list (KayoProg.run (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_bit_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_bit_fields_step __k) kayo_match_bit_fieldsOut.ret_match_pat_list

theorem match_pat_list_succ (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_list_fuel (__k + 1) ps vs env = KayoProg.run (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_bit_fields_step __k) := by
  unfold __kayo_fn_match_pat_list_fuel
  rw [match_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_bit_fields_step __k) <;> rfl

theorem match_pat_list_dispatch (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step __k (.call_match_pat_list ps vs env) = tagOutcome kayo_match_bit_fieldsOut.ret_match_pat_list (__kayo_fn_match_pat_list_fuel __k ps vs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_pat_list_raw_succ, match_pat_list_succ]

theorem match_pat_list_return_tag (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) (__out : kayo_match_bit_fieldsOut)
    (__h : runFuel kayo_match_bit_fields_step __k (.call_match_pat_list ps vs env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_pat_list __v ∧ __kayo_fn_match_pat_list_fuel __k ps vs env = .ok __v := by
  rw [match_pat_list_dispatch] at __h
  cases __r : __kayo_fn_match_pat_list_fuel __k ps vs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_pat_list_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_pat_list (ε := ε) ps vs env) (runFuel kayo_match_bit_fields_step __k) =
      match __kayo_fn_match_pat_list_fuel __k ps vs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_pat_list_dispatch]
  cases __kayo_fn_match_pat_list_fuel __k ps vs env <;> rfl

theorem match_pat_list_request_run (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_pat_list (ε := Empty) ps vs env) (runFuel kayo_match_bit_fields_step __k) = __kayo_fn_match_pat_list_fuel __k ps vs env := by
  unfold KayoProg.run
  rw [match_pat_list_request_eval]
  cases __kayo_fn_match_pat_list_fuel __k ps vs env <;> rfl


theorem match_tuple_pat_zero (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_tuple_pat_fuel 0 ps val env = .timeout := rfl

theorem match_tuple_pat_raw_succ (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step (__k + 1) (.call_match_tuple_pat ps val env) =
      tagOutcome kayo_match_bit_fieldsOut.ret_match_tuple_pat (KayoProg.run (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_bit_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_bit_fields_step __k) kayo_match_bit_fieldsOut.ret_match_tuple_pat

theorem match_tuple_pat_succ (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_tuple_pat_fuel (__k + 1) ps val env = KayoProg.run (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_bit_fields_step __k) := by
  unfold __kayo_fn_match_tuple_pat_fuel
  rw [match_tuple_pat_raw_succ]
  cases KayoProg.run (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_bit_fields_step __k) <;> rfl

theorem match_tuple_pat_dispatch (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_bit_fields_step __k (.call_match_tuple_pat ps val env) = tagOutcome kayo_match_bit_fieldsOut.ret_match_tuple_pat (__kayo_fn_match_tuple_pat_fuel __k ps val env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_tuple_pat_raw_succ, match_tuple_pat_succ]

theorem match_tuple_pat_return_tag (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) (__out : kayo_match_bit_fieldsOut)
    (__h : runFuel kayo_match_bit_fields_step __k (.call_match_tuple_pat ps val env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_tuple_pat __v ∧ __kayo_fn_match_tuple_pat_fuel __k ps val env = .ok __v := by
  rw [match_tuple_pat_dispatch] at __h
  cases __r : __kayo_fn_match_tuple_pat_fuel __k ps val env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_tuple_pat_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_tuple_pat (ε := ε) ps val env) (runFuel kayo_match_bit_fields_step __k) =
      match __kayo_fn_match_tuple_pat_fuel __k ps val env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_tuple_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_tuple_pat_dispatch]
  cases __kayo_fn_match_tuple_pat_fuel __k ps val env <;> rfl

theorem match_tuple_pat_request_run (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_tuple_pat (ε := Empty) ps val env) (runFuel kayo_match_bit_fields_step __k) = __kayo_fn_match_tuple_pat_fuel __k ps val env := by
  unfold KayoProg.run
  rw [match_tuple_pat_request_eval]
  cases __kayo_fn_match_tuple_pat_fuel __k ps val env <;> rfl


end KayoSpec
