module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem elem_pattern_zero (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_elem_pattern_fuel 0 env e a whole acc s = .timeout := rfl

theorem elem_pattern_raw_succ (__k : Nat) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step (__k + 1) (.call_elem_pattern env e a whole acc s) =
      tagOutcome kayo_elem_patternOut.ret_elem_pattern (KayoProg.run (__kayo_body_elem_pattern env e a whole acc s) (runFuel kayo_elem_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elem_pattern env e a whole acc s) (runFuel kayo_elem_pattern_step __k) kayo_elem_patternOut.ret_elem_pattern

theorem elem_pattern_succ (__k : Nat) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_elem_pattern_fuel (__k + 1) env e a whole acc s = KayoProg.run (__kayo_body_elem_pattern env e a whole acc s) (runFuel kayo_elem_pattern_step __k) := by
  unfold __kayo_fn_elem_pattern_fuel
  rw [elem_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_elem_pattern env e a whole acc s) (runFuel kayo_elem_pattern_step __k) <;> rfl

theorem elem_pattern_dispatch (__k : Nat) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step __k (.call_elem_pattern env e a whole acc s) = tagOutcome kayo_elem_patternOut.ret_elem_pattern (__kayo_fn_elem_pattern_fuel __k env e a whole acc s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elem_pattern_raw_succ, elem_pattern_succ]

theorem elem_pattern_return_tag (__k : Nat) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) (__out : kayo_elem_patternOut)
    (__h : runFuel kayo_elem_pattern_step __k (.call_elem_pattern env e a whole acc s) = .ok __out) :
    ∃ __v : (Except String ((KayoMap String KType) × Elab)), __out = .ret_elem_pattern __v ∧ __kayo_fn_elem_pattern_fuel __k env e a whole acc s = .ok __v := by
  rw [elem_pattern_dispatch] at __h
  cases __r : __kayo_fn_elem_pattern_fuel __k env e a whole acc s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elem_pattern_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elem_pattern (ε := ε) env e a whole acc s) (runFuel kayo_elem_pattern_step __k) =
      match __kayo_fn_elem_pattern_fuel __k env e a whole acc s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elem_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elem_pattern_dispatch]
  cases __kayo_fn_elem_pattern_fuel __k env e a whole acc s <;> rfl

theorem elem_pattern_request_run (__k : Nat) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elem_pattern (ε := Empty) env e a whole acc s) (runFuel kayo_elem_pattern_step __k) = __kayo_fn_elem_pattern_fuel __k env e a whole acc s := by
  unfold KayoProg.run
  rw [elem_pattern_request_eval]
  cases __kayo_fn_elem_pattern_fuel __k env e a whole acc s <;> rfl


theorem elem_patterns_zero (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_elem_patterns_fuel 0 env es a whole acc s = .timeout := rfl

theorem elem_patterns_raw_succ (__k : Nat) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step (__k + 1) (.call_elem_patterns env es a whole acc s) =
      tagOutcome kayo_elem_patternOut.ret_elem_patterns (KayoProg.run (__kayo_body_elem_patterns env es a whole acc s) (runFuel kayo_elem_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elem_patterns env es a whole acc s) (runFuel kayo_elem_pattern_step __k) kayo_elem_patternOut.ret_elem_patterns

theorem elem_patterns_succ (__k : Nat) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_elem_patterns_fuel (__k + 1) env es a whole acc s = KayoProg.run (__kayo_body_elem_patterns env es a whole acc s) (runFuel kayo_elem_pattern_step __k) := by
  unfold __kayo_fn_elem_patterns_fuel
  rw [elem_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_elem_patterns env es a whole acc s) (runFuel kayo_elem_pattern_step __k) <;> rfl

theorem elem_patterns_dispatch (__k : Nat) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step __k (.call_elem_patterns env es a whole acc s) = tagOutcome kayo_elem_patternOut.ret_elem_patterns (__kayo_fn_elem_patterns_fuel __k env es a whole acc s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elem_patterns_raw_succ, elem_patterns_succ]

theorem elem_patterns_return_tag (__k : Nat) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) (__out : kayo_elem_patternOut)
    (__h : runFuel kayo_elem_pattern_step __k (.call_elem_patterns env es a whole acc s) = .ok __out) :
    ∃ __v : (Except String ((KayoMap String KType) × Elab)), __out = .ret_elem_patterns __v ∧ __kayo_fn_elem_patterns_fuel __k env es a whole acc s = .ok __v := by
  rw [elem_patterns_dispatch] at __h
  cases __r : __kayo_fn_elem_patterns_fuel __k env es a whole acc s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elem_patterns_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elem_patterns (ε := ε) env es a whole acc s) (runFuel kayo_elem_pattern_step __k) =
      match __kayo_fn_elem_patterns_fuel __k env es a whole acc s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elem_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elem_patterns_dispatch]
  cases __kayo_fn_elem_patterns_fuel __k env es a whole acc s <;> rfl

theorem elem_patterns_request_run (__k : Nat) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elem_patterns (ε := Empty) env es a whole acc s) (runFuel kayo_elem_pattern_step __k) = __kayo_fn_elem_patterns_fuel __k env es a whole acc s := by
  unfold KayoProg.run
  rw [elem_patterns_request_eval]
  cases __kayo_fn_elem_patterns_fuel __k env es a whole acc s <;> rfl


theorem field_pattern_zero (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_field_pattern_fuel 0 env f ds acc s = .timeout := rfl

theorem field_pattern_raw_succ (__k : Nat) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step (__k + 1) (.call_field_pattern env f ds acc s) =
      tagOutcome kayo_elem_patternOut.ret_field_pattern (KayoProg.run (__kayo_body_field_pattern env f ds acc s) (runFuel kayo_elem_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_field_pattern env f ds acc s) (runFuel kayo_elem_pattern_step __k) kayo_elem_patternOut.ret_field_pattern

theorem field_pattern_succ (__k : Nat) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_field_pattern_fuel (__k + 1) env f ds acc s = KayoProg.run (__kayo_body_field_pattern env f ds acc s) (runFuel kayo_elem_pattern_step __k) := by
  unfold __kayo_fn_field_pattern_fuel
  rw [field_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_field_pattern env f ds acc s) (runFuel kayo_elem_pattern_step __k) <;> rfl

theorem field_pattern_dispatch (__k : Nat) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step __k (.call_field_pattern env f ds acc s) = tagOutcome kayo_elem_patternOut.ret_field_pattern (__kayo_fn_field_pattern_fuel __k env f ds acc s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [field_pattern_raw_succ, field_pattern_succ]

theorem field_pattern_return_tag (__k : Nat) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) (__out : kayo_elem_patternOut)
    (__h : runFuel kayo_elem_pattern_step __k (.call_field_pattern env f ds acc s) = .ok __out) :
    ∃ __v : (Except String ((KayoMap String KType) × Elab)), __out = .ret_field_pattern __v ∧ __kayo_fn_field_pattern_fuel __k env f ds acc s = .ok __v := by
  rw [field_pattern_dispatch] at __h
  cases __r : __kayo_fn_field_pattern_fuel __k env f ds acc s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem field_pattern_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_field_pattern (ε := ε) env f ds acc s) (runFuel kayo_elem_pattern_step __k) =
      match __kayo_fn_field_pattern_fuel __k env f ds acc s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_field_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, field_pattern_dispatch]
  cases __kayo_fn_field_pattern_fuel __k env f ds acc s <;> rfl

theorem field_pattern_request_run (__k : Nat) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.run (__kayo_req_field_pattern (ε := Empty) env f ds acc s) (runFuel kayo_elem_pattern_step __k) = __kayo_fn_field_pattern_fuel __k env f ds acc s := by
  unfold KayoProg.run
  rw [field_pattern_request_eval]
  cases __kayo_fn_field_pattern_fuel __k env f ds acc s <;> rfl


theorem field_patterns_zero (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_field_patterns_fuel 0 env fs ds acc s = .timeout := rfl

theorem field_patterns_raw_succ (__k : Nat) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step (__k + 1) (.call_field_patterns env fs ds acc s) =
      tagOutcome kayo_elem_patternOut.ret_field_patterns (KayoProg.run (__kayo_body_field_patterns env fs ds acc s) (runFuel kayo_elem_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_field_patterns env fs ds acc s) (runFuel kayo_elem_pattern_step __k) kayo_elem_patternOut.ret_field_patterns

theorem field_patterns_succ (__k : Nat) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_field_patterns_fuel (__k + 1) env fs ds acc s = KayoProg.run (__kayo_body_field_patterns env fs ds acc s) (runFuel kayo_elem_pattern_step __k) := by
  unfold __kayo_fn_field_patterns_fuel
  rw [field_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_field_patterns env fs ds acc s) (runFuel kayo_elem_pattern_step __k) <;> rfl

theorem field_patterns_dispatch (__k : Nat) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step __k (.call_field_patterns env fs ds acc s) = tagOutcome kayo_elem_patternOut.ret_field_patterns (__kayo_fn_field_patterns_fuel __k env fs ds acc s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [field_patterns_raw_succ, field_patterns_succ]

theorem field_patterns_return_tag (__k : Nat) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) (__out : kayo_elem_patternOut)
    (__h : runFuel kayo_elem_pattern_step __k (.call_field_patterns env fs ds acc s) = .ok __out) :
    ∃ __v : (Except String ((KayoMap String KType) × Elab)), __out = .ret_field_patterns __v ∧ __kayo_fn_field_patterns_fuel __k env fs ds acc s = .ok __v := by
  rw [field_patterns_dispatch] at __h
  cases __r : __kayo_fn_field_patterns_fuel __k env fs ds acc s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem field_patterns_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_field_patterns (ε := ε) env fs ds acc s) (runFuel kayo_elem_pattern_step __k) =
      match __kayo_fn_field_patterns_fuel __k env fs ds acc s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_field_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, field_patterns_dispatch]
  cases __kayo_fn_field_patterns_fuel __k env fs ds acc s <;> rfl

theorem field_patterns_request_run (__k : Nat) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.run (__kayo_req_field_patterns (ε := Empty) env fs ds acc s) (runFuel kayo_elem_pattern_step __k) = __kayo_fn_field_patterns_fuel __k env fs ds acc s := by
  unfold KayoProg.run
  rw [field_patterns_request_eval]
  cases __kayo_fn_field_patterns_fuel __k env fs ds acc s <;> rfl


theorem pattern_zero (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) :
    __kayo_fn_pattern_fuel 0 env p t acc s0 = .timeout := rfl

theorem pattern_raw_succ (__k : Nat) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) :
    runFuel kayo_elem_pattern_step (__k + 1) (.call_pattern env p t acc s0) =
      tagOutcome kayo_elem_patternOut.ret_pattern (KayoProg.run (__kayo_body_pattern env p t acc s0) (runFuel kayo_elem_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pattern env p t acc s0) (runFuel kayo_elem_pattern_step __k) kayo_elem_patternOut.ret_pattern

theorem pattern_succ (__k : Nat) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) :
    __kayo_fn_pattern_fuel (__k + 1) env p t acc s0 = KayoProg.run (__kayo_body_pattern env p t acc s0) (runFuel kayo_elem_pattern_step __k) := by
  unfold __kayo_fn_pattern_fuel
  rw [pattern_raw_succ]
  cases KayoProg.run (__kayo_body_pattern env p t acc s0) (runFuel kayo_elem_pattern_step __k) <;> rfl

theorem pattern_dispatch (__k : Nat) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) :
    runFuel kayo_elem_pattern_step __k (.call_pattern env p t acc s0) = tagOutcome kayo_elem_patternOut.ret_pattern (__kayo_fn_pattern_fuel __k env p t acc s0) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pattern_raw_succ, pattern_succ]

theorem pattern_return_tag (__k : Nat) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) (__out : kayo_elem_patternOut)
    (__h : runFuel kayo_elem_pattern_step __k (.call_pattern env p t acc s0) = .ok __out) :
    ∃ __v : (Except String ((KayoMap String KType) × Elab)), __out = .ret_pattern __v ∧ __kayo_fn_pattern_fuel __k env p t acc s0 = .ok __v := by
  rw [pattern_dispatch] at __h
  cases __r : __kayo_fn_pattern_fuel __k env p t acc s0 <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pattern_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) :
    KayoProg.eval (__kayo_req_pattern (ε := ε) env p t acc s0) (runFuel kayo_elem_pattern_step __k) =
      match __kayo_fn_pattern_fuel __k env p t acc s0 with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pattern_dispatch]
  cases __kayo_fn_pattern_fuel __k env p t acc s0 <;> rfl

theorem pattern_request_run (__k : Nat) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) :
    KayoProg.run (__kayo_req_pattern (ε := Empty) env p t acc s0) (runFuel kayo_elem_pattern_step __k) = __kayo_fn_pattern_fuel __k env p t acc s0 := by
  unfold KayoProg.run
  rw [pattern_request_eval]
  cases __kayo_fn_pattern_fuel __k env p t acc s0 <;> rfl


theorem patterns_zero (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_patterns_fuel 0 env ps ts code acc s = .timeout := rfl

theorem patterns_raw_succ (__k : Nat) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step (__k + 1) (.call_patterns env ps ts code acc s) =
      tagOutcome kayo_elem_patternOut.ret_patterns (KayoProg.run (__kayo_body_patterns env ps ts code acc s) (runFuel kayo_elem_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_patterns env ps ts code acc s) (runFuel kayo_elem_pattern_step __k) kayo_elem_patternOut.ret_patterns

theorem patterns_succ (__k : Nat) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) :
    __kayo_fn_patterns_fuel (__k + 1) env ps ts code acc s = KayoProg.run (__kayo_body_patterns env ps ts code acc s) (runFuel kayo_elem_pattern_step __k) := by
  unfold __kayo_fn_patterns_fuel
  rw [patterns_raw_succ]
  cases KayoProg.run (__kayo_body_patterns env ps ts code acc s) (runFuel kayo_elem_pattern_step __k) <;> rfl

theorem patterns_dispatch (__k : Nat) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) :
    runFuel kayo_elem_pattern_step __k (.call_patterns env ps ts code acc s) = tagOutcome kayo_elem_patternOut.ret_patterns (__kayo_fn_patterns_fuel __k env ps ts code acc s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [patterns_raw_succ, patterns_succ]

theorem patterns_return_tag (__k : Nat) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) (__out : kayo_elem_patternOut)
    (__h : runFuel kayo_elem_pattern_step __k (.call_patterns env ps ts code acc s) = .ok __out) :
    ∃ __v : (Except String ((KayoMap String KType) × Elab)), __out = .ret_patterns __v ∧ __kayo_fn_patterns_fuel __k env ps ts code acc s = .ok __v := by
  rw [patterns_dispatch] at __h
  cases __r : __kayo_fn_patterns_fuel __k env ps ts code acc s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem patterns_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_patterns (ε := ε) env ps ts code acc s) (runFuel kayo_elem_pattern_step __k) =
      match __kayo_fn_patterns_fuel __k env ps ts code acc s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, patterns_dispatch]
  cases __kayo_fn_patterns_fuel __k env ps ts code acc s <;> rfl

theorem patterns_request_run (__k : Nat) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) :
    KayoProg.run (__kayo_req_patterns (ε := Empty) env ps ts code acc s) (runFuel kayo_elem_pattern_step __k) = __kayo_fn_patterns_fuel __k env ps ts code acc s := by
  unfold KayoProg.run
  rw [patterns_request_eval]
  cases __kayo_fn_patterns_fuel __k env ps ts code acc s <;> rfl


end KayoSpec
