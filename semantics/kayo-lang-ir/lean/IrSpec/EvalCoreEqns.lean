module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem patterns_zero (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) :
    __kayo_fn_patterns_fuel 0 ps vs env = .timeout := rfl

theorem patterns_raw_succ (__k : Nat) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) :
    runFuel kayo_patterns_step (__k + 1) (.call_patterns ps vs env) =
      tagOutcome kayo_patternsOut.ret_patterns (KayoProg.run (__kayo_body_patterns ps vs env) (runFuel kayo_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_patterns ps vs env) (runFuel kayo_patterns_step __k) kayo_patternsOut.ret_patterns

theorem patterns_succ (__k : Nat) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) :
    __kayo_fn_patterns_fuel (__k + 1) ps vs env = KayoProg.run (__kayo_body_patterns ps vs env) (runFuel kayo_patterns_step __k) := by
  unfold __kayo_fn_patterns_fuel
  rw [patterns_raw_succ]
  cases KayoProg.run (__kayo_body_patterns ps vs env) (runFuel kayo_patterns_step __k) <;> rfl

theorem patterns_dispatch (__k : Nat) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) :
    runFuel kayo_patterns_step __k (.call_patterns ps vs env) = tagOutcome kayo_patternsOut.ret_patterns (__kayo_fn_patterns_fuel __k ps vs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [patterns_raw_succ, patterns_succ]

theorem patterns_return_tag (__k : Nat) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) (__out : kayo_patternsOut)
    (__h : runFuel kayo_patterns_step __k (.call_patterns ps vs env) = .ok __out) :
    ∃ __v : (Option Env), __out = .ret_patterns __v ∧ __kayo_fn_patterns_fuel __k ps vs env = .ok __v := by
  rw [patterns_dispatch] at __h
  cases __r : __kayo_fn_patterns_fuel __k ps vs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem patterns_request_eval {ε : Type} (__k : Nat) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) :
    KayoProg.eval (__kayo_req_patterns (ε := ε) ps vs env) (runFuel kayo_patterns_step __k) =
      match __kayo_fn_patterns_fuel __k ps vs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, patterns_dispatch]
  cases __kayo_fn_patterns_fuel __k ps vs env <;> rfl

theorem patterns_request_run (__k : Nat) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) :
    KayoProg.run (__kayo_req_patterns (ε := Empty) ps vs env) (runFuel kayo_patterns_step __k) = __kayo_fn_patterns_fuel __k ps vs env := by
  unfold KayoProg.run
  rw [patterns_request_eval]
  cases __kayo_fn_patterns_fuel __k ps vs env <;> rfl


theorem fields_match_zero (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) :
    __kayo_fn_fields_match_fuel 0 ps fs env = .timeout := rfl

theorem fields_match_raw_succ (__k : Nat) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) :
    runFuel kayo_patterns_step (__k + 1) (.call_fields_match ps fs env) =
      tagOutcome kayo_patternsOut.ret_fields_match (KayoProg.run (__kayo_body_fields_match ps fs env) (runFuel kayo_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fields_match ps fs env) (runFuel kayo_patterns_step __k) kayo_patternsOut.ret_fields_match

theorem fields_match_succ (__k : Nat) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) :
    __kayo_fn_fields_match_fuel (__k + 1) ps fs env = KayoProg.run (__kayo_body_fields_match ps fs env) (runFuel kayo_patterns_step __k) := by
  unfold __kayo_fn_fields_match_fuel
  rw [fields_match_raw_succ]
  cases KayoProg.run (__kayo_body_fields_match ps fs env) (runFuel kayo_patterns_step __k) <;> rfl

theorem fields_match_dispatch (__k : Nat) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) :
    runFuel kayo_patterns_step __k (.call_fields_match ps fs env) = tagOutcome kayo_patternsOut.ret_fields_match (__kayo_fn_fields_match_fuel __k ps fs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fields_match_raw_succ, fields_match_succ]

theorem fields_match_return_tag (__k : Nat) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) (__out : kayo_patternsOut)
    (__h : runFuel kayo_patterns_step __k (.call_fields_match ps fs env) = .ok __out) :
    ∃ __v : (Option Env), __out = .ret_fields_match __v ∧ __kayo_fn_fields_match_fuel __k ps fs env = .ok __v := by
  rw [fields_match_dispatch] at __h
  cases __r : __kayo_fn_fields_match_fuel __k ps fs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fields_match_request_eval {ε : Type} (__k : Nat) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) :
    KayoProg.eval (__kayo_req_fields_match (ε := ε) ps fs env) (runFuel kayo_patterns_step __k) =
      match __kayo_fn_fields_match_fuel __k ps fs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fields_match KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fields_match_dispatch]
  cases __kayo_fn_fields_match_fuel __k ps fs env <;> rfl

theorem fields_match_request_run (__k : Nat) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) :
    KayoProg.run (__kayo_req_fields_match (ε := Empty) ps fs env) (runFuel kayo_patterns_step __k) = __kayo_fn_fields_match_fuel __k ps fs env := by
  unfold KayoProg.run
  rw [fields_match_request_eval]
  cases __kayo_fn_fields_match_fuel __k ps fs env <;> rfl


theorem accepts_zero (p : CorePat) (x : CoreVal) (env : Env) :
    __kayo_fn_accepts_fuel 0 p x env = .timeout := rfl

theorem accepts_raw_succ (__k : Nat) (p : CorePat) (x : CoreVal) (env : Env) :
    runFuel kayo_patterns_step (__k + 1) (.call_accepts p x env) =
      tagOutcome kayo_patternsOut.ret_accepts (KayoProg.run (__kayo_body_accepts p x env) (runFuel kayo_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_accepts p x env) (runFuel kayo_patterns_step __k) kayo_patternsOut.ret_accepts

theorem accepts_succ (__k : Nat) (p : CorePat) (x : CoreVal) (env : Env) :
    __kayo_fn_accepts_fuel (__k + 1) p x env = KayoProg.run (__kayo_body_accepts p x env) (runFuel kayo_patterns_step __k) := by
  unfold __kayo_fn_accepts_fuel
  rw [accepts_raw_succ]
  cases KayoProg.run (__kayo_body_accepts p x env) (runFuel kayo_patterns_step __k) <;> rfl

theorem accepts_dispatch (__k : Nat) (p : CorePat) (x : CoreVal) (env : Env) :
    runFuel kayo_patterns_step __k (.call_accepts p x env) = tagOutcome kayo_patternsOut.ret_accepts (__kayo_fn_accepts_fuel __k p x env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [accepts_raw_succ, accepts_succ]

theorem accepts_return_tag (__k : Nat) (p : CorePat) (x : CoreVal) (env : Env) (__out : kayo_patternsOut)
    (__h : runFuel kayo_patterns_step __k (.call_accepts p x env) = .ok __out) :
    ∃ __v : (Option Env), __out = .ret_accepts __v ∧ __kayo_fn_accepts_fuel __k p x env = .ok __v := by
  rw [accepts_dispatch] at __h
  cases __r : __kayo_fn_accepts_fuel __k p x env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem accepts_request_eval {ε : Type} (__k : Nat) (p : CorePat) (x : CoreVal) (env : Env) :
    KayoProg.eval (__kayo_req_accepts (ε := ε) p x env) (runFuel kayo_patterns_step __k) =
      match __kayo_fn_accepts_fuel __k p x env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_accepts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, accepts_dispatch]
  cases __kayo_fn_accepts_fuel __k p x env <;> rfl

theorem accepts_request_run (__k : Nat) (p : CorePat) (x : CoreVal) (env : Env) :
    KayoProg.run (__kayo_req_accepts (ε := Empty) p x env) (runFuel kayo_patterns_step __k) = __kayo_fn_accepts_fuel __k p x env := by
  unfold KayoProg.run
  rw [accepts_request_eval]
  cases __kayo_fn_accepts_fuel __k p x env <;> rfl


theorem annotate_zero (t : CoreTy) (v : CoreVal) :
    __kayo_fn_annotate_fuel 0 t v = .timeout := rfl

theorem annotate_raw_succ (__k : Nat) (t : CoreTy) (v : CoreVal) :
    runFuel kayo_annotate_step (__k + 1) (.call_annotate t v) =
      tagOutcome kayo_annotateOut.ret_annotate (KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) kayo_annotateOut.ret_annotate

theorem annotate_succ (__k : Nat) (t : CoreTy) (v : CoreVal) :
    __kayo_fn_annotate_fuel (__k + 1) t v = KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) := by
  unfold __kayo_fn_annotate_fuel
  rw [annotate_raw_succ]
  cases KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) <;> rfl

theorem annotate_dispatch (__k : Nat) (t : CoreTy) (v : CoreVal) :
    runFuel kayo_annotate_step __k (.call_annotate t v) = tagOutcome kayo_annotateOut.ret_annotate (__kayo_fn_annotate_fuel __k t v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [annotate_raw_succ, annotate_succ]

theorem annotate_return_tag (__k : Nat) (t : CoreTy) (v : CoreVal) (__out : kayo_annotateOut)
    (__h : runFuel kayo_annotate_step __k (.call_annotate t v) = .ok __out) :
    ∃ __v : CoreVal, __out = .ret_annotate __v ∧ __kayo_fn_annotate_fuel __k t v = .ok __v := by
  rw [annotate_dispatch] at __h
  cases __r : __kayo_fn_annotate_fuel __k t v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem annotate_request_eval {ε : Type} (__k : Nat) (t : CoreTy) (v : CoreVal) :
    KayoProg.eval (__kayo_req_annotate (ε := ε) t v) (runFuel kayo_annotate_step __k) =
      match __kayo_fn_annotate_fuel __k t v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_annotate KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, annotate_dispatch]
  cases __kayo_fn_annotate_fuel __k t v <;> rfl

theorem annotate_request_run (__k : Nat) (t : CoreTy) (v : CoreVal) :
    KayoProg.run (__kayo_req_annotate (ε := Empty) t v) (runFuel kayo_annotate_step __k) = __kayo_fn_annotate_fuel __k t v := by
  unfold KayoProg.run
  rw [annotate_request_eval]
  cases __kayo_fn_annotate_fuel __k t v <;> rfl


theorem bytes_before_zero (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    __kayo_fn_bytes_before_fuel 0 a b i = .timeout := rfl

theorem bytes_before_raw_succ (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    runFuel kayo_bytes_before_step (__k + 1) (.call_bytes_before a b i) =
      tagOutcome kayo_bytes_beforeOut.ret_bytes_before (KayoProg.run (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k) kayo_bytes_beforeOut.ret_bytes_before

theorem bytes_before_succ (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    __kayo_fn_bytes_before_fuel (__k + 1) a b i = KayoProg.run (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k) := by
  unfold __kayo_fn_bytes_before_fuel
  rw [bytes_before_raw_succ]
  cases KayoProg.run (__kayo_body_bytes_before a b i) (runFuel kayo_bytes_before_step __k) <;> rfl

theorem bytes_before_dispatch (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    runFuel kayo_bytes_before_step __k (.call_bytes_before a b i) = tagOutcome kayo_bytes_beforeOut.ret_bytes_before (__kayo_fn_bytes_before_fuel __k a b i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bytes_before_raw_succ, bytes_before_succ]

theorem bytes_before_return_tag (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) (__out : kayo_bytes_beforeOut)
    (__h : runFuel kayo_bytes_before_step __k (.call_bytes_before a b i) = .ok __out) :
    ∃ __v : Bool, __out = .ret_bytes_before __v ∧ __kayo_fn_bytes_before_fuel __k a b i = .ok __v := by
  rw [bytes_before_dispatch] at __h
  cases __r : __kayo_fn_bytes_before_fuel __k a b i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bytes_before_request_eval {ε : Type} (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    KayoProg.eval (__kayo_req_bytes_before (ε := ε) a b i) (runFuel kayo_bytes_before_step __k) =
      match __kayo_fn_bytes_before_fuel __k a b i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bytes_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bytes_before_dispatch]
  cases __kayo_fn_bytes_before_fuel __k a b i <;> rfl

theorem bytes_before_request_run (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    KayoProg.run (__kayo_req_bytes_before (ε := Empty) a b i) (runFuel kayo_bytes_before_step __k) = __kayo_fn_bytes_before_fuel __k a b i := by
  unfold KayoProg.run
  rw [bytes_before_request_eval]
  cases __kayo_fn_bytes_before_fuel __k a b i <;> rfl


theorem text_before_zero (a : String) (b : String) (i : UInt64) :
    __kayo_fn_text_before_fuel 0 a b i = .timeout := rfl

theorem text_before_raw_succ (__k : Nat) (a : String) (b : String) (i : UInt64) :
    runFuel kayo_text_before_step (__k + 1) (.call_text_before a b i) =
      tagOutcome kayo_text_beforeOut.ret_text_before (KayoProg.run (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k) kayo_text_beforeOut.ret_text_before

theorem text_before_succ (__k : Nat) (a : String) (b : String) (i : UInt64) :
    __kayo_fn_text_before_fuel (__k + 1) a b i = KayoProg.run (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k) := by
  unfold __kayo_fn_text_before_fuel
  rw [text_before_raw_succ]
  cases KayoProg.run (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k) <;> rfl

theorem text_before_dispatch (__k : Nat) (a : String) (b : String) (i : UInt64) :
    runFuel kayo_text_before_step __k (.call_text_before a b i) = tagOutcome kayo_text_beforeOut.ret_text_before (__kayo_fn_text_before_fuel __k a b i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [text_before_raw_succ, text_before_succ]

theorem text_before_return_tag (__k : Nat) (a : String) (b : String) (i : UInt64) (__out : kayo_text_beforeOut)
    (__h : runFuel kayo_text_before_step __k (.call_text_before a b i) = .ok __out) :
    ∃ __v : Bool, __out = .ret_text_before __v ∧ __kayo_fn_text_before_fuel __k a b i = .ok __v := by
  rw [text_before_dispatch] at __h
  cases __r : __kayo_fn_text_before_fuel __k a b i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem text_before_request_eval {ε : Type} (__k : Nat) (a : String) (b : String) (i : UInt64) :
    KayoProg.eval (__kayo_req_text_before (ε := ε) a b i) (runFuel kayo_text_before_step __k) =
      match __kayo_fn_text_before_fuel __k a b i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_text_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, text_before_dispatch]
  cases __kayo_fn_text_before_fuel __k a b i <;> rfl

theorem text_before_request_run (__k : Nat) (a : String) (b : String) (i : UInt64) :
    KayoProg.run (__kayo_req_text_before (ε := Empty) a b i) (runFuel kayo_text_before_step __k) = __kayo_fn_text_before_fuel __k a b i := by
  unfold KayoProg.run
  rw [text_before_request_eval]
  cases __kayo_fn_text_before_fuel __k a b i <;> rfl


theorem lex_before_zero (xs : (List CoreVal)) (ys : (List CoreVal)) :
    __kayo_fn_lex_before_fuel 0 xs ys = .timeout := rfl

theorem lex_before_raw_succ (__k : Nat) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    runFuel kayo_lex_before_step (__k + 1) (.call_lex_before xs ys) =
      tagOutcome kayo_lex_beforeOut.ret_lex_before (KayoProg.run (__kayo_body_lex_before xs ys) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lex_before xs ys) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_lex_before

theorem lex_before_succ (__k : Nat) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    __kayo_fn_lex_before_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_lex_before xs ys) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_lex_before_fuel
  rw [lex_before_raw_succ]
  cases KayoProg.run (__kayo_body_lex_before xs ys) (runFuel kayo_lex_before_step __k) <;> rfl

theorem lex_before_dispatch (__k : Nat) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    runFuel kayo_lex_before_step __k (.call_lex_before xs ys) = tagOutcome kayo_lex_beforeOut.ret_lex_before (__kayo_fn_lex_before_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lex_before_raw_succ, lex_before_succ]

theorem lex_before_return_tag (__k : Nat) (xs : (List CoreVal)) (ys : (List CoreVal)) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_lex_before xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_lex_before __v ∧ __kayo_fn_lex_before_fuel __k xs ys = .ok __v := by
  rw [lex_before_dispatch] at __h
  cases __r : __kayo_fn_lex_before_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lex_before_request_eval {ε : Type} (__k : Nat) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    KayoProg.eval (__kayo_req_lex_before (ε := ε) xs ys) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_lex_before_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lex_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lex_before_dispatch]
  cases __kayo_fn_lex_before_fuel __k xs ys <;> rfl

theorem lex_before_request_run (__k : Nat) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    KayoProg.run (__kayo_req_lex_before (ε := Empty) xs ys) (runFuel kayo_lex_before_step __k) = __kayo_fn_lex_before_fuel __k xs ys := by
  unfold KayoProg.run
  rw [lex_before_request_eval]
  cases __kayo_fn_lex_before_fuel __k xs ys <;> rfl


theorem before_zero (a : CoreVal) (b : CoreVal) :
    __kayo_fn_before_fuel 0 a b = .timeout := rfl

theorem before_raw_succ (__k : Nat) (a : CoreVal) (b : CoreVal) :
    runFuel kayo_lex_before_step (__k + 1) (.call_before a b) =
      tagOutcome kayo_lex_beforeOut.ret_before (KayoProg.run (__kayo_body_before a b) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_before a b) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_before

theorem before_succ (__k : Nat) (a : CoreVal) (b : CoreVal) :
    __kayo_fn_before_fuel (__k + 1) a b = KayoProg.run (__kayo_body_before a b) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_before_fuel
  rw [before_raw_succ]
  cases KayoProg.run (__kayo_body_before a b) (runFuel kayo_lex_before_step __k) <;> rfl

theorem before_dispatch (__k : Nat) (a : CoreVal) (b : CoreVal) :
    runFuel kayo_lex_before_step __k (.call_before a b) = tagOutcome kayo_lex_beforeOut.ret_before (__kayo_fn_before_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [before_raw_succ, before_succ]

theorem before_return_tag (__k : Nat) (a : CoreVal) (b : CoreVal) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_before a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_before __v ∧ __kayo_fn_before_fuel __k a b = .ok __v := by
  rw [before_dispatch] at __h
  cases __r : __kayo_fn_before_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem before_request_eval {ε : Type} (__k : Nat) (a : CoreVal) (b : CoreVal) :
    KayoProg.eval (__kayo_req_before (ε := ε) a b) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_before_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, before_dispatch]
  cases __kayo_fn_before_fuel __k a b <;> rfl

theorem before_request_run (__k : Nat) (a : CoreVal) (b : CoreVal) :
    KayoProg.run (__kayo_req_before (ε := Empty) a b) (runFuel kayo_lex_before_step __k) = __kayo_fn_before_fuel __k a b := by
  unfold KayoProg.run
  rw [before_request_eval]
  cases __kayo_fn_before_fuel __k a b <;> rfl


theorem insert_entry_zero (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    __kayo_fn_insert_entry_fuel 0 p xs = .timeout := rfl

theorem insert_entry_raw_succ (__k : Nat) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    runFuel kayo_lex_before_step (__k + 1) (.call_insert_entry p xs) =
      tagOutcome kayo_lex_beforeOut.ret_insert_entry (KayoProg.run (__kayo_body_insert_entry p xs) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_insert_entry p xs) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_insert_entry

theorem insert_entry_succ (__k : Nat) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    __kayo_fn_insert_entry_fuel (__k + 1) p xs = KayoProg.run (__kayo_body_insert_entry p xs) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_insert_entry_fuel
  rw [insert_entry_raw_succ]
  cases KayoProg.run (__kayo_body_insert_entry p xs) (runFuel kayo_lex_before_step __k) <;> rfl

theorem insert_entry_dispatch (__k : Nat) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    runFuel kayo_lex_before_step __k (.call_insert_entry p xs) = tagOutcome kayo_lex_beforeOut.ret_insert_entry (__kayo_fn_insert_entry_fuel __k p xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [insert_entry_raw_succ, insert_entry_succ]

theorem insert_entry_return_tag (__k : Nat) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_insert_entry p xs) = .ok __out) :
    ∃ __v : (List (CoreVal × CoreVal)), __out = .ret_insert_entry __v ∧ __kayo_fn_insert_entry_fuel __k p xs = .ok __v := by
  rw [insert_entry_dispatch] at __h
  cases __r : __kayo_fn_insert_entry_fuel __k p xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem insert_entry_request_eval {ε : Type} (__k : Nat) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    KayoProg.eval (__kayo_req_insert_entry (ε := ε) p xs) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_insert_entry_fuel __k p xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_insert_entry KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, insert_entry_dispatch]
  cases __kayo_fn_insert_entry_fuel __k p xs <;> rfl

theorem insert_entry_request_run (__k : Nat) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    KayoProg.run (__kayo_req_insert_entry (ε := Empty) p xs) (runFuel kayo_lex_before_step __k) = __kayo_fn_insert_entry_fuel __k p xs := by
  unfold KayoProg.run
  rw [insert_entry_request_eval]
  cases __kayo_fn_insert_entry_fuel __k p xs <;> rfl


theorem ordered_zero (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_ordered_fuel 0 m = .timeout := rfl

theorem ordered_raw_succ (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step (__k + 1) (.call_ordered m) =
      tagOutcome kayo_lex_beforeOut.ret_ordered (KayoProg.run (__kayo_body_ordered m) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ordered m) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_ordered

theorem ordered_succ (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_ordered_fuel (__k + 1) m = KayoProg.run (__kayo_body_ordered m) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_ordered_fuel
  rw [ordered_raw_succ]
  cases KayoProg.run (__kayo_body_ordered m) (runFuel kayo_lex_before_step __k) <;> rfl

theorem ordered_dispatch (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step __k (.call_ordered m) = tagOutcome kayo_lex_beforeOut.ret_ordered (__kayo_fn_ordered_fuel __k m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ordered_raw_succ, ordered_succ]

theorem ordered_return_tag (__k : Nat) (m : (KayoMap CoreVal CoreVal)) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_ordered m) = .ok __out) :
    ∃ __v : (List (CoreVal × CoreVal)), __out = .ret_ordered __v ∧ __kayo_fn_ordered_fuel __k m = .ok __v := by
  rw [ordered_dispatch] at __h
  cases __r : __kayo_fn_ordered_fuel __k m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ordered_request_eval {ε : Type} (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.eval (__kayo_req_ordered (ε := ε) m) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_ordered_fuel __k m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ordered KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ordered_dispatch]
  cases __kayo_fn_ordered_fuel __k m <;> rfl

theorem ordered_request_run (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.run (__kayo_req_ordered (ε := Empty) m) (runFuel kayo_lex_before_step __k) = __kayo_fn_ordered_fuel __k m := by
  unfold KayoProg.run
  rw [ordered_request_eval]
  cases __kayo_fn_ordered_fuel __k m <;> rfl


theorem entry_pairs_zero (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_entry_pairs_fuel 0 m = .timeout := rfl

theorem entry_pairs_raw_succ (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step (__k + 1) (.call_entry_pairs m) =
      tagOutcome kayo_lex_beforeOut.ret_entry_pairs (KayoProg.run (__kayo_body_entry_pairs m) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_entry_pairs m) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_entry_pairs

theorem entry_pairs_succ (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_entry_pairs_fuel (__k + 1) m = KayoProg.run (__kayo_body_entry_pairs m) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_entry_pairs_fuel
  rw [entry_pairs_raw_succ]
  cases KayoProg.run (__kayo_body_entry_pairs m) (runFuel kayo_lex_before_step __k) <;> rfl

theorem entry_pairs_dispatch (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step __k (.call_entry_pairs m) = tagOutcome kayo_lex_beforeOut.ret_entry_pairs (__kayo_fn_entry_pairs_fuel __k m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [entry_pairs_raw_succ, entry_pairs_succ]

theorem entry_pairs_return_tag (__k : Nat) (m : (KayoMap CoreVal CoreVal)) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_entry_pairs m) = .ok __out) :
    ∃ __v : (List CoreVal), __out = .ret_entry_pairs __v ∧ __kayo_fn_entry_pairs_fuel __k m = .ok __v := by
  rw [entry_pairs_dispatch] at __h
  cases __r : __kayo_fn_entry_pairs_fuel __k m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem entry_pairs_request_eval {ε : Type} (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.eval (__kayo_req_entry_pairs (ε := ε) m) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_entry_pairs_fuel __k m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_entry_pairs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, entry_pairs_dispatch]
  cases __kayo_fn_entry_pairs_fuel __k m <;> rfl

theorem entry_pairs_request_run (__k : Nat) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.run (__kayo_req_entry_pairs (ε := Empty) m) (runFuel kayo_lex_before_step __k) = __kayo_fn_entry_pairs_fuel __k m := by
  unfold KayoProg.run
  rw [entry_pairs_request_eval]
  cases __kayo_fn_entry_pairs_fuel __k m <;> rfl


theorem fw_bit_len_zero (a : Int) :
    __kayo_fn_fw_bit_len_fuel 0 a = .timeout := rfl

theorem fw_bit_len_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step (__k + 1) (.call_fw_bit_len a) =
      tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) kayo_fw_bit_lenOut.ret_fw_bit_len

theorem fw_bit_len_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_bit_len_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) := by
  unfold __kayo_fn_fw_bit_len_fuel
  rw [fw_bit_len_raw_succ]
  cases KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) <;> rfl

theorem fw_bit_len_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (__kayo_fn_fw_bit_len_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_bit_len_raw_succ, fw_bit_len_succ]

theorem fw_bit_len_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_bit_lenOut)
    (__h : runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_bit_len __v ∧ __kayo_fn_fw_bit_len_fuel __k a = .ok __v := by
  rw [fw_bit_len_dispatch] at __h
  cases __r : __kayo_fn_fw_bit_len_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_bit_len_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_bit_len (ε := ε) a) (runFuel kayo_fw_bit_len_step __k) =
      match __kayo_fn_fw_bit_len_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_bit_len KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_bit_len_dispatch]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl

theorem fw_bit_len_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_bit_len (ε := Empty) a) (runFuel kayo_fw_bit_len_step __k) = __kayo_fn_fw_bit_len_fuel __k a := by
  unfold KayoProg.run
  rw [fw_bit_len_request_eval]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl


theorem fw_ctz_loop_zero (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel 0 a = .timeout := rfl

theorem fw_ctz_loop_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step (__k + 1) (.call_fw_ctz_loop a) =
      tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) kayo_fw_ctz_loopOut.ret_fw_ctz_loop

theorem fw_ctz_loop_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) := by
  unfold __kayo_fn_fw_ctz_loop_fuel
  rw [fw_ctz_loop_raw_succ]
  cases KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) <;> rfl

theorem fw_ctz_loop_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (__kayo_fn_fw_ctz_loop_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_ctz_loop_raw_succ, fw_ctz_loop_succ]

theorem fw_ctz_loop_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_ctz_loopOut)
    (__h : runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_ctz_loop __v ∧ __kayo_fn_fw_ctz_loop_fuel __k a = .ok __v := by
  rw [fw_ctz_loop_dispatch] at __h
  cases __r : __kayo_fn_fw_ctz_loop_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_ctz_loop_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_ctz_loop (ε := ε) a) (runFuel kayo_fw_ctz_loop_step __k) =
      match __kayo_fn_fw_ctz_loop_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_ctz_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_ctz_loop_dispatch]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl

theorem fw_ctz_loop_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_ctz_loop (ε := Empty) a) (runFuel kayo_fw_ctz_loop_step __k) = __kayo_fn_fw_ctz_loop_fuel __k a := by
  unfold KayoProg.run
  rw [fw_ctz_loop_request_eval]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl


theorem fw_pow2_zero (k : Int) :
    __kayo_fn_fw_pow2_fuel 0 k = .timeout := rfl

theorem fw_pow2_raw_succ (__k : Nat) (k : Int) :
    runFuel kayo_fw_pow2_step (__k + 1) (.call_fw_pow2 k) =
      tagOutcome kayo_fw_pow2Out.ret_fw_pow2 (KayoProg.run (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k) kayo_fw_pow2Out.ret_fw_pow2

theorem fw_pow2_succ (__k : Nat) (k : Int) :
    __kayo_fn_fw_pow2_fuel (__k + 1) k = KayoProg.run (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k) := by
  unfold __kayo_fn_fw_pow2_fuel
  rw [fw_pow2_raw_succ]
  cases KayoProg.run (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k) <;> rfl

theorem fw_pow2_dispatch (__k : Nat) (k : Int) :
    runFuel kayo_fw_pow2_step __k (.call_fw_pow2 k) = tagOutcome kayo_fw_pow2Out.ret_fw_pow2 (__kayo_fn_fw_pow2_fuel __k k) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_pow2_raw_succ, fw_pow2_succ]

theorem fw_pow2_return_tag (__k : Nat) (k : Int) (__out : kayo_fw_pow2Out)
    (__h : runFuel kayo_fw_pow2_step __k (.call_fw_pow2 k) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_pow2 __v ∧ __kayo_fn_fw_pow2_fuel __k k = .ok __v := by
  rw [fw_pow2_dispatch] at __h
  cases __r : __kayo_fn_fw_pow2_fuel __k k <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_pow2_request_eval {ε : Type} (__k : Nat) (k : Int) :
    KayoProg.eval (__kayo_req_fw_pow2 (ε := ε) k) (runFuel kayo_fw_pow2_step __k) =
      match __kayo_fn_fw_pow2_fuel __k k with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_pow2 KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_pow2_dispatch]
  cases __kayo_fn_fw_pow2_fuel __k k <;> rfl

theorem fw_pow2_request_run (__k : Nat) (k : Int) :
    KayoProg.run (__kayo_req_fw_pow2 (ε := Empty) k) (runFuel kayo_fw_pow2_step __k) = __kayo_fn_fw_pow2_fuel __k k := by
  unfold KayoProg.run
  rw [fw_pow2_request_eval]
  cases __kayo_fn_fw_pow2_fuel __k k <;> rfl


theorem fw_popcnt_zero (a : Int) :
    __kayo_fn_fw_popcnt_fuel 0 a = .timeout := rfl

theorem fw_popcnt_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step (__k + 1) (.call_fw_popcnt a) =
      tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) kayo_fw_popcntOut.ret_fw_popcnt

theorem fw_popcnt_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_popcnt_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) := by
  unfold __kayo_fn_fw_popcnt_fuel
  rw [fw_popcnt_raw_succ]
  cases KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) <;> rfl

theorem fw_popcnt_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (__kayo_fn_fw_popcnt_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_popcnt_raw_succ, fw_popcnt_succ]

theorem fw_popcnt_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_popcntOut)
    (__h : runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_popcnt __v ∧ __kayo_fn_fw_popcnt_fuel __k a = .ok __v := by
  rw [fw_popcnt_dispatch] at __h
  cases __r : __kayo_fn_fw_popcnt_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_popcnt_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_popcnt (ε := ε) a) (runFuel kayo_fw_popcnt_step __k) =
      match __kayo_fn_fw_popcnt_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_popcnt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_popcnt_dispatch]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl

theorem fw_popcnt_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_popcnt (ε := Empty) a) (runFuel kayo_fw_popcnt_step __k) = __kayo_fn_fw_popcnt_fuel __k a := by
  unfold KayoProg.run
  rw [fw_popcnt_request_eval]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl


theorem params_zero (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    __kayo_fn_params_fuel 0 ps args env = .timeout := rfl

theorem params_raw_succ (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    runFuel kayo_params_step (__k + 1) (.call_params ps args env) =
      tagOutcome kayo_paramsOut.ret_params (KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_params ps args env) (runFuel kayo_params_step __k) kayo_paramsOut.ret_params

theorem params_succ (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    __kayo_fn_params_fuel (__k + 1) ps args env = KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k) := by
  unfold __kayo_fn_params_fuel
  rw [params_raw_succ]
  cases KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k) <;> rfl

theorem params_dispatch (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    runFuel kayo_params_step __k (.call_params ps args env) = tagOutcome kayo_paramsOut.ret_params (__kayo_fn_params_fuel __k ps args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [params_raw_succ, params_succ]

theorem params_return_tag (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) (__out : kayo_paramsOut)
    (__h : runFuel kayo_params_step __k (.call_params ps args env) = .ok __out) :
    ∃ __v : (Except Exit Env), __out = .ret_params __v ∧ __kayo_fn_params_fuel __k ps args env = .ok __v := by
  rw [params_dispatch] at __h
  cases __r : __kayo_fn_params_fuel __k ps args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem params_request_eval {ε : Type} (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    KayoProg.eval (__kayo_req_params (ε := ε) ps args env) (runFuel kayo_params_step __k) =
      match __kayo_fn_params_fuel __k ps args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, params_dispatch]
  cases __kayo_fn_params_fuel __k ps args env <;> rfl

theorem params_request_run (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    KayoProg.run (__kayo_req_params (ε := Empty) ps args env) (runFuel kayo_params_step __k) = __kayo_fn_params_fuel __k ps args env := by
  unfold KayoProg.run
  rw [params_request_eval]
  cases __kayo_fn_params_fuel __k ps args env <;> rfl


theorem select_zero (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    __kayo_fn_select_fuel 0 arms v e w = .timeout := rfl

theorem select_raw_succ (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    runFuel kayo_select_step (__k + 1) (.call_select arms v e w) =
      tagOutcome kayo_selectOut.ret_select (KayoProg.run (__kayo_body_select arms v e w) (runFuel kayo_select_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_select arms v e w) (runFuel kayo_select_step __k) kayo_selectOut.ret_select

theorem select_succ (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    __kayo_fn_select_fuel (__k + 1) arms v e w = KayoProg.run (__kayo_body_select arms v e w) (runFuel kayo_select_step __k) := by
  unfold __kayo_fn_select_fuel
  rw [select_raw_succ]
  cases KayoProg.run (__kayo_body_select arms v e w) (runFuel kayo_select_step __k) <;> rfl

theorem select_dispatch (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    runFuel kayo_select_step __k (.call_select arms v e w) = tagOutcome kayo_selectOut.ret_select (__kayo_fn_select_fuel __k arms v e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [select_raw_succ, select_succ]

theorem select_return_tag (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (__out : kayo_selectOut)
    (__h : runFuel kayo_select_step __k (.call_select arms v e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_select __v ∧ __kayo_fn_select_fuel __k arms v e w = .ok __v := by
  rw [select_dispatch] at __h
  cases __r : __kayo_fn_select_fuel __k arms v e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem select_request_eval {ε : Type} (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_select (ε := ε) arms v e w) (runFuel kayo_select_step __k) =
      match __kayo_fn_select_fuel __k arms v e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_select KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, select_dispatch]
  cases __kayo_fn_select_fuel __k arms v e w <;> rfl

theorem select_request_run (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_select (ε := Empty) arms v e w) (runFuel kayo_select_step __k) = __kayo_fn_select_fuel __k arms v e w := by
  unfold KayoProg.run
  rw [select_request_eval]
  cases __kayo_fn_select_fuel __k arms v e w <;> rfl


theorem reduce_zero (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_reduce_fuel 0 xs z a v b e w = .timeout := rfl

theorem reduce_raw_succ (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_select_step (__k + 1) (.call_reduce xs z a v b e w) =
      tagOutcome kayo_selectOut.ret_reduce (KayoProg.run (__kayo_body_reduce xs z a v b e w) (runFuel kayo_select_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_reduce xs z a v b e w) (runFuel kayo_select_step __k) kayo_selectOut.ret_reduce

theorem reduce_succ (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_reduce_fuel (__k + 1) xs z a v b e w = KayoProg.run (__kayo_body_reduce xs z a v b e w) (runFuel kayo_select_step __k) := by
  unfold __kayo_fn_reduce_fuel
  rw [reduce_raw_succ]
  cases KayoProg.run (__kayo_body_reduce xs z a v b e w) (runFuel kayo_select_step __k) <;> rfl

theorem reduce_dispatch (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_select_step __k (.call_reduce xs z a v b e w) = tagOutcome kayo_selectOut.ret_reduce (__kayo_fn_reduce_fuel __k xs z a v b e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [reduce_raw_succ, reduce_succ]

theorem reduce_return_tag (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) (__out : kayo_selectOut)
    (__h : runFuel kayo_select_step __k (.call_reduce xs z a v b e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_reduce __v ∧ __kayo_fn_reduce_fuel __k xs z a v b e w = .ok __v := by
  rw [reduce_dispatch] at __h
  cases __r : __kayo_fn_reduce_fuel __k xs z a v b e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem reduce_request_eval {ε : Type} (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_reduce (ε := ε) xs z a v b e w) (runFuel kayo_select_step __k) =
      match __kayo_fn_reduce_fuel __k xs z a v b e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_reduce KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, reduce_dispatch]
  cases __kayo_fn_reduce_fuel __k xs z a v b e w <;> rfl

theorem reduce_request_run (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_reduce (ε := Empty) xs z a v b e w) (runFuel kayo_select_step __k) = __kayo_fn_reduce_fuel __k xs z a v b e w := by
  unfold KayoProg.run
  rw [reduce_request_eval]
  cases __kayo_fn_reduce_fuel __k xs z a v b e w <;> rfl


theorem quantify_zero (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_quantify_fuel 0 all xs v b e w = .timeout := rfl

theorem quantify_raw_succ (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_select_step (__k + 1) (.call_quantify all xs v b e w) =
      tagOutcome kayo_selectOut.ret_quantify (KayoProg.run (__kayo_body_quantify all xs v b e w) (runFuel kayo_select_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_quantify all xs v b e w) (runFuel kayo_select_step __k) kayo_selectOut.ret_quantify

theorem quantify_succ (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_quantify_fuel (__k + 1) all xs v b e w = KayoProg.run (__kayo_body_quantify all xs v b e w) (runFuel kayo_select_step __k) := by
  unfold __kayo_fn_quantify_fuel
  rw [quantify_raw_succ]
  cases KayoProg.run (__kayo_body_quantify all xs v b e w) (runFuel kayo_select_step __k) <;> rfl

theorem quantify_dispatch (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_select_step __k (.call_quantify all xs v b e w) = tagOutcome kayo_selectOut.ret_quantify (__kayo_fn_quantify_fuel __k all xs v b e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [quantify_raw_succ, quantify_succ]

theorem quantify_return_tag (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) (__out : kayo_selectOut)
    (__h : runFuel kayo_select_step __k (.call_quantify all xs v b e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_quantify __v ∧ __kayo_fn_quantify_fuel __k all xs v b e w = .ok __v := by
  rw [quantify_dispatch] at __h
  cases __r : __kayo_fn_quantify_fuel __k all xs v b e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem quantify_request_eval {ε : Type} (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_quantify (ε := ε) all xs v b e w) (runFuel kayo_select_step __k) =
      match __kayo_fn_quantify_fuel __k all xs v b e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_quantify KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, quantify_dispatch]
  cases __kayo_fn_quantify_fuel __k all xs v b e w <;> rfl

theorem quantify_request_run (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_quantify (ε := Empty) all xs v b e w) (runFuel kayo_select_step __k) = __kayo_fn_quantify_fuel __k all xs v b e w := by
  unfold KayoProg.run
  rw [quantify_request_eval]
  cases __kayo_fn_quantify_fuel __k all xs v b e w <;> rfl


theorem invoke_zero (n : String) (args : (List CoreVal)) (caller : Env) (w : World) :
    __kayo_fn_invoke_fuel 0 n args caller w = .timeout := rfl

theorem invoke_raw_succ (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) :
    runFuel kayo_select_step (__k + 1) (.call_invoke n args caller w) =
      tagOutcome kayo_selectOut.ret_invoke (KayoProg.run (__kayo_body_invoke n args caller w) (runFuel kayo_select_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_invoke n args caller w) (runFuel kayo_select_step __k) kayo_selectOut.ret_invoke

theorem invoke_succ (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) :
    __kayo_fn_invoke_fuel (__k + 1) n args caller w = KayoProg.run (__kayo_body_invoke n args caller w) (runFuel kayo_select_step __k) := by
  unfold __kayo_fn_invoke_fuel
  rw [invoke_raw_succ]
  cases KayoProg.run (__kayo_body_invoke n args caller w) (runFuel kayo_select_step __k) <;> rfl

theorem invoke_dispatch (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) :
    runFuel kayo_select_step __k (.call_invoke n args caller w) = tagOutcome kayo_selectOut.ret_invoke (__kayo_fn_invoke_fuel __k n args caller w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [invoke_raw_succ, invoke_succ]

theorem invoke_return_tag (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (__out : kayo_selectOut)
    (__h : runFuel kayo_select_step __k (.call_invoke n args caller w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_invoke __v ∧ __kayo_fn_invoke_fuel __k n args caller w = .ok __v := by
  rw [invoke_dispatch] at __h
  cases __r : __kayo_fn_invoke_fuel __k n args caller w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem invoke_request_eval {ε : Type} (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) :
    KayoProg.eval (__kayo_req_invoke (ε := ε) n args caller w) (runFuel kayo_select_step __k) =
      match __kayo_fn_invoke_fuel __k n args caller w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_invoke KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, invoke_dispatch]
  cases __kayo_fn_invoke_fuel __k n args caller w <;> rfl

theorem invoke_request_run (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) :
    KayoProg.run (__kayo_req_invoke (ε := Empty) n args caller w) (runFuel kayo_select_step __k) = __kayo_fn_invoke_fuel __k n args caller w := by
  unfold KayoProg.run
  rw [invoke_request_eval]
  cases __kayo_fn_invoke_fuel __k n args caller w <;> rfl


theorem assign_zero (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    __kayo_fn_assign_fuel 0 fs m e w = .timeout := rfl

theorem assign_raw_succ (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    runFuel kayo_select_step (__k + 1) (.call_assign fs m e w) =
      tagOutcome kayo_selectOut.ret_assign (KayoProg.run (__kayo_body_assign fs m e w) (runFuel kayo_select_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_assign fs m e w) (runFuel kayo_select_step __k) kayo_selectOut.ret_assign

theorem assign_succ (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    __kayo_fn_assign_fuel (__k + 1) fs m e w = KayoProg.run (__kayo_body_assign fs m e w) (runFuel kayo_select_step __k) := by
  unfold __kayo_fn_assign_fuel
  rw [assign_raw_succ]
  cases KayoProg.run (__kayo_body_assign fs m e w) (runFuel kayo_select_step __k) <;> rfl

theorem assign_dispatch (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    runFuel kayo_select_step __k (.call_assign fs m e w) = tagOutcome kayo_selectOut.ret_assign (__kayo_fn_assign_fuel __k fs m e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [assign_raw_succ, assign_succ]

theorem assign_return_tag (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) (__out : kayo_selectOut)
    (__h : runFuel kayo_select_step __k (.call_assign fs m e w) = .ok __out) :
    ∃ __v : (Except Exit (KayoMap String CoreVal)), __out = .ret_assign __v ∧ __kayo_fn_assign_fuel __k fs m e w = .ok __v := by
  rw [assign_dispatch] at __h
  cases __r : __kayo_fn_assign_fuel __k fs m e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem assign_request_eval {ε : Type} (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_assign (ε := ε) fs m e w) (runFuel kayo_select_step __k) =
      match __kayo_fn_assign_fuel __k fs m e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_assign KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, assign_dispatch]
  cases __kayo_fn_assign_fuel __k fs m e w <;> rfl

theorem assign_request_run (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_assign (ε := Empty) fs m e w) (runFuel kayo_select_step __k) = __kayo_fn_assign_fuel __k fs m e w := by
  unfold KayoProg.run
  rw [assign_request_eval]
  cases __kayo_fn_assign_fuel __k fs m e w <;> rfl


theorem arguments_zero (xs : (List CoreExpr)) (e : Env) (w : World) :
    __kayo_fn_arguments_fuel 0 xs e w = .timeout := rfl

theorem arguments_raw_succ (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    runFuel kayo_select_step (__k + 1) (.call_arguments xs e w) =
      tagOutcome kayo_selectOut.ret_arguments (KayoProg.run (__kayo_body_arguments xs e w) (runFuel kayo_select_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_arguments xs e w) (runFuel kayo_select_step __k) kayo_selectOut.ret_arguments

theorem arguments_succ (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    __kayo_fn_arguments_fuel (__k + 1) xs e w = KayoProg.run (__kayo_body_arguments xs e w) (runFuel kayo_select_step __k) := by
  unfold __kayo_fn_arguments_fuel
  rw [arguments_raw_succ]
  cases KayoProg.run (__kayo_body_arguments xs e w) (runFuel kayo_select_step __k) <;> rfl

theorem arguments_dispatch (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    runFuel kayo_select_step __k (.call_arguments xs e w) = tagOutcome kayo_selectOut.ret_arguments (__kayo_fn_arguments_fuel __k xs e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [arguments_raw_succ, arguments_succ]

theorem arguments_return_tag (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) (__out : kayo_selectOut)
    (__h : runFuel kayo_select_step __k (.call_arguments xs e w) = .ok __out) :
    ∃ __v : (Except Exit (List CoreVal)), __out = .ret_arguments __v ∧ __kayo_fn_arguments_fuel __k xs e w = .ok __v := by
  rw [arguments_dispatch] at __h
  cases __r : __kayo_fn_arguments_fuel __k xs e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem arguments_request_eval {ε : Type} (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_arguments (ε := ε) xs e w) (runFuel kayo_select_step __k) =
      match __kayo_fn_arguments_fuel __k xs e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_arguments KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, arguments_dispatch]
  cases __kayo_fn_arguments_fuel __k xs e w <;> rfl

theorem arguments_request_run (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_arguments (ε := Empty) xs e w) (runFuel kayo_select_step __k) = __kayo_fn_arguments_fuel __k xs e w := by
  unfold KayoProg.run
  rw [arguments_request_eval]
  cases __kayo_fn_arguments_fuel __k xs e w <;> rfl


theorem eval_zero (x : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel 0 x e w = .timeout := rfl

theorem eval_raw_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_select_step (__k + 1) (.call_eval x e w) =
      tagOutcome kayo_selectOut.ret_eval (KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_select_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval x e w) (runFuel kayo_select_step __k) kayo_selectOut.ret_eval

theorem eval_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (__k + 1) x e w = KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_select_step __k) := by
  unfold __kayo_fn_eval_fuel
  rw [eval_raw_succ]
  cases KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_select_step __k) <;> rfl

theorem eval_dispatch (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_select_step __k (.call_eval x e w) = tagOutcome kayo_selectOut.ret_eval (__kayo_fn_eval_fuel __k x e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_raw_succ, eval_succ]

theorem eval_return_tag (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (__out : kayo_selectOut)
    (__h : runFuel kayo_select_step __k (.call_eval x e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_eval __v ∧ __kayo_fn_eval_fuel __k x e w = .ok __v := by
  rw [eval_dispatch] at __h
  cases __r : __kayo_fn_eval_fuel __k x e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_request_eval {ε : Type} (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_eval (ε := ε) x e w) (runFuel kayo_select_step __k) =
      match __kayo_fn_eval_fuel __k x e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_dispatch]
  cases __kayo_fn_eval_fuel __k x e w <;> rfl

theorem eval_request_run (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_eval (ε := Empty) x e w) (runFuel kayo_select_step __k) = __kayo_fn_eval_fuel __k x e w := by
  unfold KayoProg.run
  rw [eval_request_eval]
  cases __kayo_fn_eval_fuel __k x e w <;> rfl


theorem escape_zero (s : String) (start : UInt64) (i : UInt64) :
    __kayo_fn_escape_fuel 0 s start i = .timeout := rfl

theorem escape_raw_succ (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    runFuel kayo_escape_step (__k + 1) (.call_escape s start i) =
      tagOutcome kayo_escapeOut.ret_escape (KayoProg.run (__kayo_body_escape s start i) (runFuel kayo_escape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_escape s start i) (runFuel kayo_escape_step __k) kayo_escapeOut.ret_escape

theorem escape_succ (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    __kayo_fn_escape_fuel (__k + 1) s start i = KayoProg.run (__kayo_body_escape s start i) (runFuel kayo_escape_step __k) := by
  unfold __kayo_fn_escape_fuel
  rw [escape_raw_succ]
  cases KayoProg.run (__kayo_body_escape s start i) (runFuel kayo_escape_step __k) <;> rfl

theorem escape_dispatch (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    runFuel kayo_escape_step __k (.call_escape s start i) = tagOutcome kayo_escapeOut.ret_escape (__kayo_fn_escape_fuel __k s start i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [escape_raw_succ, escape_succ]

theorem escape_return_tag (__k : Nat) (s : String) (start : UInt64) (i : UInt64) (__out : kayo_escapeOut)
    (__h : runFuel kayo_escape_step __k (.call_escape s start i) = .ok __out) :
    ∃ __v : String, __out = .ret_escape __v ∧ __kayo_fn_escape_fuel __k s start i = .ok __v := by
  rw [escape_dispatch] at __h
  cases __r : __kayo_fn_escape_fuel __k s start i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem escape_request_eval {ε : Type} (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    KayoProg.eval (__kayo_req_escape (ε := ε) s start i) (runFuel kayo_escape_step __k) =
      match __kayo_fn_escape_fuel __k s start i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_escape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, escape_dispatch]
  cases __kayo_fn_escape_fuel __k s start i <;> rfl

theorem escape_request_run (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    KayoProg.run (__kayo_req_escape (ε := Empty) s start i) (runFuel kayo_escape_step __k) = __kayo_fn_escape_fuel __k s start i := by
  unfold KayoProg.run
  rw [escape_request_eval]
  cases __kayo_fn_escape_fuel __k s start i <;> rfl


theorem hex_fixed_zero (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_fuel 0 n digits = .timeout := rfl

theorem hex_fixed_raw_succ (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_step (__k + 1) (.call_hex_fixed n digits) =
      tagOutcome kayo_hex_fixedOut.ret_hex_fixed (KayoProg.run (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k) kayo_hex_fixedOut.ret_hex_fixed

theorem hex_fixed_succ (__k : Nat) (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_fuel (__k + 1) n digits = KayoProg.run (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k) := by
  unfold __kayo_fn_hex_fixed_fuel
  rw [hex_fixed_raw_succ]
  cases KayoProg.run (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k) <;> rfl

theorem hex_fixed_dispatch (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_step __k (.call_hex_fixed n digits) = tagOutcome kayo_hex_fixedOut.ret_hex_fixed (__kayo_fn_hex_fixed_fuel __k n digits) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hex_fixed_raw_succ, hex_fixed_succ]

theorem hex_fixed_return_tag (__k : Nat) (n : Int) (digits : Int) (__out : kayo_hex_fixedOut)
    (__h : runFuel kayo_hex_fixed_step __k (.call_hex_fixed n digits) = .ok __out) :
    ∃ __v : String, __out = .ret_hex_fixed __v ∧ __kayo_fn_hex_fixed_fuel __k n digits = .ok __v := by
  rw [hex_fixed_dispatch] at __h
  cases __r : __kayo_fn_hex_fixed_fuel __k n digits <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hex_fixed_request_eval {ε : Type} (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.eval (__kayo_req_hex_fixed (ε := ε) n digits) (runFuel kayo_hex_fixed_step __k) =
      match __kayo_fn_hex_fixed_fuel __k n digits with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hex_fixed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hex_fixed_dispatch]
  cases __kayo_fn_hex_fixed_fuel __k n digits <;> rfl

theorem hex_fixed_request_run (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.run (__kayo_req_hex_fixed (ε := Empty) n digits) (runFuel kayo_hex_fixed_step __k) = __kayo_fn_hex_fixed_fuel __k n digits := by
  unfold KayoProg.run
  rw [hex_fixed_request_eval]
  cases __kayo_fn_hex_fixed_fuel __k n digits <;> rfl


theorem render_bytes_zero (bs : KayoBytes) (i : UInt64) :
    __kayo_fn_render_bytes_fuel 0 bs i = .timeout := rfl

theorem render_bytes_raw_succ (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    runFuel kayo_render_bytes_step (__k + 1) (.call_render_bytes bs i) =
      tagOutcome kayo_render_bytesOut.ret_render_bytes (KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) kayo_render_bytesOut.ret_render_bytes

theorem render_bytes_succ (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    __kayo_fn_render_bytes_fuel (__k + 1) bs i = KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) := by
  unfold __kayo_fn_render_bytes_fuel
  rw [render_bytes_raw_succ]
  cases KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) <;> rfl

theorem render_bytes_dispatch (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    runFuel kayo_render_bytes_step __k (.call_render_bytes bs i) = tagOutcome kayo_render_bytesOut.ret_render_bytes (__kayo_fn_render_bytes_fuel __k bs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_bytes_raw_succ, render_bytes_succ]

theorem render_bytes_return_tag (__k : Nat) (bs : KayoBytes) (i : UInt64) (__out : kayo_render_bytesOut)
    (__h : runFuel kayo_render_bytes_step __k (.call_render_bytes bs i) = .ok __out) :
    ∃ __v : String, __out = .ret_render_bytes __v ∧ __kayo_fn_render_bytes_fuel __k bs i = .ok __v := by
  rw [render_bytes_dispatch] at __h
  cases __r : __kayo_fn_render_bytes_fuel __k bs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_bytes_request_eval {ε : Type} (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    KayoProg.eval (__kayo_req_render_bytes (ε := ε) bs i) (runFuel kayo_render_bytes_step __k) =
      match __kayo_fn_render_bytes_fuel __k bs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_bytes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_bytes_dispatch]
  cases __kayo_fn_render_bytes_fuel __k bs i <;> rfl

theorem render_bytes_request_run (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    KayoProg.run (__kayo_req_render_bytes (ε := Empty) bs i) (runFuel kayo_render_bytes_step __k) = __kayo_fn_render_bytes_fuel __k bs i := by
  unfold KayoProg.run
  rw [render_bytes_request_eval]
  cases __kayo_fn_render_bytes_fuel __k bs i <;> rfl


theorem render_list_zero (xs : (List CoreVal)) :
    __kayo_fn_render_list_fuel 0 xs = .timeout := rfl

theorem render_list_raw_succ (__k : Nat) (xs : (List CoreVal)) :
    runFuel kayo_render_list_step (__k + 1) (.call_render_list xs) =
      tagOutcome kayo_render_listOut.ret_render_list (KayoProg.run (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render_list

theorem render_list_succ (__k : Nat) (xs : (List CoreVal)) :
    __kayo_fn_render_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_list_fuel
  rw [render_list_raw_succ]
  cases KayoProg.run (__kayo_body_render_list xs) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_list_dispatch (__k : Nat) (xs : (List CoreVal)) :
    runFuel kayo_render_list_step __k (.call_render_list xs) = tagOutcome kayo_render_listOut.ret_render_list (__kayo_fn_render_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_list_raw_succ, render_list_succ]

theorem render_list_return_tag (__k : Nat) (xs : (List CoreVal)) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render_list xs) = .ok __out) :
    ∃ __v : String, __out = .ret_render_list __v ∧ __kayo_fn_render_list_fuel __k xs = .ok __v := by
  rw [render_list_dispatch] at __h
  cases __r : __kayo_fn_render_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_list_request_eval {ε : Type} (__k : Nat) (xs : (List CoreVal)) :
    KayoProg.eval (__kayo_req_render_list (ε := ε) xs) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_list_dispatch]
  cases __kayo_fn_render_list_fuel __k xs <;> rfl

theorem render_list_request_run (__k : Nat) (xs : (List CoreVal)) :
    KayoProg.run (__kayo_req_render_list (ε := Empty) xs) (runFuel kayo_render_list_step __k) = __kayo_fn_render_list_fuel __k xs := by
  unfold KayoProg.run
  rw [render_list_request_eval]
  cases __kayo_fn_render_list_fuel __k xs <;> rfl


theorem render_fields_zero (fs : (KayoMap String CoreVal)) :
    __kayo_fn_render_fields_fuel 0 fs = .timeout := rfl

theorem render_fields_raw_succ (__k : Nat) (fs : (KayoMap String CoreVal)) :
    runFuel kayo_render_list_step (__k + 1) (.call_render_fields fs) =
      tagOutcome kayo_render_listOut.ret_render_fields (KayoProg.run (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render_fields

theorem render_fields_succ (__k : Nat) (fs : (KayoMap String CoreVal)) :
    __kayo_fn_render_fields_fuel (__k + 1) fs = KayoProg.run (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_fields_fuel
  rw [render_fields_raw_succ]
  cases KayoProg.run (__kayo_body_render_fields fs) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_fields_dispatch (__k : Nat) (fs : (KayoMap String CoreVal)) :
    runFuel kayo_render_list_step __k (.call_render_fields fs) = tagOutcome kayo_render_listOut.ret_render_fields (__kayo_fn_render_fields_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_fields_raw_succ, render_fields_succ]

theorem render_fields_return_tag (__k : Nat) (fs : (KayoMap String CoreVal)) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render_fields fs) = .ok __out) :
    ∃ __v : String, __out = .ret_render_fields __v ∧ __kayo_fn_render_fields_fuel __k fs = .ok __v := by
  rw [render_fields_dispatch] at __h
  cases __r : __kayo_fn_render_fields_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_fields_request_eval {ε : Type} (__k : Nat) (fs : (KayoMap String CoreVal)) :
    KayoProg.eval (__kayo_req_render_fields (ε := ε) fs) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_fields_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_fields_dispatch]
  cases __kayo_fn_render_fields_fuel __k fs <;> rfl

theorem render_fields_request_run (__k : Nat) (fs : (KayoMap String CoreVal)) :
    KayoProg.run (__kayo_req_render_fields (ε := Empty) fs) (runFuel kayo_render_list_step __k) = __kayo_fn_render_fields_fuel __k fs := by
  unfold KayoProg.run
  rw [render_fields_request_eval]
  cases __kayo_fn_render_fields_fuel __k fs <;> rfl


theorem render_zero (v : CoreVal) :
    __kayo_fn_render_fuel 0 v = .timeout := rfl

theorem render_raw_succ (__k : Nat) (v : CoreVal) :
    runFuel kayo_render_list_step (__k + 1) (.call_render v) =
      tagOutcome kayo_render_listOut.ret_render (KayoProg.run (__kayo_body_render v) (runFuel kayo_render_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render v) (runFuel kayo_render_list_step __k) kayo_render_listOut.ret_render

theorem render_succ (__k : Nat) (v : CoreVal) :
    __kayo_fn_render_fuel (__k + 1) v = KayoProg.run (__kayo_body_render v) (runFuel kayo_render_list_step __k) := by
  unfold __kayo_fn_render_fuel
  rw [render_raw_succ]
  cases KayoProg.run (__kayo_body_render v) (runFuel kayo_render_list_step __k) <;> rfl

theorem render_dispatch (__k : Nat) (v : CoreVal) :
    runFuel kayo_render_list_step __k (.call_render v) = tagOutcome kayo_render_listOut.ret_render (__kayo_fn_render_fuel __k v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_raw_succ, render_succ]

theorem render_return_tag (__k : Nat) (v : CoreVal) (__out : kayo_render_listOut)
    (__h : runFuel kayo_render_list_step __k (.call_render v) = .ok __out) :
    ∃ __v : String, __out = .ret_render __v ∧ __kayo_fn_render_fuel __k v = .ok __v := by
  rw [render_dispatch] at __h
  cases __r : __kayo_fn_render_fuel __k v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_request_eval {ε : Type} (__k : Nat) (v : CoreVal) :
    KayoProg.eval (__kayo_req_render (ε := ε) v) (runFuel kayo_render_list_step __k) =
      match __kayo_fn_render_fuel __k v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_dispatch]
  cases __kayo_fn_render_fuel __k v <;> rfl

theorem render_request_run (__k : Nat) (v : CoreVal) :
    KayoProg.run (__kayo_req_render (ε := Empty) v) (runFuel kayo_render_list_step __k) = __kayo_fn_render_fuel __k v := by
  unfold KayoProg.run
  rw [render_request_eval]
  cases __kayo_fn_render_fuel __k v <;> rfl


end KayoSpec.IrSpec
