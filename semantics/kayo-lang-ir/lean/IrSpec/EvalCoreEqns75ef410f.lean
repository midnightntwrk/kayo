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


end KayoSpec.IrSpec
