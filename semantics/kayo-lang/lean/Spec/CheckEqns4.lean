module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_patterns_zero (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel 0 ps env = .timeout := rfl

theorem check_patterns_raw_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step (__k + 1) (.call_check_patterns ps env) =
      tagOutcome kayo_check_patternsOut.ret_check_patterns (KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k) kayo_check_patternsOut.ret_check_patterns

theorem check_patterns_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel (__k + 1) ps env = KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k) := by
  unfold __kayo_fn_check_patterns_fuel
  rw [check_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k) <;> rfl

theorem check_patterns_dispatch (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step __k (.call_check_patterns ps env) = tagOutcome kayo_check_patternsOut.ret_check_patterns (__kayo_fn_check_patterns_fuel __k ps env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_patterns_raw_succ, check_patterns_succ]

theorem check_patterns_return_tag (__k : Nat) (ps : (List KPat)) (env : CheckEnv) (__out : kayo_check_patternsOut)
    (__h : runFuel kayo_check_patterns_step __k (.call_check_patterns ps env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_patterns __v ∧ __kayo_fn_check_patterns_fuel __k ps env = .ok __v := by
  rw [check_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_patterns_fuel __k ps env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_patterns_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_patterns (ε := ε) ps env) (runFuel kayo_check_patterns_step __k) =
      match __kayo_fn_check_patterns_fuel __k ps env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_patterns_dispatch]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl

theorem check_patterns_request_run (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_patterns (ε := Empty) ps env) (runFuel kayo_check_patterns_step __k) = __kayo_fn_check_patterns_fuel __k ps env := by
  unfold KayoProg.run
  rw [check_patterns_request_eval]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl


theorem check_field_patterns_zero (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel 0 fs seen env = .timeout := rfl

theorem check_field_patterns_raw_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step (__k + 1) (.call_check_field_patterns fs seen env) =
      tagOutcome kayo_check_patternsOut.ret_check_field_patterns (KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k) kayo_check_patternsOut.ret_check_field_patterns

theorem check_field_patterns_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel (__k + 1) fs seen env = KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k) := by
  unfold __kayo_fn_check_field_patterns_fuel
  rw [check_field_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k) <;> rfl

theorem check_field_patterns_dispatch (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step __k (.call_check_field_patterns fs seen env) = tagOutcome kayo_check_patternsOut.ret_check_field_patterns (__kayo_fn_check_field_patterns_fuel __k fs seen env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_patterns_raw_succ, check_field_patterns_succ]

theorem check_field_patterns_return_tag (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) (__out : kayo_check_patternsOut)
    (__h : runFuel kayo_check_patterns_step __k (.call_check_field_patterns fs seen env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_field_patterns __v ∧ __kayo_fn_check_field_patterns_fuel __k fs seen env = .ok __v := by
  rw [check_field_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_patterns_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_field_patterns (ε := ε) fs seen env) (runFuel kayo_check_patterns_step __k) =
      match __kayo_fn_check_field_patterns_fuel __k fs seen env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_patterns_dispatch]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl

theorem check_field_patterns_request_run (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_field_patterns (ε := Empty) fs seen env) (runFuel kayo_check_patterns_step __k) = __kayo_fn_check_field_patterns_fuel __k fs seen env := by
  unfold KayoProg.run
  rw [check_field_patterns_request_eval]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl


theorem check_pattern_zero (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel 0 p env = .timeout := rfl

theorem check_pattern_raw_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_patterns_step (__k + 1) (.call_check_pattern p env) =
      tagOutcome kayo_check_patternsOut.ret_check_pattern (KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k) kayo_check_patternsOut.ret_check_pattern

theorem check_pattern_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel (__k + 1) p env = KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k) := by
  unfold __kayo_fn_check_pattern_fuel
  rw [check_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k) <;> rfl

theorem check_pattern_dispatch (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_patterns_step __k (.call_check_pattern p env) = tagOutcome kayo_check_patternsOut.ret_check_pattern (__kayo_fn_check_pattern_fuel __k p env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_pattern_raw_succ, check_pattern_succ]

theorem check_pattern_return_tag (__k : Nat) (p : KPat) (env : CheckEnv) (__out : kayo_check_patternsOut)
    (__h : runFuel kayo_check_patterns_step __k (.call_check_pattern p env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_pattern __v ∧ __kayo_fn_check_pattern_fuel __k p env = .ok __v := by
  rw [check_pattern_dispatch] at __h
  cases __r : __kayo_fn_check_pattern_fuel __k p env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_pattern (ε := ε) p env) (runFuel kayo_check_patterns_step __k) =
      match __kayo_fn_check_pattern_fuel __k p env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_pattern_dispatch]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl

theorem check_pattern_request_run (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_pattern (ε := Empty) p env) (runFuel kayo_check_patterns_step __k) = __kayo_fn_check_pattern_fuel __k p env := by
  unfold KayoProg.run
  rw [check_pattern_request_eval]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl


theorem bind_sub_pats_zero (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel 0 ps shs vars = .timeout := rfl

theorem bind_sub_pats_raw_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step (__k + 1) (.call_bind_sub_pats ps shs vars) =
      tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pats (KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) kayo_bind_sub_patsOut.ret_bind_sub_pats

theorem bind_sub_pats_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel (__k + 1) ps shs vars = KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) := by
  unfold __kayo_fn_bind_sub_pats_fuel
  rw [bind_sub_pats_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) <;> rfl

theorem bind_sub_pats_dispatch (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pats ps shs vars) = tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pats (__kayo_fn_bind_sub_pats_fuel __k ps shs vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pats_raw_succ, bind_sub_pats_succ]

theorem bind_sub_pats_return_tag (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patsOut)
    (__h : runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pats ps shs vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pats __v ∧ __kayo_fn_bind_sub_pats_fuel __k ps shs vars = .ok __v := by
  rw [bind_sub_pats_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pats_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pats (ε := ε) ps shs vars) (runFuel kayo_bind_sub_pats_step __k) =
      match __kayo_fn_bind_sub_pats_fuel __k ps shs vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pats_dispatch]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl

theorem bind_sub_pats_request_run (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pats (ε := Empty) ps shs vars) (runFuel kayo_bind_sub_pats_step __k) = __kayo_fn_bind_sub_pats_fuel __k ps shs vars := by
  unfold KayoProg.run
  rw [bind_sub_pats_request_eval]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl


theorem bind_sub_pat_zero (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel 0 pat shape vars = .timeout := rfl

theorem bind_sub_pat_raw_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step (__k + 1) (.call_bind_sub_pat pat shape vars) =
      tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pat (KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) kayo_bind_sub_patsOut.ret_bind_sub_pat

theorem bind_sub_pat_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel (__k + 1) pat shape vars = KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) := by
  unfold __kayo_fn_bind_sub_pat_fuel
  rw [bind_sub_pat_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) <;> rfl

theorem bind_sub_pat_dispatch (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pat pat shape vars) = tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pat (__kayo_fn_bind_sub_pat_fuel __k pat shape vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pat_raw_succ, bind_sub_pat_succ]

theorem bind_sub_pat_return_tag (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patsOut)
    (__h : runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pat pat shape vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pat __v ∧ __kayo_fn_bind_sub_pat_fuel __k pat shape vars = .ok __v := by
  rw [bind_sub_pat_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pat (ε := ε) pat shape vars) (runFuel kayo_bind_sub_pats_step __k) =
      match __kayo_fn_bind_sub_pat_fuel __k pat shape vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pat_dispatch]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl

theorem bind_sub_pat_request_run (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pat (ε := Empty) pat shape vars) (runFuel kayo_bind_sub_pats_step __k) = __kayo_fn_bind_sub_pat_fuel __k pat shape vars := by
  unfold KayoProg.run
  rw [bind_sub_pat_request_eval]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl


end KayoSpec
