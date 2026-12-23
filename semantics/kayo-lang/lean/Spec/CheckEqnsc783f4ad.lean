module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ctor_enum_name_zero (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel 0 c i n = .timeout := rfl

theorem ctor_enum_name_raw_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step (__k + 1) (.call_ctor_enum_name c i n) =
      tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) kayo_ctor_enum_nameOut.ret_ctor_enum_name

theorem ctor_enum_name_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel (__k + 1) c i n = KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) := by
  unfold __kayo_fn_ctor_enum_name_fuel
  rw [ctor_enum_name_raw_succ]
  cases KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) <;> rfl

theorem ctor_enum_name_dispatch (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (__kayo_fn_ctor_enum_name_fuel __k c i n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ctor_enum_name_raw_succ, ctor_enum_name_succ]

theorem ctor_enum_name_return_tag (__k : Nat) (c : String) (i : UInt64) (n : UInt64) (__out : kayo_ctor_enum_nameOut)
    (__h : runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = .ok __out) :
    ∃ __v : String, __out = .ret_ctor_enum_name __v ∧ __kayo_fn_ctor_enum_name_fuel __k c i n = .ok __v := by
  rw [ctor_enum_name_dispatch] at __h
  cases __r : __kayo_fn_ctor_enum_name_fuel __k c i n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ctor_enum_name_request_eval {ε : Type} (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.eval (__kayo_req_ctor_enum_name (ε := ε) c i n) (runFuel kayo_ctor_enum_name_step __k) =
      match __kayo_fn_ctor_enum_name_fuel __k c i n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ctor_enum_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ctor_enum_name_dispatch]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl

theorem ctor_enum_name_request_run (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.run (__kayo_req_ctor_enum_name (ε := Empty) c i n) (runFuel kayo_ctor_enum_name_step __k) = __kayo_fn_ctor_enum_name_fuel __k c i n := by
  unfold KayoProg.run
  rw [ctor_enum_name_request_eval]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl


theorem desugar_hook_items_pipes_zero (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel 0 hs = .timeout := rfl

theorem desugar_hook_items_pipes_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step (__k + 1) (.call_desugar_hook_items_pipes hs) =
      tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes

theorem desugar_hook_items_pipes_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel (__k + 1) hs = KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_items_pipes_fuel
  rw [desugar_hook_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) <;> rfl

theorem desugar_hook_items_pipes_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (__kayo_fn_desugar_hook_items_pipes_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_items_pipes_raw_succ, desugar_hook_items_pipes_succ]

theorem desugar_hook_items_pipes_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_desugar_hook_items_pipesOut)
    (__h : runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = .ok __out) :
    ∃ __v : (Except String (List KHookItem)), __out = .ret_desugar_hook_items_pipes __v ∧ __kayo_fn_desugar_hook_items_pipes_fuel __k hs = .ok __v := by
  rw [desugar_hook_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_items_pipes_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_desugar_hook_items_pipes (ε := ε) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) =
      match __kayo_fn_desugar_hook_items_pipes_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_items_pipes_dispatch]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl

theorem desugar_hook_items_pipes_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_desugar_hook_items_pipes (ε := Empty) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) = __kayo_fn_desugar_hook_items_pipes_fuel __k hs := by
  unfold KayoProg.run
  rw [desugar_hook_items_pipes_request_eval]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl


theorem check_field_patterns_zero (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel 0 fs seen env = .timeout := rfl

theorem check_field_patterns_raw_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step (__k + 1) (.call_check_field_patterns fs seen env) =
      tagOutcome kayo_check_field_patternsOut.ret_check_field_patterns (KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k) kayo_check_field_patternsOut.ret_check_field_patterns

theorem check_field_patterns_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel (__k + 1) fs seen env = KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k) := by
  unfold __kayo_fn_check_field_patterns_fuel
  rw [check_field_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k) <;> rfl

theorem check_field_patterns_dispatch (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step __k (.call_check_field_patterns fs seen env) = tagOutcome kayo_check_field_patternsOut.ret_check_field_patterns (__kayo_fn_check_field_patterns_fuel __k fs seen env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_patterns_raw_succ, check_field_patterns_succ]

theorem check_field_patterns_return_tag (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) (__out : kayo_check_field_patternsOut)
    (__h : runFuel kayo_check_field_patterns_step __k (.call_check_field_patterns fs seen env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_field_patterns __v ∧ __kayo_fn_check_field_patterns_fuel __k fs seen env = .ok __v := by
  rw [check_field_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_patterns_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_field_patterns (ε := ε) fs seen env) (runFuel kayo_check_field_patterns_step __k) =
      match __kayo_fn_check_field_patterns_fuel __k fs seen env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_patterns_dispatch]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl

theorem check_field_patterns_request_run (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_field_patterns (ε := Empty) fs seen env) (runFuel kayo_check_field_patterns_step __k) = __kayo_fn_check_field_patterns_fuel __k fs seen env := by
  unfold KayoProg.run
  rw [check_field_patterns_request_eval]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl


theorem check_pattern_zero (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel 0 p env = .timeout := rfl

theorem check_pattern_raw_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step (__k + 1) (.call_check_pattern p env) =
      tagOutcome kayo_check_field_patternsOut.ret_check_pattern (KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k) kayo_check_field_patternsOut.ret_check_pattern

theorem check_pattern_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel (__k + 1) p env = KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k) := by
  unfold __kayo_fn_check_pattern_fuel
  rw [check_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k) <;> rfl

theorem check_pattern_dispatch (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step __k (.call_check_pattern p env) = tagOutcome kayo_check_field_patternsOut.ret_check_pattern (__kayo_fn_check_pattern_fuel __k p env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_pattern_raw_succ, check_pattern_succ]

theorem check_pattern_return_tag (__k : Nat) (p : KPat) (env : CheckEnv) (__out : kayo_check_field_patternsOut)
    (__h : runFuel kayo_check_field_patterns_step __k (.call_check_pattern p env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_pattern __v ∧ __kayo_fn_check_pattern_fuel __k p env = .ok __v := by
  rw [check_pattern_dispatch] at __h
  cases __r : __kayo_fn_check_pattern_fuel __k p env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_pattern (ε := ε) p env) (runFuel kayo_check_field_patterns_step __k) =
      match __kayo_fn_check_pattern_fuel __k p env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_pattern_dispatch]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl

theorem check_pattern_request_run (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_pattern (ε := Empty) p env) (runFuel kayo_check_field_patterns_step __k) = __kayo_fn_check_pattern_fuel __k p env := by
  unfold KayoProg.run
  rw [check_pattern_request_eval]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl


theorem check_patterns_zero (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel 0 ps env = .timeout := rfl

theorem check_patterns_raw_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step (__k + 1) (.call_check_patterns ps env) =
      tagOutcome kayo_check_field_patternsOut.ret_check_patterns (KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k) kayo_check_field_patternsOut.ret_check_patterns

theorem check_patterns_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel (__k + 1) ps env = KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k) := by
  unfold __kayo_fn_check_patterns_fuel
  rw [check_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k) <;> rfl

theorem check_patterns_dispatch (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step __k (.call_check_patterns ps env) = tagOutcome kayo_check_field_patternsOut.ret_check_patterns (__kayo_fn_check_patterns_fuel __k ps env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_patterns_raw_succ, check_patterns_succ]

theorem check_patterns_return_tag (__k : Nat) (ps : (List KPat)) (env : CheckEnv) (__out : kayo_check_field_patternsOut)
    (__h : runFuel kayo_check_field_patterns_step __k (.call_check_patterns ps env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_patterns __v ∧ __kayo_fn_check_patterns_fuel __k ps env = .ok __v := by
  rw [check_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_patterns_fuel __k ps env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_patterns_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_patterns (ε := ε) ps env) (runFuel kayo_check_field_patterns_step __k) =
      match __kayo_fn_check_patterns_fuel __k ps env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_patterns_dispatch]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl

theorem check_patterns_request_run (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_patterns (ε := Empty) ps env) (runFuel kayo_check_field_patterns_step __k) = __kayo_fn_check_patterns_fuel __k ps env := by
  unfold KayoProg.run
  rw [check_patterns_request_eval]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl


end KayoSpec
