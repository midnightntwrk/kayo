module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_tests_pipes_zero (tests : (List KTestDecl)) :
    __kayo_fn_desugar_tests_pipes_fuel 0 tests = .timeout := rfl

theorem desugar_tests_pipes_raw_succ (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_desugar_tests_pipes_step (__k + 1) (.call_desugar_tests_pipes tests) =
      tagOutcome kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes (KayoProg.run (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k) kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes

theorem desugar_tests_pipes_succ (__k : Nat) (tests : (List KTestDecl)) :
    __kayo_fn_desugar_tests_pipes_fuel (__k + 1) tests = KayoProg.run (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k) := by
  unfold __kayo_fn_desugar_tests_pipes_fuel
  rw [desugar_tests_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k) <;> rfl

theorem desugar_tests_pipes_dispatch (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_desugar_tests_pipes_step __k (.call_desugar_tests_pipes tests) = tagOutcome kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes (__kayo_fn_desugar_tests_pipes_fuel __k tests) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tests_pipes_raw_succ, desugar_tests_pipes_succ]

theorem desugar_tests_pipes_return_tag (__k : Nat) (tests : (List KTestDecl)) (__out : kayo_desugar_tests_pipesOut)
    (__h : runFuel kayo_desugar_tests_pipes_step __k (.call_desugar_tests_pipes tests) = .ok __out) :
    ∃ __v : (Except String (List KTestDecl)), __out = .ret_desugar_tests_pipes __v ∧ __kayo_fn_desugar_tests_pipes_fuel __k tests = .ok __v := by
  rw [desugar_tests_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tests_pipes_fuel __k tests <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tests_pipes_request_eval {ε : Type} (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.eval (__kayo_req_desugar_tests_pipes (ε := ε) tests) (runFuel kayo_desugar_tests_pipes_step __k) =
      match __kayo_fn_desugar_tests_pipes_fuel __k tests with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tests_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tests_pipes_dispatch]
  cases __kayo_fn_desugar_tests_pipes_fuel __k tests <;> rfl

theorem desugar_tests_pipes_request_run (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.run (__kayo_req_desugar_tests_pipes (ε := Empty) tests) (runFuel kayo_desugar_tests_pipes_step __k) = __kayo_fn_desugar_tests_pipes_fuel __k tests := by
  unfold KayoProg.run
  rw [desugar_tests_pipes_request_eval]
  cases __kayo_fn_desugar_tests_pipes_fuel __k tests <;> rfl


theorem v2_grammar_names_zero (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_names_fuel 0 ds acc = .timeout := rfl

theorem v2_grammar_names_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_names_step (__k + 1) (.call_v2_grammar_names ds acc) =
      tagOutcome kayo_v2_grammar_namesOut.ret_v2_grammar_names (KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) kayo_v2_grammar_namesOut.ret_v2_grammar_names

theorem v2_grammar_names_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_names_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) := by
  unfold __kayo_fn_v2_grammar_names_fuel
  rw [v2_grammar_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) <;> rfl

theorem v2_grammar_names_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_names_step __k (.call_v2_grammar_names ds acc) = tagOutcome kayo_v2_grammar_namesOut.ret_v2_grammar_names (__kayo_fn_v2_grammar_names_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_grammar_names_raw_succ, v2_grammar_names_succ]

theorem v2_grammar_names_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) (__out : kayo_v2_grammar_namesOut)
    (__h : runFuel kayo_v2_grammar_names_step __k (.call_v2_grammar_names ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_grammar_names __v ∧ __kayo_fn_v2_grammar_names_fuel __k ds acc = .ok __v := by
  rw [v2_grammar_names_dispatch] at __h
  cases __r : __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_grammar_names_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_grammar_names (ε := ε) ds acc) (runFuel kayo_v2_grammar_names_step __k) =
      match __kayo_fn_v2_grammar_names_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_grammar_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_grammar_names_dispatch]
  cases __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rfl

theorem v2_grammar_names_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_grammar_names (ε := Empty) ds acc) (runFuel kayo_v2_grammar_names_step __k) = __kayo_fn_v2_grammar_names_fuel __k ds acc := by
  unfold KayoProg.run
  rw [v2_grammar_names_request_eval]
  cases __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rfl


theorem v2_requal_type_zero (t : KType) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_type_fuel 0 t ren = .timeout := rfl

theorem v2_requal_type_raw_succ (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step (__k + 1) (.call_v2_requal_type t ren) =
      tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_type (KayoProg.run (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k) kayo_v2_requal_typeOut.ret_v2_requal_type

theorem v2_requal_type_succ (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_type_fuel (__k + 1) t ren = KayoProg.run (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k) := by
  unfold __kayo_fn_v2_requal_type_fuel
  rw [v2_requal_type_raw_succ]
  cases KayoProg.run (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k) <;> rfl

theorem v2_requal_type_dispatch (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step __k (.call_v2_requal_type t ren) = tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_type (__kayo_fn_v2_requal_type_fuel __k t ren) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_requal_type_raw_succ, v2_requal_type_succ]

theorem v2_requal_type_return_tag (__k : Nat) (t : KType) (ren : (KayoMap String String)) (__out : kayo_v2_requal_typeOut)
    (__h : runFuel kayo_v2_requal_type_step __k (.call_v2_requal_type t ren) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_requal_type __v ∧ __kayo_fn_v2_requal_type_fuel __k t ren = .ok __v := by
  rw [v2_requal_type_dispatch] at __h
  cases __r : __kayo_fn_v2_requal_type_fuel __k t ren <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_requal_type_request_eval {ε : Type} (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    KayoProg.eval (__kayo_req_v2_requal_type (ε := ε) t ren) (runFuel kayo_v2_requal_type_step __k) =
      match __kayo_fn_v2_requal_type_fuel __k t ren with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_requal_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_requal_type_dispatch]
  cases __kayo_fn_v2_requal_type_fuel __k t ren <;> rfl

theorem v2_requal_type_request_run (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    KayoProg.run (__kayo_req_v2_requal_type (ε := Empty) t ren) (runFuel kayo_v2_requal_type_step __k) = __kayo_fn_v2_requal_type_fuel __k t ren := by
  unfold KayoProg.run
  rw [v2_requal_type_request_eval]
  cases __kayo_fn_v2_requal_type_fuel __k t ren <;> rfl


theorem v2_requal_types_zero (ts : KTypeList) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_types_fuel 0 ts ren = .timeout := rfl

theorem v2_requal_types_raw_succ (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step (__k + 1) (.call_v2_requal_types ts ren) =
      tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_types (KayoProg.run (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k) kayo_v2_requal_typeOut.ret_v2_requal_types

theorem v2_requal_types_succ (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_types_fuel (__k + 1) ts ren = KayoProg.run (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k) := by
  unfold __kayo_fn_v2_requal_types_fuel
  rw [v2_requal_types_raw_succ]
  cases KayoProg.run (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k) <;> rfl

theorem v2_requal_types_dispatch (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step __k (.call_v2_requal_types ts ren) = tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_types (__kayo_fn_v2_requal_types_fuel __k ts ren) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_requal_types_raw_succ, v2_requal_types_succ]

theorem v2_requal_types_return_tag (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) (__out : kayo_v2_requal_typeOut)
    (__h : runFuel kayo_v2_requal_type_step __k (.call_v2_requal_types ts ren) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_requal_types __v ∧ __kayo_fn_v2_requal_types_fuel __k ts ren = .ok __v := by
  rw [v2_requal_types_dispatch] at __h
  cases __r : __kayo_fn_v2_requal_types_fuel __k ts ren <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_requal_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    KayoProg.eval (__kayo_req_v2_requal_types (ε := ε) ts ren) (runFuel kayo_v2_requal_type_step __k) =
      match __kayo_fn_v2_requal_types_fuel __k ts ren with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_requal_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_requal_types_dispatch]
  cases __kayo_fn_v2_requal_types_fuel __k ts ren <;> rfl

theorem v2_requal_types_request_run (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    KayoProg.run (__kayo_req_v2_requal_types (ε := Empty) ts ren) (runFuel kayo_v2_requal_type_step __k) = __kayo_fn_v2_requal_types_fuel __k ts ren := by
  unfold KayoProg.run
  rw [v2_requal_types_request_eval]
  cases __kayo_fn_v2_requal_types_fuel __k ts ren <;> rfl


end KayoSpec
