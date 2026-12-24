module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_resource_calls_zero (todo : (List (ElabCall × (List (String × String))))) (calls : (List ElabCall)) (fns : (KayoMap String KFnDecl)) (env : CheckEnv) (seen : (KayoSet (String × (List (String × String))))) :
    __kayo_fn_check_resource_calls_fuel 0 todo calls fns env seen = .timeout := rfl

theorem check_resource_calls_raw_succ (__k : Nat) (todo : (List (ElabCall × (List (String × String))))) (calls : (List ElabCall)) (fns : (KayoMap String KFnDecl)) (env : CheckEnv) (seen : (KayoSet (String × (List (String × String))))) :
    runFuel kayo_check_resource_calls_step (__k + 1) (.call_check_resource_calls todo calls fns env seen) =
      tagOutcome kayo_check_resource_callsOut.ret_check_resource_calls (KayoProg.run (__kayo_body_check_resource_calls todo calls fns env seen) (runFuel kayo_check_resource_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_resource_calls todo calls fns env seen) (runFuel kayo_check_resource_calls_step __k) kayo_check_resource_callsOut.ret_check_resource_calls

theorem check_resource_calls_succ (__k : Nat) (todo : (List (ElabCall × (List (String × String))))) (calls : (List ElabCall)) (fns : (KayoMap String KFnDecl)) (env : CheckEnv) (seen : (KayoSet (String × (List (String × String))))) :
    __kayo_fn_check_resource_calls_fuel (__k + 1) todo calls fns env seen = KayoProg.run (__kayo_body_check_resource_calls todo calls fns env seen) (runFuel kayo_check_resource_calls_step __k) := by
  unfold __kayo_fn_check_resource_calls_fuel
  rw [check_resource_calls_raw_succ]
  cases KayoProg.run (__kayo_body_check_resource_calls todo calls fns env seen) (runFuel kayo_check_resource_calls_step __k) <;> rfl

theorem check_resource_calls_dispatch (__k : Nat) (todo : (List (ElabCall × (List (String × String))))) (calls : (List ElabCall)) (fns : (KayoMap String KFnDecl)) (env : CheckEnv) (seen : (KayoSet (String × (List (String × String))))) :
    runFuel kayo_check_resource_calls_step __k (.call_check_resource_calls todo calls fns env seen) = tagOutcome kayo_check_resource_callsOut.ret_check_resource_calls (__kayo_fn_check_resource_calls_fuel __k todo calls fns env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_resource_calls_raw_succ, check_resource_calls_succ]

theorem check_resource_calls_return_tag (__k : Nat) (todo : (List (ElabCall × (List (String × String))))) (calls : (List ElabCall)) (fns : (KayoMap String KFnDecl)) (env : CheckEnv) (seen : (KayoSet (String × (List (String × String))))) (__out : kayo_check_resource_callsOut)
    (__h : runFuel kayo_check_resource_calls_step __k (.call_check_resource_calls todo calls fns env seen) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_resource_calls __v ∧ __kayo_fn_check_resource_calls_fuel __k todo calls fns env seen = .ok __v := by
  rw [check_resource_calls_dispatch] at __h
  cases __r : __kayo_fn_check_resource_calls_fuel __k todo calls fns env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_resource_calls_request_eval {ε : Type} (__k : Nat) (todo : (List (ElabCall × (List (String × String))))) (calls : (List ElabCall)) (fns : (KayoMap String KFnDecl)) (env : CheckEnv) (seen : (KayoSet (String × (List (String × String))))) :
    KayoProg.eval (__kayo_req_check_resource_calls (ε := ε) todo calls fns env seen) (runFuel kayo_check_resource_calls_step __k) =
      match __kayo_fn_check_resource_calls_fuel __k todo calls fns env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_resource_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_resource_calls_dispatch]
  cases __kayo_fn_check_resource_calls_fuel __k todo calls fns env seen <;> rfl

theorem check_resource_calls_request_run (__k : Nat) (todo : (List (ElabCall × (List (String × String))))) (calls : (List ElabCall)) (fns : (KayoMap String KFnDecl)) (env : CheckEnv) (seen : (KayoSet (String × (List (String × String))))) :
    KayoProg.run (__kayo_req_check_resource_calls (ε := Empty) todo calls fns env seen) (runFuel kayo_check_resource_calls_step __k) = __kayo_fn_check_resource_calls_fuel __k todo calls fns env seen := by
  unfold KayoProg.run
  rw [check_resource_calls_request_eval]
  cases __kayo_fn_check_resource_calls_fuel __k todo calls fns env seen <;> rfl


theorem v2_grammar_syms_names_zero (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_syms_names_fuel 0 syms rhs acc = .timeout := rfl

theorem v2_grammar_syms_names_raw_succ (__k : Nat) (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_syms_names_step (__k + 1) (.call_v2_grammar_syms_names syms rhs acc) =
      tagOutcome kayo_v2_grammar_syms_namesOut.ret_v2_grammar_syms_names (KayoProg.run (__kayo_body_v2_grammar_syms_names syms rhs acc) (runFuel kayo_v2_grammar_syms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_grammar_syms_names syms rhs acc) (runFuel kayo_v2_grammar_syms_names_step __k) kayo_v2_grammar_syms_namesOut.ret_v2_grammar_syms_names

theorem v2_grammar_syms_names_succ (__k : Nat) (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_syms_names_fuel (__k + 1) syms rhs acc = KayoProg.run (__kayo_body_v2_grammar_syms_names syms rhs acc) (runFuel kayo_v2_grammar_syms_names_step __k) := by
  unfold __kayo_fn_v2_grammar_syms_names_fuel
  rw [v2_grammar_syms_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_grammar_syms_names syms rhs acc) (runFuel kayo_v2_grammar_syms_names_step __k) <;> rfl

theorem v2_grammar_syms_names_dispatch (__k : Nat) (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_syms_names_step __k (.call_v2_grammar_syms_names syms rhs acc) = tagOutcome kayo_v2_grammar_syms_namesOut.ret_v2_grammar_syms_names (__kayo_fn_v2_grammar_syms_names_fuel __k syms rhs acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_grammar_syms_names_raw_succ, v2_grammar_syms_names_succ]

theorem v2_grammar_syms_names_return_tag (__k : Nat) (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) (__out : kayo_v2_grammar_syms_namesOut)
    (__h : runFuel kayo_v2_grammar_syms_names_step __k (.call_v2_grammar_syms_names syms rhs acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_grammar_syms_names __v ∧ __kayo_fn_v2_grammar_syms_names_fuel __k syms rhs acc = .ok __v := by
  rw [v2_grammar_syms_names_dispatch] at __h
  cases __r : __kayo_fn_v2_grammar_syms_names_fuel __k syms rhs acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_grammar_syms_names_request_eval {ε : Type} (__k : Nat) (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_grammar_syms_names (ε := ε) syms rhs acc) (runFuel kayo_v2_grammar_syms_names_step __k) =
      match __kayo_fn_v2_grammar_syms_names_fuel __k syms rhs acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_grammar_syms_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_grammar_syms_names_dispatch]
  cases __kayo_fn_v2_grammar_syms_names_fuel __k syms rhs acc <;> rfl

theorem v2_grammar_syms_names_request_run (__k : Nat) (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_grammar_syms_names (ε := Empty) syms rhs acc) (runFuel kayo_v2_grammar_syms_names_step __k) = __kayo_fn_v2_grammar_syms_names_fuel __k syms rhs acc := by
  unfold KayoProg.run
  rw [v2_grammar_syms_names_request_eval]
  cases __kayo_fn_v2_grammar_syms_names_fuel __k syms rhs acc <;> rfl


theorem v2_diffs_names_zero (ds : (List KTapeDiff)) (acc : (KayoSet String)) :
    __kayo_fn_v2_diffs_names_fuel 0 ds acc = .timeout := rfl

theorem v2_diffs_names_raw_succ (__k : Nat) (ds : (List KTapeDiff)) (acc : (KayoSet String)) :
    runFuel kayo_v2_diffs_names_step (__k + 1) (.call_v2_diffs_names ds acc) =
      tagOutcome kayo_v2_diffs_namesOut.ret_v2_diffs_names (KayoProg.run (__kayo_body_v2_diffs_names ds acc) (runFuel kayo_v2_diffs_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_diffs_names ds acc) (runFuel kayo_v2_diffs_names_step __k) kayo_v2_diffs_namesOut.ret_v2_diffs_names

theorem v2_diffs_names_succ (__k : Nat) (ds : (List KTapeDiff)) (acc : (KayoSet String)) :
    __kayo_fn_v2_diffs_names_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_v2_diffs_names ds acc) (runFuel kayo_v2_diffs_names_step __k) := by
  unfold __kayo_fn_v2_diffs_names_fuel
  rw [v2_diffs_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_diffs_names ds acc) (runFuel kayo_v2_diffs_names_step __k) <;> rfl

theorem v2_diffs_names_dispatch (__k : Nat) (ds : (List KTapeDiff)) (acc : (KayoSet String)) :
    runFuel kayo_v2_diffs_names_step __k (.call_v2_diffs_names ds acc) = tagOutcome kayo_v2_diffs_namesOut.ret_v2_diffs_names (__kayo_fn_v2_diffs_names_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_diffs_names_raw_succ, v2_diffs_names_succ]

theorem v2_diffs_names_return_tag (__k : Nat) (ds : (List KTapeDiff)) (acc : (KayoSet String)) (__out : kayo_v2_diffs_namesOut)
    (__h : runFuel kayo_v2_diffs_names_step __k (.call_v2_diffs_names ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_diffs_names __v ∧ __kayo_fn_v2_diffs_names_fuel __k ds acc = .ok __v := by
  rw [v2_diffs_names_dispatch] at __h
  cases __r : __kayo_fn_v2_diffs_names_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_diffs_names_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_diffs_names (ε := ε) ds acc) (runFuel kayo_v2_diffs_names_step __k) =
      match __kayo_fn_v2_diffs_names_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_diffs_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_diffs_names_dispatch]
  cases __kayo_fn_v2_diffs_names_fuel __k ds acc <;> rfl

theorem v2_diffs_names_request_run (__k : Nat) (ds : (List KTapeDiff)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_diffs_names (ε := Empty) ds acc) (runFuel kayo_v2_diffs_names_step __k) = __kayo_fn_v2_diffs_names_fuel __k ds acc := by
  unfold KayoProg.run
  rw [v2_diffs_names_request_eval]
  cases __kayo_fn_v2_diffs_names_fuel __k ds acc <;> rfl


end KayoSpec
