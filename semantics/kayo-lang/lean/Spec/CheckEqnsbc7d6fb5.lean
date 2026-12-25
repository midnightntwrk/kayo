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

theorem bind_sub_pat_zero (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    __kayo_fn_bind_sub_pat_fuel 0 pat shape vars env = .timeout := rfl

theorem bind_sub_pat_raw_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    runFuel kayo_bind_sub_pat_step (__k + 1) (.call_bind_sub_pat pat shape vars env) =
      tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pat (KayoProg.run (__kayo_body_bind_sub_pat pat shape vars env) (runFuel kayo_bind_sub_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pat pat shape vars env) (runFuel kayo_bind_sub_pat_step __k) kayo_bind_sub_patOut.ret_bind_sub_pat

theorem bind_sub_pat_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    __kayo_fn_bind_sub_pat_fuel (__k + 1) pat shape vars env = KayoProg.run (__kayo_body_bind_sub_pat pat shape vars env) (runFuel kayo_bind_sub_pat_step __k) := by
  unfold __kayo_fn_bind_sub_pat_fuel
  rw [bind_sub_pat_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pat pat shape vars env) (runFuel kayo_bind_sub_pat_step __k) <;> rfl

theorem bind_sub_pat_dispatch (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pat pat shape vars env) = tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pat (__kayo_fn_bind_sub_pat_fuel __k pat shape vars env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pat_raw_succ, bind_sub_pat_succ]

theorem bind_sub_pat_return_tag (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (env : CheckEnv) (__out : kayo_bind_sub_patOut)
    (__h : runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pat pat shape vars env) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pat __v ∧ __kayo_fn_bind_sub_pat_fuel __k pat shape vars env = .ok __v := by
  rw [bind_sub_pat_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pat_fuel __k pat shape vars env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_bind_sub_pat (ε := ε) pat shape vars env) (runFuel kayo_bind_sub_pat_step __k) =
      match __kayo_fn_bind_sub_pat_fuel __k pat shape vars env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pat_dispatch]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars env <;> rfl

theorem bind_sub_pat_request_run (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_bind_sub_pat (ε := Empty) pat shape vars env) (runFuel kayo_bind_sub_pat_step __k) = __kayo_fn_bind_sub_pat_fuel __k pat shape vars env := by
  unfold KayoProg.run
  rw [bind_sub_pat_request_eval]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars env <;> rfl


theorem bind_sub_pats_zero (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    __kayo_fn_bind_sub_pats_fuel 0 ps shs vars env = .timeout := rfl

theorem bind_sub_pats_raw_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    runFuel kayo_bind_sub_pat_step (__k + 1) (.call_bind_sub_pats ps shs vars env) =
      tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pats (KayoProg.run (__kayo_body_bind_sub_pats ps shs vars env) (runFuel kayo_bind_sub_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pats ps shs vars env) (runFuel kayo_bind_sub_pat_step __k) kayo_bind_sub_patOut.ret_bind_sub_pats

theorem bind_sub_pats_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    __kayo_fn_bind_sub_pats_fuel (__k + 1) ps shs vars env = KayoProg.run (__kayo_body_bind_sub_pats ps shs vars env) (runFuel kayo_bind_sub_pat_step __k) := by
  unfold __kayo_fn_bind_sub_pats_fuel
  rw [bind_sub_pats_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pats ps shs vars env) (runFuel kayo_bind_sub_pat_step __k) <;> rfl

theorem bind_sub_pats_dispatch (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pats ps shs vars env) = tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pats (__kayo_fn_bind_sub_pats_fuel __k ps shs vars env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pats_raw_succ, bind_sub_pats_succ]

theorem bind_sub_pats_return_tag (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (env : CheckEnv) (__out : kayo_bind_sub_patOut)
    (__h : runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pats ps shs vars env) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pats __v ∧ __kayo_fn_bind_sub_pats_fuel __k ps shs vars env = .ok __v := by
  rw [bind_sub_pats_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pats_fuel __k ps shs vars env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pats_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_bind_sub_pats (ε := ε) ps shs vars env) (runFuel kayo_bind_sub_pat_step __k) =
      match __kayo_fn_bind_sub_pats_fuel __k ps shs vars env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pats_dispatch]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars env <;> rfl

theorem bind_sub_pats_request_run (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_bind_sub_pats (ε := Empty) ps shs vars env) (runFuel kayo_bind_sub_pat_step __k) = __kayo_fn_bind_sub_pats_fuel __k ps shs vars env := by
  unfold KayoProg.run
  rw [bind_sub_pats_request_eval]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars env <;> rfl


theorem v2_grammar_rhs_names_zero (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_rhs_names_fuel 0 rhs acc = .timeout := rfl

theorem v2_grammar_rhs_names_raw_succ (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_rhs_names_step (__k + 1) (.call_v2_grammar_rhs_names rhs acc) =
      tagOutcome kayo_v2_grammar_rhs_namesOut.ret_v2_grammar_rhs_names (KayoProg.run (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) kayo_v2_grammar_rhs_namesOut.ret_v2_grammar_rhs_names

theorem v2_grammar_rhs_names_succ (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_rhs_names_fuel (__k + 1) rhs acc = KayoProg.run (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) := by
  unfold __kayo_fn_v2_grammar_rhs_names_fuel
  rw [v2_grammar_rhs_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) <;> rfl

theorem v2_grammar_rhs_names_dispatch (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_rhs_names_step __k (.call_v2_grammar_rhs_names rhs acc) = tagOutcome kayo_v2_grammar_rhs_namesOut.ret_v2_grammar_rhs_names (__kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_grammar_rhs_names_raw_succ, v2_grammar_rhs_names_succ]

theorem v2_grammar_rhs_names_return_tag (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) (__out : kayo_v2_grammar_rhs_namesOut)
    (__h : runFuel kayo_v2_grammar_rhs_names_step __k (.call_v2_grammar_rhs_names rhs acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_grammar_rhs_names __v ∧ __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc = .ok __v := by
  rw [v2_grammar_rhs_names_dispatch] at __h
  cases __r : __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_grammar_rhs_names_request_eval {ε : Type} (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_grammar_rhs_names (ε := ε) rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) =
      match __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_grammar_rhs_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_grammar_rhs_names_dispatch]
  cases __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc <;> rfl

theorem v2_grammar_rhs_names_request_run (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_grammar_rhs_names (ε := Empty) rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) = __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc := by
  unfold KayoProg.run
  rw [v2_grammar_rhs_names_request_eval]
  cases __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc <;> rfl


end KayoSpec
