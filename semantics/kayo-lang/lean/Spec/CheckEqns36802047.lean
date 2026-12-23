module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_top_items_pipes_zero (items : (List KTopItem)) :
    __kayo_fn_desugar_top_items_pipes_fuel 0 items = .timeout := rfl

theorem desugar_top_items_pipes_raw_succ (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_desugar_top_items_pipes_step (__k + 1) (.call_desugar_top_items_pipes items) =
      tagOutcome kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes (KayoProg.run (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k) kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes

theorem desugar_top_items_pipes_succ (__k : Nat) (items : (List KTopItem)) :
    __kayo_fn_desugar_top_items_pipes_fuel (__k + 1) items = KayoProg.run (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_top_items_pipes_fuel
  rw [desugar_top_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k) <;> rfl

theorem desugar_top_items_pipes_dispatch (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_desugar_top_items_pipes_step __k (.call_desugar_top_items_pipes items) = tagOutcome kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes (__kayo_fn_desugar_top_items_pipes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_top_items_pipes_raw_succ, desugar_top_items_pipes_succ]

theorem desugar_top_items_pipes_return_tag (__k : Nat) (items : (List KTopItem)) (__out : kayo_desugar_top_items_pipesOut)
    (__h : runFuel kayo_desugar_top_items_pipes_step __k (.call_desugar_top_items_pipes items) = .ok __out) :
    ∃ __v : (Except String (List KTopItem)), __out = .ret_desugar_top_items_pipes __v ∧ __kayo_fn_desugar_top_items_pipes_fuel __k items = .ok __v := by
  rw [desugar_top_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_top_items_pipes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_top_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) :
    KayoProg.eval (__kayo_req_desugar_top_items_pipes (ε := ε) items) (runFuel kayo_desugar_top_items_pipes_step __k) =
      match __kayo_fn_desugar_top_items_pipes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_top_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_top_items_pipes_dispatch]
  cases __kayo_fn_desugar_top_items_pipes_fuel __k items <;> rfl

theorem desugar_top_items_pipes_request_run (__k : Nat) (items : (List KTopItem)) :
    KayoProg.run (__kayo_req_desugar_top_items_pipes (ε := Empty) items) (runFuel kayo_desugar_top_items_pipes_step __k) = __kayo_fn_desugar_top_items_pipes_fuel __k items := by
  unfold KayoProg.run
  rw [desugar_top_items_pipes_request_eval]
  cases __kayo_fn_desugar_top_items_pipes_fuel __k items <;> rfl


theorem widen_shape_zero (sh : SubValShape) (env : CheckEnv) :
    __kayo_fn_widen_shape_fuel 0 sh env = .timeout := rfl

theorem widen_shape_raw_succ (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    runFuel kayo_widen_shape_step (__k + 1) (.call_widen_shape sh env) =
      tagOutcome kayo_widen_shapeOut.ret_widen_shape (KayoProg.run (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k) kayo_widen_shapeOut.ret_widen_shape

theorem widen_shape_succ (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    __kayo_fn_widen_shape_fuel (__k + 1) sh env = KayoProg.run (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k) := by
  unfold __kayo_fn_widen_shape_fuel
  rw [widen_shape_raw_succ]
  cases KayoProg.run (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k) <;> rfl

theorem widen_shape_dispatch (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    runFuel kayo_widen_shape_step __k (.call_widen_shape sh env) = tagOutcome kayo_widen_shapeOut.ret_widen_shape (__kayo_fn_widen_shape_fuel __k sh env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [widen_shape_raw_succ, widen_shape_succ]

theorem widen_shape_return_tag (__k : Nat) (sh : SubValShape) (env : CheckEnv) (__out : kayo_widen_shapeOut)
    (__h : runFuel kayo_widen_shape_step __k (.call_widen_shape sh env) = .ok __out) :
    ∃ __v : SubValShape, __out = .ret_widen_shape __v ∧ __kayo_fn_widen_shape_fuel __k sh env = .ok __v := by
  rw [widen_shape_dispatch] at __h
  cases __r : __kayo_fn_widen_shape_fuel __k sh env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem widen_shape_request_eval {ε : Type} (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_widen_shape (ε := ε) sh env) (runFuel kayo_widen_shape_step __k) =
      match __kayo_fn_widen_shape_fuel __k sh env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_widen_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, widen_shape_dispatch]
  cases __kayo_fn_widen_shape_fuel __k sh env <;> rfl

theorem widen_shape_request_run (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    KayoProg.run (__kayo_req_widen_shape (ε := Empty) sh env) (runFuel kayo_widen_shape_step __k) = __kayo_fn_widen_shape_fuel __k sh env := by
  unfold KayoProg.run
  rw [widen_shape_request_eval]
  cases __kayo_fn_widen_shape_fuel __k sh env <;> rfl


theorem collect_tape_decl_names_zero (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    __kayo_fn_collect_tape_decl_names_fuel 0 ts seen_groups visiting acc = .timeout := rfl

theorem collect_tape_decl_names_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    runFuel kayo_collect_tape_decl_names_step (__k + 1) (.call_collect_tape_decl_names ts seen_groups visiting acc) =
      tagOutcome kayo_collect_tape_decl_namesOut.ret_collect_tape_decl_names (KayoProg.run (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) kayo_collect_tape_decl_namesOut.ret_collect_tape_decl_names

theorem collect_tape_decl_names_succ (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    __kayo_fn_collect_tape_decl_names_fuel (__k + 1) ts seen_groups visiting acc = KayoProg.run (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) := by
  unfold __kayo_fn_collect_tape_decl_names_fuel
  rw [collect_tape_decl_names_raw_succ]
  cases KayoProg.run (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) <;> rfl

theorem collect_tape_decl_names_dispatch (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    runFuel kayo_collect_tape_decl_names_step __k (.call_collect_tape_decl_names ts seen_groups visiting acc) = tagOutcome kayo_collect_tape_decl_namesOut.ret_collect_tape_decl_names (__kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_tape_decl_names_raw_succ, collect_tape_decl_names_succ]

theorem collect_tape_decl_names_return_tag (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) (__out : kayo_collect_tape_decl_namesOut)
    (__h : runFuel kayo_collect_tape_decl_names_step __k (.call_collect_tape_decl_names ts seen_groups visiting acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_collect_tape_decl_names __v ∧ __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc = .ok __v := by
  rw [collect_tape_decl_names_dispatch] at __h
  cases __r : __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_tape_decl_names_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    KayoProg.eval (__kayo_req_collect_tape_decl_names (ε := ε) ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) =
      match __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_tape_decl_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_tape_decl_names_dispatch]
  cases __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc <;> rfl

theorem collect_tape_decl_names_request_run (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    KayoProg.run (__kayo_req_collect_tape_decl_names (ε := Empty) ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) = __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc := by
  unfold KayoProg.run
  rw [collect_tape_decl_names_request_eval]
  cases __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc <;> rfl


theorem desugar_grammar_syms_pipes_zero (syms : (List KGrammarSym)) :
    __kayo_fn_desugar_grammar_syms_pipes_fuel 0 syms = .timeout := rfl

theorem desugar_grammar_syms_pipes_raw_succ (__k : Nat) (syms : (List KGrammarSym)) :
    runFuel kayo_desugar_grammar_syms_pipes_step (__k + 1) (.call_desugar_grammar_syms_pipes syms) =
      tagOutcome kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes (KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes

theorem desugar_grammar_syms_pipes_succ (__k : Nat) (syms : (List KGrammarSym)) :
    __kayo_fn_desugar_grammar_syms_pipes_fuel (__k + 1) syms = KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_syms_pipes_fuel
  rw [desugar_grammar_syms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) <;> rfl

theorem desugar_grammar_syms_pipes_dispatch (__k : Nat) (syms : (List KGrammarSym)) :
    runFuel kayo_desugar_grammar_syms_pipes_step __k (.call_desugar_grammar_syms_pipes syms) = tagOutcome kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes (__kayo_fn_desugar_grammar_syms_pipes_fuel __k syms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_syms_pipes_raw_succ, desugar_grammar_syms_pipes_succ]

theorem desugar_grammar_syms_pipes_return_tag (__k : Nat) (syms : (List KGrammarSym)) (__out : kayo_desugar_grammar_syms_pipesOut)
    (__h : runFuel kayo_desugar_grammar_syms_pipes_step __k (.call_desugar_grammar_syms_pipes syms) = .ok __out) :
    ∃ __v : (Except String (List KGrammarSym)), __out = .ret_desugar_grammar_syms_pipes __v ∧ __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms = .ok __v := by
  rw [desugar_grammar_syms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_syms_pipes_request_eval {ε : Type} (__k : Nat) (syms : (List KGrammarSym)) :
    KayoProg.eval (__kayo_req_desugar_grammar_syms_pipes (ε := ε) syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) =
      match __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_syms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_syms_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms <;> rfl

theorem desugar_grammar_syms_pipes_request_run (__k : Nat) (syms : (List KGrammarSym)) :
    KayoProg.run (__kayo_req_desugar_grammar_syms_pipes (ε := Empty) syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) = __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms := by
  unfold KayoProg.run
  rw [desugar_grammar_syms_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms <;> rfl


end KayoSpec
