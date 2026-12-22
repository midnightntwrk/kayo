module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_grammar_rhs_pipes_zero (rhs : KGrammarRhs) :
    __kayo_fn_desugar_grammar_rhs_pipes_fuel 0 rhs = .timeout := rfl

theorem desugar_grammar_rhs_pipes_raw_succ (__k : Nat) (rhs : KGrammarRhs) :
    runFuel kayo_desugar_grammar_rhs_pipes_step (__k + 1) (.call_desugar_grammar_rhs_pipes rhs) =
      tagOutcome kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes (KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes

theorem desugar_grammar_rhs_pipes_succ (__k : Nat) (rhs : KGrammarRhs) :
    __kayo_fn_desugar_grammar_rhs_pipes_fuel (__k + 1) rhs = KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_rhs_pipes_fuel
  rw [desugar_grammar_rhs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) <;> rfl

theorem desugar_grammar_rhs_pipes_dispatch (__k : Nat) (rhs : KGrammarRhs) :
    runFuel kayo_desugar_grammar_rhs_pipes_step __k (.call_desugar_grammar_rhs_pipes rhs) = tagOutcome kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes (__kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_rhs_pipes_raw_succ, desugar_grammar_rhs_pipes_succ]

theorem desugar_grammar_rhs_pipes_return_tag (__k : Nat) (rhs : KGrammarRhs) (__out : kayo_desugar_grammar_rhs_pipesOut)
    (__h : runFuel kayo_desugar_grammar_rhs_pipes_step __k (.call_desugar_grammar_rhs_pipes rhs) = .ok __out) :
    ∃ __v : (Except String KGrammarRhs), __out = .ret_desugar_grammar_rhs_pipes __v ∧ __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs = .ok __v := by
  rw [desugar_grammar_rhs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_rhs_pipes_request_eval {ε : Type} (__k : Nat) (rhs : KGrammarRhs) :
    KayoProg.eval (__kayo_req_desugar_grammar_rhs_pipes (ε := ε) rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) =
      match __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_rhs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_rhs_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rfl

theorem desugar_grammar_rhs_pipes_request_run (__k : Nat) (rhs : KGrammarRhs) :
    KayoProg.run (__kayo_req_desugar_grammar_rhs_pipes (ε := Empty) rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) = __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs := by
  unfold KayoProg.run
  rw [desugar_grammar_rhs_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rfl


theorem kind_mark_args_zero (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_args_fuel 0 args declared n decl params arity kinds = .timeout := rfl

theorem kind_mark_args_raw_succ (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_args_step (__k + 1) (.call_kind_mark_args args declared n decl params arity kinds) =
      tagOutcome kayo_kind_mark_argsOut.ret_kind_mark_args (KayoProg.run (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) kayo_kind_mark_argsOut.ret_kind_mark_args

theorem kind_mark_args_succ (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_args_fuel (__k + 1) args declared n decl params arity kinds = KayoProg.run (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) := by
  unfold __kayo_fn_kind_mark_args_fuel
  rw [kind_mark_args_raw_succ]
  cases KayoProg.run (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) <;> rfl

theorem kind_mark_args_dispatch (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_args_step __k (.call_kind_mark_args args declared n decl params arity kinds) = tagOutcome kayo_kind_mark_argsOut.ret_kind_mark_args (__kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [kind_mark_args_raw_succ, kind_mark_args_succ]

theorem kind_mark_args_return_tag (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) (__out : kayo_kind_mark_argsOut)
    (__h : runFuel kayo_kind_mark_args_step __k (.call_kind_mark_args args declared n decl params arity kinds) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_kind_mark_args __v ∧ __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds = .ok __v := by
  rw [kind_mark_args_dispatch] at __h
  cases __r : __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem kind_mark_args_request_eval {ε : Type} (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.eval (__kayo_req_kind_mark_args (ε := ε) args declared n decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) =
      match __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_kind_mark_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, kind_mark_args_dispatch]
  cases __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds <;> rfl

theorem kind_mark_args_request_run (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.run (__kayo_req_kind_mark_args (ε := Empty) args declared n decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) = __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds := by
  unfold KayoProg.run
  rw [kind_mark_args_request_eval]
  cases __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds <;> rfl


theorem kind_mark_zero (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_fuel 0 t decl params arity kinds = .timeout := rfl

theorem kind_mark_raw_succ (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_args_step (__k + 1) (.call_kind_mark t decl params arity kinds) =
      tagOutcome kayo_kind_mark_argsOut.ret_kind_mark (KayoProg.run (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) kayo_kind_mark_argsOut.ret_kind_mark

theorem kind_mark_succ (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_fuel (__k + 1) t decl params arity kinds = KayoProg.run (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) := by
  unfold __kayo_fn_kind_mark_fuel
  rw [kind_mark_raw_succ]
  cases KayoProg.run (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) <;> rfl

theorem kind_mark_dispatch (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_args_step __k (.call_kind_mark t decl params arity kinds) = tagOutcome kayo_kind_mark_argsOut.ret_kind_mark (__kayo_fn_kind_mark_fuel __k t decl params arity kinds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [kind_mark_raw_succ, kind_mark_succ]

theorem kind_mark_return_tag (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) (__out : kayo_kind_mark_argsOut)
    (__h : runFuel kayo_kind_mark_args_step __k (.call_kind_mark t decl params arity kinds) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_kind_mark __v ∧ __kayo_fn_kind_mark_fuel __k t decl params arity kinds = .ok __v := by
  rw [kind_mark_dispatch] at __h
  cases __r : __kayo_fn_kind_mark_fuel __k t decl params arity kinds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem kind_mark_request_eval {ε : Type} (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.eval (__kayo_req_kind_mark (ε := ε) t decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) =
      match __kayo_fn_kind_mark_fuel __k t decl params arity kinds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_kind_mark KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, kind_mark_dispatch]
  cases __kayo_fn_kind_mark_fuel __k t decl params arity kinds <;> rfl

theorem kind_mark_request_run (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.run (__kayo_req_kind_mark (ε := Empty) t decl params arity kinds) (runFuel kayo_kind_mark_args_step __k) = __kayo_fn_kind_mark_fuel __k t decl params arity kinds := by
  unfold KayoProg.run
  rw [kind_mark_request_eval]
  cases __kayo_fn_kind_mark_fuel __k t decl params arity kinds <;> rfl


theorem desugar_law_body_pipes_zero (body : KLawBody) :
    __kayo_fn_desugar_law_body_pipes_fuel 0 body = .timeout := rfl

theorem desugar_law_body_pipes_raw_succ (__k : Nat) (body : KLawBody) :
    runFuel kayo_desugar_law_body_pipes_step (__k + 1) (.call_desugar_law_body_pipes body) =
      tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes

theorem desugar_law_body_pipes_succ (__k : Nat) (body : KLawBody) :
    __kayo_fn_desugar_law_body_pipes_fuel (__k + 1) body = KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) := by
  unfold __kayo_fn_desugar_law_body_pipes_fuel
  rw [desugar_law_body_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) <;> rfl

theorem desugar_law_body_pipes_dispatch (__k : Nat) (body : KLawBody) :
    runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body) = tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (__kayo_fn_desugar_law_body_pipes_fuel __k body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_law_body_pipes_raw_succ, desugar_law_body_pipes_succ]

theorem desugar_law_body_pipes_return_tag (__k : Nat) (body : KLawBody) (__out : kayo_desugar_law_body_pipesOut)
    (__h : runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body) = .ok __out) :
    ∃ __v : (Except String KLawBody), __out = .ret_desugar_law_body_pipes __v ∧ __kayo_fn_desugar_law_body_pipes_fuel __k body = .ok __v := by
  rw [desugar_law_body_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_law_body_pipes_request_eval {ε : Type} (__k : Nat) (body : KLawBody) :
    KayoProg.eval (__kayo_req_desugar_law_body_pipes (ε := ε) body) (runFuel kayo_desugar_law_body_pipes_step __k) =
      match __kayo_fn_desugar_law_body_pipes_fuel __k body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_law_body_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_law_body_pipes_dispatch]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rfl

theorem desugar_law_body_pipes_request_run (__k : Nat) (body : KLawBody) :
    KayoProg.run (__kayo_req_desugar_law_body_pipes (ε := Empty) body) (runFuel kayo_desugar_law_body_pipes_step __k) = __kayo_fn_desugar_law_body_pipes_fuel __k body := by
  unfold KayoProg.run
  rw [desugar_law_body_pipes_request_eval]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rfl


end KayoSpec
