module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_grammar_sym_pipes_zero (sym : KGrammarSym) :
    __kayo_fn_desugar_grammar_sym_pipes_fuel 0 sym = .timeout := rfl

theorem desugar_grammar_sym_pipes_raw_succ (__k : Nat) (sym : KGrammarSym) :
    runFuel kayo_desugar_grammar_sym_pipes_step (__k + 1) (.call_desugar_grammar_sym_pipes sym) =
      tagOutcome kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes (KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes

theorem desugar_grammar_sym_pipes_succ (__k : Nat) (sym : KGrammarSym) :
    __kayo_fn_desugar_grammar_sym_pipes_fuel (__k + 1) sym = KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_sym_pipes_fuel
  rw [desugar_grammar_sym_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) <;> rfl

theorem desugar_grammar_sym_pipes_dispatch (__k : Nat) (sym : KGrammarSym) :
    runFuel kayo_desugar_grammar_sym_pipes_step __k (.call_desugar_grammar_sym_pipes sym) = tagOutcome kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes (__kayo_fn_desugar_grammar_sym_pipes_fuel __k sym) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_sym_pipes_raw_succ, desugar_grammar_sym_pipes_succ]

theorem desugar_grammar_sym_pipes_return_tag (__k : Nat) (sym : KGrammarSym) (__out : kayo_desugar_grammar_sym_pipesOut)
    (__h : runFuel kayo_desugar_grammar_sym_pipes_step __k (.call_desugar_grammar_sym_pipes sym) = .ok __out) :
    ∃ __v : (Except String KGrammarSym), __out = .ret_desugar_grammar_sym_pipes __v ∧ __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym = .ok __v := by
  rw [desugar_grammar_sym_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_sym_pipes_request_eval {ε : Type} (__k : Nat) (sym : KGrammarSym) :
    KayoProg.eval (__kayo_req_desugar_grammar_sym_pipes (ε := ε) sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) =
      match __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_sym_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_sym_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym <;> rfl

theorem desugar_grammar_sym_pipes_request_run (__k : Nat) (sym : KGrammarSym) :
    KayoProg.run (__kayo_req_desugar_grammar_sym_pipes (ε := Empty) sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) = __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym := by
  unfold KayoProg.run
  rw [desugar_grammar_sym_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym <;> rfl


theorem unify_type_zero (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_type_fuel 0 formal actual inferred bounds = .timeout := rfl

theorem unify_type_raw_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_type formal actual inferred bounds) =
      tagOutcome kayo_unify_typeOut.ret_unify_type (KayoProg.run (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_type

theorem unify_type_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_type_fuel (__k + 1) formal actual inferred bounds = KayoProg.run (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_type_fuel
  rw [unify_type_raw_succ]
  cases KayoProg.run (__kayo_body_unify_type formal actual inferred bounds) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_type_dispatch (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred bounds) = tagOutcome kayo_unify_typeOut.ret_unify_type (__kayo_fn_unify_type_fuel __k formal actual inferred bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_type_raw_succ, unify_type_succ]

theorem unify_type_return_tag (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred bounds) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_type __v ∧ __kayo_fn_unify_type_fuel __k formal actual inferred bounds = .ok __v := by
  rw [unify_type_dispatch] at __h
  cases __r : __kayo_fn_unify_type_fuel __k formal actual inferred bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_type_request_eval {ε : Type} (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_unify_type (ε := ε) formal actual inferred bounds) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_type_fuel __k formal actual inferred bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_type_dispatch]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred bounds <;> rfl

theorem unify_type_request_run (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_unify_type (ε := Empty) formal actual inferred bounds) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_type_fuel __k formal actual inferred bounds := by
  unfold KayoProg.run
  rw [unify_type_request_eval]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred bounds <;> rfl


theorem unify_types_zero (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_types_fuel 0 xs ys inferred bounds = .timeout := rfl

theorem unify_types_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_types xs ys inferred bounds) =
      tagOutcome kayo_unify_typeOut.ret_unify_types (KayoProg.run (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_types

theorem unify_types_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_unify_types_fuel (__k + 1) xs ys inferred bounds = KayoProg.run (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_types_fuel
  rw [unify_types_raw_succ]
  cases KayoProg.run (__kayo_body_unify_types xs ys inferred bounds) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_types_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred bounds) = tagOutcome kayo_unify_typeOut.ret_unify_types (__kayo_fn_unify_types_fuel __k xs ys inferred bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_types_raw_succ, unify_types_succ]

theorem unify_types_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred bounds) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_types __v ∧ __kayo_fn_unify_types_fuel __k xs ys inferred bounds = .ok __v := by
  rw [unify_types_dispatch] at __h
  cases __r : __kayo_fn_unify_types_fuel __k xs ys inferred bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_types_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_unify_types (ε := ε) xs ys inferred bounds) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_types_fuel __k xs ys inferred bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_types_dispatch]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred bounds <;> rfl

theorem unify_types_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_unify_types (ε := Empty) xs ys inferred bounds) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_types_fuel __k xs ys inferred bounds := by
  unfold KayoProg.run
  rw [unify_types_request_eval]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred bounds <;> rfl


end KayoSpec
