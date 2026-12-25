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

theorem desugar_grammar_syms_pipes_zero (syms : (List KGrammarSym)) (cs : NatScope) :
    __kayo_fn_desugar_grammar_syms_pipes_fuel 0 syms cs = .timeout := rfl

theorem desugar_grammar_syms_pipes_raw_succ (__k : Nat) (syms : (List KGrammarSym)) (cs : NatScope) :
    runFuel kayo_desugar_grammar_syms_pipes_step (__k + 1) (.call_desugar_grammar_syms_pipes syms cs) =
      tagOutcome kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes (KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms cs) (runFuel kayo_desugar_grammar_syms_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_syms_pipes syms cs) (runFuel kayo_desugar_grammar_syms_pipes_step __k) kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes

theorem desugar_grammar_syms_pipes_succ (__k : Nat) (syms : (List KGrammarSym)) (cs : NatScope) :
    __kayo_fn_desugar_grammar_syms_pipes_fuel (__k + 1) syms cs = KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms cs) (runFuel kayo_desugar_grammar_syms_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_syms_pipes_fuel
  rw [desugar_grammar_syms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms cs) (runFuel kayo_desugar_grammar_syms_pipes_step __k) <;> rfl

theorem desugar_grammar_syms_pipes_dispatch (__k : Nat) (syms : (List KGrammarSym)) (cs : NatScope) :
    runFuel kayo_desugar_grammar_syms_pipes_step __k (.call_desugar_grammar_syms_pipes syms cs) = tagOutcome kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes (__kayo_fn_desugar_grammar_syms_pipes_fuel __k syms cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_syms_pipes_raw_succ, desugar_grammar_syms_pipes_succ]

theorem desugar_grammar_syms_pipes_return_tag (__k : Nat) (syms : (List KGrammarSym)) (cs : NatScope) (__out : kayo_desugar_grammar_syms_pipesOut)
    (__h : runFuel kayo_desugar_grammar_syms_pipes_step __k (.call_desugar_grammar_syms_pipes syms cs) = .ok __out) :
    ∃ __v : (Except String (List KGrammarSym)), __out = .ret_desugar_grammar_syms_pipes __v ∧ __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms cs = .ok __v := by
  rw [desugar_grammar_syms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_syms_pipes_request_eval {ε : Type} (__k : Nat) (syms : (List KGrammarSym)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_grammar_syms_pipes (ε := ε) syms cs) (runFuel kayo_desugar_grammar_syms_pipes_step __k) =
      match __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_syms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_syms_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms cs <;> rfl

theorem desugar_grammar_syms_pipes_request_run (__k : Nat) (syms : (List KGrammarSym)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_grammar_syms_pipes (ε := Empty) syms cs) (runFuel kayo_desugar_grammar_syms_pipes_step __k) = __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms cs := by
  unfold KayoProg.run
  rw [desugar_grammar_syms_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms cs <;> rfl


end KayoSpec
