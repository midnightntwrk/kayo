module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_grammar_items_parity_zero (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    __kayo_fn_check_grammar_items_parity_fuel 0 ds in_nt = .timeout := rfl

theorem check_grammar_items_parity_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    runFuel kayo_check_grammar_items_parity_step (__k + 1) (.call_check_grammar_items_parity ds in_nt) =
      tagOutcome kayo_check_grammar_items_parityOut.ret_check_grammar_items_parity (KayoProg.run (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) kayo_check_grammar_items_parityOut.ret_check_grammar_items_parity

theorem check_grammar_items_parity_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    __kayo_fn_check_grammar_items_parity_fuel (__k + 1) ds in_nt = KayoProg.run (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) := by
  unfold __kayo_fn_check_grammar_items_parity_fuel
  rw [check_grammar_items_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) <;> rfl

theorem check_grammar_items_parity_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    runFuel kayo_check_grammar_items_parity_step __k (.call_check_grammar_items_parity ds in_nt) = tagOutcome kayo_check_grammar_items_parityOut.ret_check_grammar_items_parity (__kayo_fn_check_grammar_items_parity_fuel __k ds in_nt) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_items_parity_raw_succ, check_grammar_items_parity_succ]

theorem check_grammar_items_parity_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) (__out : kayo_check_grammar_items_parityOut)
    (__h : runFuel kayo_check_grammar_items_parity_step __k (.call_check_grammar_items_parity ds in_nt) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_items_parity __v ∧ __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt = .ok __v := by
  rw [check_grammar_items_parity_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_items_parity_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    KayoProg.eval (__kayo_req_check_grammar_items_parity (ε := ε) ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) =
      match __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_items_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_items_parity_dispatch]
  cases __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt <;> rfl

theorem check_grammar_items_parity_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    KayoProg.run (__kayo_req_check_grammar_items_parity (ε := Empty) ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) = __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt := by
  unfold KayoProg.run
  rw [check_grammar_items_parity_request_eval]
  cases __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt <;> rfl


end KayoSpec
