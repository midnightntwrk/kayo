module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem settle_syms_zero (ss : (List KGrammarSym)) (s : Elab) :
    __kayo_fn_settle_syms_fuel 0 ss s = .timeout := rfl

theorem settle_syms_raw_succ (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    runFuel kayo_settle_syms_step (__k + 1) (.call_settle_syms ss s) =
      tagOutcome kayo_settle_symsOut.ret_settle_syms (KayoProg.run (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k) kayo_settle_symsOut.ret_settle_syms

theorem settle_syms_succ (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    __kayo_fn_settle_syms_fuel (__k + 1) ss s = KayoProg.run (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k) := by
  unfold __kayo_fn_settle_syms_fuel
  rw [settle_syms_raw_succ]
  cases KayoProg.run (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k) <;> rfl

theorem settle_syms_dispatch (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    runFuel kayo_settle_syms_step __k (.call_settle_syms ss s) = tagOutcome kayo_settle_symsOut.ret_settle_syms (__kayo_fn_settle_syms_fuel __k ss s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_syms_raw_succ, settle_syms_succ]

theorem settle_syms_return_tag (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) (__out : kayo_settle_symsOut)
    (__h : runFuel kayo_settle_syms_step __k (.call_settle_syms ss s) = .ok __out) :
    ∃ __v : (List KGrammarSym), __out = .ret_settle_syms __v ∧ __kayo_fn_settle_syms_fuel __k ss s = .ok __v := by
  rw [settle_syms_dispatch] at __h
  cases __r : __kayo_fn_settle_syms_fuel __k ss s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_syms_request_eval {ε : Type} (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_syms (ε := ε) ss s) (runFuel kayo_settle_syms_step __k) =
      match __kayo_fn_settle_syms_fuel __k ss s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_syms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_syms_dispatch]
  cases __kayo_fn_settle_syms_fuel __k ss s <;> rfl

theorem settle_syms_request_run (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_syms (ε := Empty) ss s) (runFuel kayo_settle_syms_step __k) = __kayo_fn_settle_syms_fuel __k ss s := by
  unfold KayoProg.run
  rw [settle_syms_request_eval]
  cases __kayo_fn_settle_syms_fuel __k ss s <;> rfl


end KayoSpec
