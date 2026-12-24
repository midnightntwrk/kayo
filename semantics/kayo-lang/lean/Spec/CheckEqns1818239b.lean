module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem resolve_token_types_zero (ds : (List KGrammarItemDecl)) (cs : NatScope) :
    __kayo_fn_resolve_token_types_fuel 0 ds cs = .timeout := rfl

theorem resolve_token_types_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (cs : NatScope) :
    runFuel kayo_resolve_token_types_step (__k + 1) (.call_resolve_token_types ds cs) =
      tagOutcome kayo_resolve_token_typesOut.ret_resolve_token_types (KayoProg.run (__kayo_body_resolve_token_types ds cs) (runFuel kayo_resolve_token_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_token_types ds cs) (runFuel kayo_resolve_token_types_step __k) kayo_resolve_token_typesOut.ret_resolve_token_types

theorem resolve_token_types_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (cs : NatScope) :
    __kayo_fn_resolve_token_types_fuel (__k + 1) ds cs = KayoProg.run (__kayo_body_resolve_token_types ds cs) (runFuel kayo_resolve_token_types_step __k) := by
  unfold __kayo_fn_resolve_token_types_fuel
  rw [resolve_token_types_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_token_types ds cs) (runFuel kayo_resolve_token_types_step __k) <;> rfl

theorem resolve_token_types_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (cs : NatScope) :
    runFuel kayo_resolve_token_types_step __k (.call_resolve_token_types ds cs) = tagOutcome kayo_resolve_token_typesOut.ret_resolve_token_types (__kayo_fn_resolve_token_types_fuel __k ds cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_token_types_raw_succ, resolve_token_types_succ]

theorem resolve_token_types_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (cs : NatScope) (__out : kayo_resolve_token_typesOut)
    (__h : runFuel kayo_resolve_token_types_step __k (.call_resolve_token_types ds cs) = .ok __out) :
    ∃ __v : (Except String (List KGrammarItemDecl)), __out = .ret_resolve_token_types __v ∧ __kayo_fn_resolve_token_types_fuel __k ds cs = .ok __v := by
  rw [resolve_token_types_dispatch] at __h
  cases __r : __kayo_fn_resolve_token_types_fuel __k ds cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_token_types_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_token_types (ε := ε) ds cs) (runFuel kayo_resolve_token_types_step __k) =
      match __kayo_fn_resolve_token_types_fuel __k ds cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_token_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_token_types_dispatch]
  cases __kayo_fn_resolve_token_types_fuel __k ds cs <;> rfl

theorem resolve_token_types_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_token_types (ε := Empty) ds cs) (runFuel kayo_resolve_token_types_step __k) = __kayo_fn_resolve_token_types_fuel __k ds cs := by
  unfold KayoProg.run
  rw [resolve_token_types_request_eval]
  cases __kayo_fn_resolve_token_types_fuel __k ds cs <;> rfl


end KayoSpec
