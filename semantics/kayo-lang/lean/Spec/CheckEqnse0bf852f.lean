module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem infer_kinds_zero (decls : (List (String × ((List String) × (List KType))))) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_infer_kinds_fuel 0 decls arity kinds = .timeout := rfl

theorem infer_kinds_raw_succ (__k : Nat) (decls : (List (String × ((List String) × (List KType))))) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_infer_kinds_step (__k + 1) (.call_infer_kinds decls arity kinds) =
      tagOutcome kayo_infer_kindsOut.ret_infer_kinds (KayoProg.run (__kayo_body_infer_kinds decls arity kinds) (runFuel kayo_infer_kinds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_kinds decls arity kinds) (runFuel kayo_infer_kinds_step __k) kayo_infer_kindsOut.ret_infer_kinds

theorem infer_kinds_succ (__k : Nat) (decls : (List (String × ((List String) × (List KType))))) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_infer_kinds_fuel (__k + 1) decls arity kinds = KayoProg.run (__kayo_body_infer_kinds decls arity kinds) (runFuel kayo_infer_kinds_step __k) := by
  unfold __kayo_fn_infer_kinds_fuel
  rw [infer_kinds_raw_succ]
  cases KayoProg.run (__kayo_body_infer_kinds decls arity kinds) (runFuel kayo_infer_kinds_step __k) <;> rfl

theorem infer_kinds_dispatch (__k : Nat) (decls : (List (String × ((List String) × (List KType))))) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_infer_kinds_step __k (.call_infer_kinds decls arity kinds) = tagOutcome kayo_infer_kindsOut.ret_infer_kinds (__kayo_fn_infer_kinds_fuel __k decls arity kinds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_kinds_raw_succ, infer_kinds_succ]

theorem infer_kinds_return_tag (__k : Nat) (decls : (List (String × ((List String) × (List KType))))) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) (__out : kayo_infer_kindsOut)
    (__h : runFuel kayo_infer_kinds_step __k (.call_infer_kinds decls arity kinds) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_infer_kinds __v ∧ __kayo_fn_infer_kinds_fuel __k decls arity kinds = .ok __v := by
  rw [infer_kinds_dispatch] at __h
  cases __r : __kayo_fn_infer_kinds_fuel __k decls arity kinds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_kinds_request_eval {ε : Type} (__k : Nat) (decls : (List (String × ((List String) × (List KType))))) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.eval (__kayo_req_infer_kinds (ε := ε) decls arity kinds) (runFuel kayo_infer_kinds_step __k) =
      match __kayo_fn_infer_kinds_fuel __k decls arity kinds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_kinds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_kinds_dispatch]
  cases __kayo_fn_infer_kinds_fuel __k decls arity kinds <;> rfl

theorem infer_kinds_request_run (__k : Nat) (decls : (List (String × ((List String) × (List KType))))) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.run (__kayo_req_infer_kinds (ε := Empty) decls arity kinds) (runFuel kayo_infer_kinds_step __k) = __kayo_fn_infer_kinds_fuel __k decls arity kinds := by
  unfold KayoProg.run
  rw [infer_kinds_request_eval]
  cases __kayo_fn_infer_kinds_fuel __k decls arity kinds <;> rfl


end KayoSpec
