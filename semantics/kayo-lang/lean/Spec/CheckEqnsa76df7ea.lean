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

theorem lent_binding_moved_zero (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    __kayo_fn_lent_binding_moved_fuel 0 pats types body env = .timeout := rfl

theorem lent_binding_moved_raw_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    runFuel kayo_lent_binding_moved_step (__k + 1) (.call_lent_binding_moved pats types body env) =
      tagOutcome kayo_lent_binding_movedOut.ret_lent_binding_moved (KayoProg.run (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k) kayo_lent_binding_movedOut.ret_lent_binding_moved

theorem lent_binding_moved_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    __kayo_fn_lent_binding_moved_fuel (__k + 1) pats types body env = KayoProg.run (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k) := by
  unfold __kayo_fn_lent_binding_moved_fuel
  rw [lent_binding_moved_raw_succ]
  cases KayoProg.run (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k) <;> rfl

theorem lent_binding_moved_dispatch (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    runFuel kayo_lent_binding_moved_step __k (.call_lent_binding_moved pats types body env) = tagOutcome kayo_lent_binding_movedOut.ret_lent_binding_moved (__kayo_fn_lent_binding_moved_fuel __k pats types body env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lent_binding_moved_raw_succ, lent_binding_moved_succ]

theorem lent_binding_moved_return_tag (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) (__out : kayo_lent_binding_movedOut)
    (__h : runFuel kayo_lent_binding_moved_step __k (.call_lent_binding_moved pats types body env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_lent_binding_moved __v ∧ __kayo_fn_lent_binding_moved_fuel __k pats types body env = .ok __v := by
  rw [lent_binding_moved_dispatch] at __h
  cases __r : __kayo_fn_lent_binding_moved_fuel __k pats types body env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lent_binding_moved_request_eval {ε : Type} (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_lent_binding_moved (ε := ε) pats types body env) (runFuel kayo_lent_binding_moved_step __k) =
      match __kayo_fn_lent_binding_moved_fuel __k pats types body env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lent_binding_moved KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lent_binding_moved_dispatch]
  cases __kayo_fn_lent_binding_moved_fuel __k pats types body env <;> rfl

theorem lent_binding_moved_request_run (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    KayoProg.run (__kayo_req_lent_binding_moved (ε := Empty) pats types body env) (runFuel kayo_lent_binding_moved_step __k) = __kayo_fn_lent_binding_moved_fuel __k pats types body env := by
  unfold KayoProg.run
  rw [lent_binding_moved_request_eval]
  cases __kayo_fn_lent_binding_moved_fuel __k pats types body env <;> rfl


end KayoSpec
