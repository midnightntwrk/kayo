module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem operand_vars_zero (arity : UInt64) :
    __kayo_fn_operand_vars_fuel 0 arity = .timeout := rfl

theorem operand_vars_raw_succ (__k : Nat) (arity : UInt64) :
    runFuel kayo_operand_vars_step (__k + 1) (.call_operand_vars arity) =
      tagOutcome kayo_operand_varsOut.ret_operand_vars (KayoProg.run (__kayo_body_operand_vars arity) (runFuel kayo_operand_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_operand_vars arity) (runFuel kayo_operand_vars_step __k) kayo_operand_varsOut.ret_operand_vars

theorem operand_vars_succ (__k : Nat) (arity : UInt64) :
    __kayo_fn_operand_vars_fuel (__k + 1) arity = KayoProg.run (__kayo_body_operand_vars arity) (runFuel kayo_operand_vars_step __k) := by
  unfold __kayo_fn_operand_vars_fuel
  rw [operand_vars_raw_succ]
  cases KayoProg.run (__kayo_body_operand_vars arity) (runFuel kayo_operand_vars_step __k) <;> rfl

theorem operand_vars_dispatch (__k : Nat) (arity : UInt64) :
    runFuel kayo_operand_vars_step __k (.call_operand_vars arity) = tagOutcome kayo_operand_varsOut.ret_operand_vars (__kayo_fn_operand_vars_fuel __k arity) := by
  cases __k with
  | zero => rfl
  | succ k => rw [operand_vars_raw_succ, operand_vars_succ]

theorem operand_vars_return_tag (__k : Nat) (arity : UInt64) (__out : kayo_operand_varsOut)
    (__h : runFuel kayo_operand_vars_step __k (.call_operand_vars arity) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_operand_vars __v ∧ __kayo_fn_operand_vars_fuel __k arity = .ok __v := by
  rw [operand_vars_dispatch] at __h
  cases __r : __kayo_fn_operand_vars_fuel __k arity <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem operand_vars_request_eval {ε : Type} (__k : Nat) (arity : UInt64) :
    KayoProg.eval (__kayo_req_operand_vars (ε := ε) arity) (runFuel kayo_operand_vars_step __k) =
      match __kayo_fn_operand_vars_fuel __k arity with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_operand_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, operand_vars_dispatch]
  cases __kayo_fn_operand_vars_fuel __k arity <;> rfl

theorem operand_vars_request_run (__k : Nat) (arity : UInt64) :
    KayoProg.run (__kayo_req_operand_vars (ε := Empty) arity) (runFuel kayo_operand_vars_step __k) = __kayo_fn_operand_vars_fuel __k arity := by
  unfold KayoProg.run
  rw [operand_vars_request_eval]
  cases __kayo_fn_operand_vars_fuel __k arity <;> rfl


theorem elab_item_zero (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) :
    __kayo_fn_elab_item_fuel 0 env graph it = .timeout := rfl

theorem elab_item_raw_succ (__k : Nat) (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) :
    runFuel kayo_elab_item_step (__k + 1) (.call_elab_item env graph it) =
      tagOutcome kayo_elab_itemOut.ret_elab_item (KayoProg.run (__kayo_body_elab_item env graph it) (runFuel kayo_elab_item_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_item env graph it) (runFuel kayo_elab_item_step __k) kayo_elab_itemOut.ret_elab_item

theorem elab_item_succ (__k : Nat) (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) :
    __kayo_fn_elab_item_fuel (__k + 1) env graph it = KayoProg.run (__kayo_body_elab_item env graph it) (runFuel kayo_elab_item_step __k) := by
  unfold __kayo_fn_elab_item_fuel
  rw [elab_item_raw_succ]
  cases KayoProg.run (__kayo_body_elab_item env graph it) (runFuel kayo_elab_item_step __k) <;> rfl

theorem elab_item_dispatch (__k : Nat) (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) :
    runFuel kayo_elab_item_step __k (.call_elab_item env graph it) = tagOutcome kayo_elab_itemOut.ret_elab_item (__kayo_fn_elab_item_fuel __k env graph it) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_item_raw_succ, elab_item_succ]

theorem elab_item_return_tag (__k : Nat) (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) (__out : kayo_elab_itemOut)
    (__h : runFuel kayo_elab_item_step __k (.call_elab_item env graph it) = .ok __out) :
    ∃ __v : (Except String KTopItem), __out = .ret_elab_item __v ∧ __kayo_fn_elab_item_fuel __k env graph it = .ok __v := by
  rw [elab_item_dispatch] at __h
  cases __r : __kayo_fn_elab_item_fuel __k env graph it <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_item_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) :
    KayoProg.eval (__kayo_req_elab_item (ε := ε) env graph it) (runFuel kayo_elab_item_step __k) =
      match __kayo_fn_elab_item_fuel __k env graph it with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_item_dispatch]
  cases __kayo_fn_elab_item_fuel __k env graph it <;> rfl

theorem elab_item_request_run (__k : Nat) (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) :
    KayoProg.run (__kayo_req_elab_item (ε := Empty) env graph it) (runFuel kayo_elab_item_step __k) = __kayo_fn_elab_item_fuel __k env graph it := by
  unfold KayoProg.run
  rw [elab_item_request_eval]
  cases __kayo_fn_elab_item_fuel __k env graph it <;> rfl


end KayoSpec
