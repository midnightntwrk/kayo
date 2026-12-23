module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem try_ok_top_item_zero (item : KTopItem) :
    __kayo_fn_try_ok_top_item_fuel 0 item = .timeout := rfl

theorem try_ok_top_item_raw_succ (__k : Nat) (item : KTopItem) :
    runFuel kayo_try_ok_top_item_step (__k + 1) (.call_try_ok_top_item item) =
      tagOutcome kayo_try_ok_top_itemOut.ret_try_ok_top_item (KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) kayo_try_ok_top_itemOut.ret_try_ok_top_item

theorem try_ok_top_item_succ (__k : Nat) (item : KTopItem) :
    __kayo_fn_try_ok_top_item_fuel (__k + 1) item = KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) := by
  unfold __kayo_fn_try_ok_top_item_fuel
  rw [try_ok_top_item_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) <;> rfl

theorem try_ok_top_item_dispatch (__k : Nat) (item : KTopItem) :
    runFuel kayo_try_ok_top_item_step __k (.call_try_ok_top_item item) = tagOutcome kayo_try_ok_top_itemOut.ret_try_ok_top_item (__kayo_fn_try_ok_top_item_fuel __k item) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_top_item_raw_succ, try_ok_top_item_succ]

theorem try_ok_top_item_return_tag (__k : Nat) (item : KTopItem) (__out : kayo_try_ok_top_itemOut)
    (__h : runFuel kayo_try_ok_top_item_step __k (.call_try_ok_top_item item) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_top_item __v ∧ __kayo_fn_try_ok_top_item_fuel __k item = .ok __v := by
  rw [try_ok_top_item_dispatch] at __h
  cases __r : __kayo_fn_try_ok_top_item_fuel __k item <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_top_item_request_eval {ε : Type} (__k : Nat) (item : KTopItem) :
    KayoProg.eval (__kayo_req_try_ok_top_item (ε := ε) item) (runFuel kayo_try_ok_top_item_step __k) =
      match __kayo_fn_try_ok_top_item_fuel __k item with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_top_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_top_item_dispatch]
  cases __kayo_fn_try_ok_top_item_fuel __k item <;> rfl

theorem try_ok_top_item_request_run (__k : Nat) (item : KTopItem) :
    KayoProg.run (__kayo_req_try_ok_top_item (ε := Empty) item) (runFuel kayo_try_ok_top_item_step __k) = __kayo_fn_try_ok_top_item_fuel __k item := by
  unfold KayoProg.run
  rw [try_ok_top_item_request_eval]
  cases __kayo_fn_try_ok_top_item_fuel __k item <;> rfl


end KayoSpec
