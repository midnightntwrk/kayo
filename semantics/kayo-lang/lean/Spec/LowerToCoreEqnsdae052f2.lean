module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_fresh_list_zero (n : Int) (acc : (List KType)) (st : HmState) :
    __kayo_fn_hm_fresh_list_fuel 0 n acc st = .timeout := rfl

theorem hm_fresh_list_raw_succ (__k : Nat) (n : Int) (acc : (List KType)) (st : HmState) :
    runFuel kayo_hm_fresh_list_step (__k + 1) (.call_hm_fresh_list n acc st) =
      tagOutcome kayo_hm_fresh_listOut.ret_hm_fresh_list (KayoProg.run (__kayo_body_hm_fresh_list n acc st) (runFuel kayo_hm_fresh_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_fresh_list n acc st) (runFuel kayo_hm_fresh_list_step __k) kayo_hm_fresh_listOut.ret_hm_fresh_list

theorem hm_fresh_list_succ (__k : Nat) (n : Int) (acc : (List KType)) (st : HmState) :
    __kayo_fn_hm_fresh_list_fuel (__k + 1) n acc st = KayoProg.run (__kayo_body_hm_fresh_list n acc st) (runFuel kayo_hm_fresh_list_step __k) := by
  unfold __kayo_fn_hm_fresh_list_fuel
  rw [hm_fresh_list_raw_succ]
  cases KayoProg.run (__kayo_body_hm_fresh_list n acc st) (runFuel kayo_hm_fresh_list_step __k) <;> rfl

theorem hm_fresh_list_dispatch (__k : Nat) (n : Int) (acc : (List KType)) (st : HmState) :
    runFuel kayo_hm_fresh_list_step __k (.call_hm_fresh_list n acc st) = tagOutcome kayo_hm_fresh_listOut.ret_hm_fresh_list (__kayo_fn_hm_fresh_list_fuel __k n acc st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_fresh_list_raw_succ, hm_fresh_list_succ]

theorem hm_fresh_list_return_tag (__k : Nat) (n : Int) (acc : (List KType)) (st : HmState) (__out : kayo_hm_fresh_listOut)
    (__h : runFuel kayo_hm_fresh_list_step __k (.call_hm_fresh_list n acc st) = .ok __out) :
    ∃ __v : ((List KType) × HmState), __out = .ret_hm_fresh_list __v ∧ __kayo_fn_hm_fresh_list_fuel __k n acc st = .ok __v := by
  rw [hm_fresh_list_dispatch] at __h
  cases __r : __kayo_fn_hm_fresh_list_fuel __k n acc st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_fresh_list_request_eval {ε : Type} (__k : Nat) (n : Int) (acc : (List KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_fresh_list (ε := ε) n acc st) (runFuel kayo_hm_fresh_list_step __k) =
      match __kayo_fn_hm_fresh_list_fuel __k n acc st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_fresh_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_fresh_list_dispatch]
  cases __kayo_fn_hm_fresh_list_fuel __k n acc st <;> rfl

theorem hm_fresh_list_request_run (__k : Nat) (n : Int) (acc : (List KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_fresh_list (ε := Empty) n acc st) (runFuel kayo_hm_fresh_list_step __k) = __kayo_fn_hm_fresh_list_fuel __k n acc st := by
  unfold KayoProg.run
  rw [hm_fresh_list_request_eval]
  cases __kayo_fn_hm_fresh_list_fuel __k n acc st <;> rfl


end KayoSpec
