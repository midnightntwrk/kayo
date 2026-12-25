module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_type_list_zero (ts : (List KType)) :
    __kayo_fn_hm_type_list_fuel 0 ts = .timeout := rfl

theorem hm_type_list_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_hm_type_list_step (__k + 1) (.call_hm_type_list ts) =
      tagOutcome kayo_hm_type_listOut.ret_hm_type_list (KayoProg.run (__kayo_body_hm_type_list ts) (runFuel kayo_hm_type_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_type_list ts) (runFuel kayo_hm_type_list_step __k) kayo_hm_type_listOut.ret_hm_type_list

theorem hm_type_list_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_hm_type_list_fuel (__k + 1) ts = KayoProg.run (__kayo_body_hm_type_list ts) (runFuel kayo_hm_type_list_step __k) := by
  unfold __kayo_fn_hm_type_list_fuel
  rw [hm_type_list_raw_succ]
  cases KayoProg.run (__kayo_body_hm_type_list ts) (runFuel kayo_hm_type_list_step __k) <;> rfl

theorem hm_type_list_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_hm_type_list_step __k (.call_hm_type_list ts) = tagOutcome kayo_hm_type_listOut.ret_hm_type_list (__kayo_fn_hm_type_list_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_type_list_raw_succ, hm_type_list_succ]

theorem hm_type_list_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_hm_type_listOut)
    (__h : runFuel kayo_hm_type_list_step __k (.call_hm_type_list ts) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_hm_type_list __v ∧ __kayo_fn_hm_type_list_fuel __k ts = .ok __v := by
  rw [hm_type_list_dispatch] at __h
  cases __r : __kayo_fn_hm_type_list_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_type_list_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_hm_type_list (ε := ε) ts) (runFuel kayo_hm_type_list_step __k) =
      match __kayo_fn_hm_type_list_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_type_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_type_list_dispatch]
  cases __kayo_fn_hm_type_list_fuel __k ts <;> rfl

theorem hm_type_list_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_hm_type_list (ε := Empty) ts) (runFuel kayo_hm_type_list_step __k) = __kayo_fn_hm_type_list_fuel __k ts := by
  unfold KayoProg.run
  rw [hm_type_list_request_eval]
  cases __kayo_fn_hm_type_list_fuel __k ts <;> rfl


end KayoSpec
