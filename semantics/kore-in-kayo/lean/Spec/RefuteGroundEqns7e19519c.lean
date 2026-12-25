module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_group_pairs_zero (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) :
    __kayo_fn_gk_group_pairs_fuel 0 cx st xs = .timeout := rfl

theorem gk_group_pairs_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) :
    runFuel kayo_gk_group_pairs_step (__k + 1) (.call_gk_group_pairs cx st xs) =
      tagOutcome kayo_gk_group_pairsOut.ret_gk_group_pairs (KayoProg.run (__kayo_body_gk_group_pairs cx st xs) (runFuel kayo_gk_group_pairs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_group_pairs cx st xs) (runFuel kayo_gk_group_pairs_step __k) kayo_gk_group_pairsOut.ret_gk_group_pairs

theorem gk_group_pairs_succ (__k : Nat) (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) :
    __kayo_fn_gk_group_pairs_fuel (__k + 1) cx st xs = KayoProg.run (__kayo_body_gk_group_pairs cx st xs) (runFuel kayo_gk_group_pairs_step __k) := by
  unfold __kayo_fn_gk_group_pairs_fuel
  rw [gk_group_pairs_raw_succ]
  cases KayoProg.run (__kayo_body_gk_group_pairs cx st xs) (runFuel kayo_gk_group_pairs_step __k) <;> rfl

theorem gk_group_pairs_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) :
    runFuel kayo_gk_group_pairs_step __k (.call_gk_group_pairs cx st xs) = tagOutcome kayo_gk_group_pairsOut.ret_gk_group_pairs (__kayo_fn_gk_group_pairs_fuel __k cx st xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_group_pairs_raw_succ, gk_group_pairs_succ]

theorem gk_group_pairs_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) (__out : kayo_gk_group_pairsOut)
    (__h : runFuel kayo_gk_group_pairs_step __k (.call_gk_group_pairs cx st xs) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_group_pairs __v ∧ __kayo_fn_gk_group_pairs_fuel __k cx st xs = .ok __v := by
  rw [gk_group_pairs_dispatch] at __h
  cases __r : __kayo_fn_gk_group_pairs_fuel __k cx st xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_group_pairs_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_gk_group_pairs (ε := ε) cx st xs) (runFuel kayo_gk_group_pairs_step __k) =
      match __kayo_fn_gk_group_pairs_fuel __k cx st xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_group_pairs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_group_pairs_dispatch]
  cases __kayo_fn_gk_group_pairs_fuel __k cx st xs <;> rfl

theorem gk_group_pairs_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_gk_group_pairs (ε := Empty) cx st xs) (runFuel kayo_gk_group_pairs_step __k) = __kayo_fn_gk_group_pairs_fuel __k cx st xs := by
  unfold KayoProg.run
  rw [gk_group_pairs_request_eval]
  cases __kayo_fn_gk_group_pairs_fuel __k cx st xs <;> rfl


end KayoSpec
