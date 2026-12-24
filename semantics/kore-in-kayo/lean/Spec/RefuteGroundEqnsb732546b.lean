module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_self_member_zero (p : KorePattern) :
    __kayo_fn_gk_self_member_fuel 0 p = .timeout := rfl

theorem gk_self_member_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_self_member_step (__k + 1) (.call_gk_self_member p) =
      tagOutcome kayo_gk_self_memberOut.ret_gk_self_member (KayoProg.run (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k) kayo_gk_self_memberOut.ret_gk_self_member

theorem gk_self_member_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_gk_self_member_fuel (__k + 1) p = KayoProg.run (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k) := by
  unfold __kayo_fn_gk_self_member_fuel
  rw [gk_self_member_raw_succ]
  cases KayoProg.run (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k) <;> rfl

theorem gk_self_member_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_self_member_step __k (.call_gk_self_member p) = tagOutcome kayo_gk_self_memberOut.ret_gk_self_member (__kayo_fn_gk_self_member_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_self_member_raw_succ, gk_self_member_succ]

theorem gk_self_member_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_gk_self_memberOut)
    (__h : runFuel kayo_gk_self_member_step __k (.call_gk_self_member p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_self_member __v ∧ __kayo_fn_gk_self_member_fuel __k p = .ok __v := by
  rw [gk_self_member_dispatch] at __h
  cases __r : __kayo_fn_gk_self_member_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_self_member_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_self_member (ε := ε) p) (runFuel kayo_gk_self_member_step __k) =
      match __kayo_fn_gk_self_member_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_self_member KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_self_member_dispatch]
  cases __kayo_fn_gk_self_member_fuel __k p <;> rfl

theorem gk_self_member_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_self_member (ε := Empty) p) (runFuel kayo_gk_self_member_step __k) = __kayo_fn_gk_self_member_fuel __k p := by
  unfold KayoProg.run
  rw [gk_self_member_request_eval]
  cases __kayo_fn_gk_self_member_fuel __k p <;> rfl


theorem gk_enliven_zero (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_enliven_fuel 0 cx st p = .timeout := rfl

theorem gk_enliven_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_enliven_step (__k + 1) (.call_gk_enliven cx st p) =
      tagOutcome kayo_gk_enlivenOut.ret_gk_enliven (KayoProg.run (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k) kayo_gk_enlivenOut.ret_gk_enliven

theorem gk_enliven_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_enliven_fuel (__k + 1) cx st p = KayoProg.run (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k) := by
  unfold __kayo_fn_gk_enliven_fuel
  rw [gk_enliven_raw_succ]
  cases KayoProg.run (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k) <;> rfl

theorem gk_enliven_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_enliven_step __k (.call_gk_enliven cx st p) = tagOutcome kayo_gk_enlivenOut.ret_gk_enliven (__kayo_fn_gk_enliven_fuel __k cx st p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_enliven_raw_succ, gk_enliven_succ]

theorem gk_enliven_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) (__out : kayo_gk_enlivenOut)
    (__h : runFuel kayo_gk_enliven_step __k (.call_gk_enliven cx st p) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_enliven __v ∧ __kayo_fn_gk_enliven_fuel __k cx st p = .ok __v := by
  rw [gk_enliven_dispatch] at __h
  cases __r : __kayo_fn_gk_enliven_fuel __k cx st p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_enliven_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_enliven (ε := ε) cx st p) (runFuel kayo_gk_enliven_step __k) =
      match __kayo_fn_gk_enliven_fuel __k cx st p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_enliven KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_enliven_dispatch]
  cases __kayo_fn_gk_enliven_fuel __k cx st p <;> rfl

theorem gk_enliven_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_enliven (ε := Empty) cx st p) (runFuel kayo_gk_enliven_step __k) = __kayo_fn_gk_enliven_fuel __k cx st p := by
  unfold KayoProg.run
  rw [gk_enliven_request_eval]
  cases __kayo_fn_gk_enliven_fuel __k cx st p <;> rfl


theorem gk_live_zero (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_live_fuel 0 cx st p = .timeout := rfl

theorem gk_live_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_live_step (__k + 1) (.call_gk_live cx st p) =
      tagOutcome kayo_gk_liveOut.ret_gk_live (KayoProg.run (__kayo_body_gk_live cx st p) (runFuel kayo_gk_live_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_live cx st p) (runFuel kayo_gk_live_step __k) kayo_gk_liveOut.ret_gk_live

theorem gk_live_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_live_fuel (__k + 1) cx st p = KayoProg.run (__kayo_body_gk_live cx st p) (runFuel kayo_gk_live_step __k) := by
  unfold __kayo_fn_gk_live_fuel
  rw [gk_live_raw_succ]
  cases KayoProg.run (__kayo_body_gk_live cx st p) (runFuel kayo_gk_live_step __k) <;> rfl

theorem gk_live_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_live_step __k (.call_gk_live cx st p) = tagOutcome kayo_gk_liveOut.ret_gk_live (__kayo_fn_gk_live_fuel __k cx st p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_live_raw_succ, gk_live_succ]

theorem gk_live_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) (__out : kayo_gk_liveOut)
    (__h : runFuel kayo_gk_live_step __k (.call_gk_live cx st p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_live __v ∧ __kayo_fn_gk_live_fuel __k cx st p = .ok __v := by
  rw [gk_live_dispatch] at __h
  cases __r : __kayo_fn_gk_live_fuel __k cx st p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_live_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_live (ε := ε) cx st p) (runFuel kayo_gk_live_step __k) =
      match __kayo_fn_gk_live_fuel __k cx st p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_live KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_live_dispatch]
  cases __kayo_fn_gk_live_fuel __k cx st p <;> rfl

theorem gk_live_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_live (ε := Empty) cx st p) (runFuel kayo_gk_live_step __k) = __kayo_fn_gk_live_fuel __k cx st p := by
  unfold KayoProg.run
  rw [gk_live_request_eval]
  cases __kayo_fn_gk_live_fuel __k cx st p <;> rfl


end KayoSpec
