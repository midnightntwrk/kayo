module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_inline_zero (cx : GkCx) (fuel : Int) (p : KorePattern) :
    __kayo_fn_gk_inline_fuel 0 cx fuel p = .timeout := rfl

theorem gk_inline_raw_succ (__k : Nat) (cx : GkCx) (fuel : Int) (p : KorePattern) :
    runFuel kayo_gk_inline_step (__k + 1) (.call_gk_inline cx fuel p) =
      tagOutcome kayo_gk_inlineOut.ret_gk_inline (KayoProg.run (__kayo_body_gk_inline cx fuel p) (runFuel kayo_gk_inline_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_inline cx fuel p) (runFuel kayo_gk_inline_step __k) kayo_gk_inlineOut.ret_gk_inline

theorem gk_inline_succ (__k : Nat) (cx : GkCx) (fuel : Int) (p : KorePattern) :
    __kayo_fn_gk_inline_fuel (__k + 1) cx fuel p = KayoProg.run (__kayo_body_gk_inline cx fuel p) (runFuel kayo_gk_inline_step __k) := by
  unfold __kayo_fn_gk_inline_fuel
  rw [gk_inline_raw_succ]
  cases KayoProg.run (__kayo_body_gk_inline cx fuel p) (runFuel kayo_gk_inline_step __k) <;> rfl

theorem gk_inline_dispatch (__k : Nat) (cx : GkCx) (fuel : Int) (p : KorePattern) :
    runFuel kayo_gk_inline_step __k (.call_gk_inline cx fuel p) = tagOutcome kayo_gk_inlineOut.ret_gk_inline (__kayo_fn_gk_inline_fuel __k cx fuel p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_inline_raw_succ, gk_inline_succ]

theorem gk_inline_return_tag (__k : Nat) (cx : GkCx) (fuel : Int) (p : KorePattern) (__out : kayo_gk_inlineOut)
    (__h : runFuel kayo_gk_inline_step __k (.call_gk_inline cx fuel p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_gk_inline __v ∧ __kayo_fn_gk_inline_fuel __k cx fuel p = .ok __v := by
  rw [gk_inline_dispatch] at __h
  cases __r : __kayo_fn_gk_inline_fuel __k cx fuel p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_inline_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (fuel : Int) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_inline (ε := ε) cx fuel p) (runFuel kayo_gk_inline_step __k) =
      match __kayo_fn_gk_inline_fuel __k cx fuel p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_inline KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_inline_dispatch]
  cases __kayo_fn_gk_inline_fuel __k cx fuel p <;> rfl

theorem gk_inline_request_run (__k : Nat) (cx : GkCx) (fuel : Int) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_inline (ε := Empty) cx fuel p) (runFuel kayo_gk_inline_step __k) = __kayo_fn_gk_inline_fuel __k cx fuel p := by
  unfold KayoProg.run
  rw [gk_inline_request_eval]
  cases __kayo_fn_gk_inline_fuel __k cx fuel p <;> rfl


theorem gk_refuse_zero (cx : GkCx) (st : GkSt) (x : KorePattern) :
    __kayo_fn_gk_refuse_fuel 0 cx st x = .timeout := rfl

theorem gk_refuse_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (x : KorePattern) :
    runFuel kayo_gk_refuse_step (__k + 1) (.call_gk_refuse cx st x) =
      tagOutcome kayo_gk_refuseOut.ret_gk_refuse (KayoProg.run (__kayo_body_gk_refuse cx st x) (runFuel kayo_gk_refuse_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_refuse cx st x) (runFuel kayo_gk_refuse_step __k) kayo_gk_refuseOut.ret_gk_refuse

theorem gk_refuse_succ (__k : Nat) (cx : GkCx) (st : GkSt) (x : KorePattern) :
    __kayo_fn_gk_refuse_fuel (__k + 1) cx st x = KayoProg.run (__kayo_body_gk_refuse cx st x) (runFuel kayo_gk_refuse_step __k) := by
  unfold __kayo_fn_gk_refuse_fuel
  rw [gk_refuse_raw_succ]
  cases KayoProg.run (__kayo_body_gk_refuse cx st x) (runFuel kayo_gk_refuse_step __k) <;> rfl

theorem gk_refuse_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (x : KorePattern) :
    runFuel kayo_gk_refuse_step __k (.call_gk_refuse cx st x) = tagOutcome kayo_gk_refuseOut.ret_gk_refuse (__kayo_fn_gk_refuse_fuel __k cx st x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_refuse_raw_succ, gk_refuse_succ]

theorem gk_refuse_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (x : KorePattern) (__out : kayo_gk_refuseOut)
    (__h : runFuel kayo_gk_refuse_step __k (.call_gk_refuse cx st x) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_refuse __v ∧ __kayo_fn_gk_refuse_fuel __k cx st x = .ok __v := by
  rw [gk_refuse_dispatch] at __h
  cases __r : __kayo_fn_gk_refuse_fuel __k cx st x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_refuse_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (x : KorePattern) :
    KayoProg.eval (__kayo_req_gk_refuse (ε := ε) cx st x) (runFuel kayo_gk_refuse_step __k) =
      match __kayo_fn_gk_refuse_fuel __k cx st x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_refuse KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_refuse_dispatch]
  cases __kayo_fn_gk_refuse_fuel __k cx st x <;> rfl

theorem gk_refuse_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (x : KorePattern) :
    KayoProg.run (__kayo_req_gk_refuse (ε := Empty) cx st x) (runFuel kayo_gk_refuse_step __k) = __kayo_fn_gk_refuse_fuel __k cx st x := by
  unfold KayoProg.run
  rw [gk_refuse_request_eval]
  cases __kayo_fn_gk_refuse_fuel __k cx st x <;> rfl


theorem gk_take_zero (cx : GkCx) (st : GkSt) (q : KorePattern) :
    __kayo_fn_gk_take_fuel 0 cx st q = .timeout := rfl

theorem gk_take_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    runFuel kayo_gk_refuse_step (__k + 1) (.call_gk_take cx st q) =
      tagOutcome kayo_gk_refuseOut.ret_gk_take (KayoProg.run (__kayo_body_gk_take cx st q) (runFuel kayo_gk_refuse_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_take cx st q) (runFuel kayo_gk_refuse_step __k) kayo_gk_refuseOut.ret_gk_take

theorem gk_take_succ (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    __kayo_fn_gk_take_fuel (__k + 1) cx st q = KayoProg.run (__kayo_body_gk_take cx st q) (runFuel kayo_gk_refuse_step __k) := by
  unfold __kayo_fn_gk_take_fuel
  rw [gk_take_raw_succ]
  cases KayoProg.run (__kayo_body_gk_take cx st q) (runFuel kayo_gk_refuse_step __k) <;> rfl

theorem gk_take_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    runFuel kayo_gk_refuse_step __k (.call_gk_take cx st q) = tagOutcome kayo_gk_refuseOut.ret_gk_take (__kayo_fn_gk_take_fuel __k cx st q) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_take_raw_succ, gk_take_succ]

theorem gk_take_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) (__out : kayo_gk_refuseOut)
    (__h : runFuel kayo_gk_refuse_step __k (.call_gk_take cx st q) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_take __v ∧ __kayo_fn_gk_take_fuel __k cx st q = .ok __v := by
  rw [gk_take_dispatch] at __h
  cases __r : __kayo_fn_gk_take_fuel __k cx st q <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_take_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    KayoProg.eval (__kayo_req_gk_take (ε := ε) cx st q) (runFuel kayo_gk_refuse_step __k) =
      match __kayo_fn_gk_take_fuel __k cx st q with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_take KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_take_dispatch]
  cases __kayo_fn_gk_take_fuel __k cx st q <;> rfl

theorem gk_take_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    KayoProg.run (__kayo_req_gk_take (ε := Empty) cx st q) (runFuel kayo_gk_refuse_step __k) = __kayo_fn_gk_take_fuel __k cx st q := by
  unfold KayoProg.run
  rw [gk_take_request_eval]
  cases __kayo_fn_gk_take_fuel __k cx st q <;> rfl


theorem gk_assert_zero (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_assert_fuel 0 cx st p = .timeout := rfl

theorem gk_assert_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_refuse_step (__k + 1) (.call_gk_assert cx st p) =
      tagOutcome kayo_gk_refuseOut.ret_gk_assert (KayoProg.run (__kayo_body_gk_assert cx st p) (runFuel kayo_gk_refuse_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_assert cx st p) (runFuel kayo_gk_refuse_step __k) kayo_gk_refuseOut.ret_gk_assert

theorem gk_assert_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_assert_fuel (__k + 1) cx st p = KayoProg.run (__kayo_body_gk_assert cx st p) (runFuel kayo_gk_refuse_step __k) := by
  unfold __kayo_fn_gk_assert_fuel
  rw [gk_assert_raw_succ]
  cases KayoProg.run (__kayo_body_gk_assert cx st p) (runFuel kayo_gk_refuse_step __k) <;> rfl

theorem gk_assert_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_refuse_step __k (.call_gk_assert cx st p) = tagOutcome kayo_gk_refuseOut.ret_gk_assert (__kayo_fn_gk_assert_fuel __k cx st p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_assert_raw_succ, gk_assert_succ]

theorem gk_assert_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) (__out : kayo_gk_refuseOut)
    (__h : runFuel kayo_gk_refuse_step __k (.call_gk_assert cx st p) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_assert __v ∧ __kayo_fn_gk_assert_fuel __k cx st p = .ok __v := by
  rw [gk_assert_dispatch] at __h
  cases __r : __kayo_fn_gk_assert_fuel __k cx st p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_assert_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_assert (ε := ε) cx st p) (runFuel kayo_gk_refuse_step __k) =
      match __kayo_fn_gk_assert_fuel __k cx st p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_assert KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_assert_dispatch]
  cases __kayo_fn_gk_assert_fuel __k cx st p <;> rfl

theorem gk_assert_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_assert (ε := Empty) cx st p) (runFuel kayo_gk_refuse_step __k) = __kayo_fn_gk_assert_fuel __k cx st p := by
  unfold KayoProg.run
  rw [gk_assert_request_eval]
  cases __kayo_fn_gk_assert_fuel __k cx st p <;> rfl


end KayoSpec
