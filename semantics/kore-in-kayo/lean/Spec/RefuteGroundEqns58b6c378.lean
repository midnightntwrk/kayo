module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_norm_zero (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_norm_fuel 0 cx st p = .timeout := rfl

theorem gk_norm_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_norm_step (__k + 1) (.call_gk_norm cx st p) =
      tagOutcome kayo_gk_normOut.ret_gk_norm (KayoProg.run (__kayo_body_gk_norm cx st p) (runFuel kayo_gk_norm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_norm cx st p) (runFuel kayo_gk_norm_step __k) kayo_gk_normOut.ret_gk_norm

theorem gk_norm_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_norm_fuel (__k + 1) cx st p = KayoProg.run (__kayo_body_gk_norm cx st p) (runFuel kayo_gk_norm_step __k) := by
  unfold __kayo_fn_gk_norm_fuel
  rw [gk_norm_raw_succ]
  cases KayoProg.run (__kayo_body_gk_norm cx st p) (runFuel kayo_gk_norm_step __k) <;> rfl

theorem gk_norm_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_norm_step __k (.call_gk_norm cx st p) = tagOutcome kayo_gk_normOut.ret_gk_norm (__kayo_fn_gk_norm_fuel __k cx st p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_norm_raw_succ, gk_norm_succ]

theorem gk_norm_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) (__out : kayo_gk_normOut)
    (__h : runFuel kayo_gk_norm_step __k (.call_gk_norm cx st p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_gk_norm __v ∧ __kayo_fn_gk_norm_fuel __k cx st p = .ok __v := by
  rw [gk_norm_dispatch] at __h
  cases __r : __kayo_fn_gk_norm_fuel __k cx st p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_norm_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_norm (ε := ε) cx st p) (runFuel kayo_gk_norm_step __k) =
      match __kayo_fn_gk_norm_fuel __k cx st p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_norm KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_norm_dispatch]
  cases __kayo_fn_gk_norm_fuel __k cx st p <;> rfl

theorem gk_norm_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_norm (ε := Empty) cx st p) (runFuel kayo_gk_norm_step __k) = __kayo_fn_gk_norm_fuel __k cx st p := by
  unfold KayoProg.run
  rw [gk_norm_request_eval]
  cases __kayo_fn_gk_norm_fuel __k cx st p <;> rfl


theorem gk_some_zero (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) :
    __kayo_fn_gk_some_fuel 0 cx st s v raw body = .timeout := rfl

theorem gk_some_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) :
    runFuel kayo_gk_norm_step (__k + 1) (.call_gk_some cx st s v raw body) =
      tagOutcome kayo_gk_normOut.ret_gk_some (KayoProg.run (__kayo_body_gk_some cx st s v raw body) (runFuel kayo_gk_norm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_some cx st s v raw body) (runFuel kayo_gk_norm_step __k) kayo_gk_normOut.ret_gk_some

theorem gk_some_succ (__k : Nat) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) :
    __kayo_fn_gk_some_fuel (__k + 1) cx st s v raw body = KayoProg.run (__kayo_body_gk_some cx st s v raw body) (runFuel kayo_gk_norm_step __k) := by
  unfold __kayo_fn_gk_some_fuel
  rw [gk_some_raw_succ]
  cases KayoProg.run (__kayo_body_gk_some cx st s v raw body) (runFuel kayo_gk_norm_step __k) <;> rfl

theorem gk_some_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) :
    runFuel kayo_gk_norm_step __k (.call_gk_some cx st s v raw body) = tagOutcome kayo_gk_normOut.ret_gk_some (__kayo_fn_gk_some_fuel __k cx st s v raw body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_some_raw_succ, gk_some_succ]

theorem gk_some_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) (__out : kayo_gk_normOut)
    (__h : runFuel kayo_gk_norm_step __k (.call_gk_some cx st s v raw body) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_gk_some __v ∧ __kayo_fn_gk_some_fuel __k cx st s v raw body = .ok __v := by
  rw [gk_some_dispatch] at __h
  cases __r : __kayo_fn_gk_some_fuel __k cx st s v raw body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_some_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) :
    KayoProg.eval (__kayo_req_gk_some (ε := ε) cx st s v raw body) (runFuel kayo_gk_norm_step __k) =
      match __kayo_fn_gk_some_fuel __k cx st s v raw body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_some KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_some_dispatch]
  cases __kayo_fn_gk_some_fuel __k cx st s v raw body <;> rfl

theorem gk_some_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) :
    KayoProg.run (__kayo_req_gk_some (ε := Empty) cx st s v raw body) (runFuel kayo_gk_norm_step __k) = __kayo_fn_gk_some_fuel __k cx st s v raw body := by
  unfold KayoProg.run
  rw [gk_some_request_eval]
  cases __kayo_fn_gk_some_fuel __k cx st s v raw body <;> rfl


end KayoSpec
