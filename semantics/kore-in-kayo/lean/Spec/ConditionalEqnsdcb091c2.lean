module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fired_masks_zero (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) :
    __kayo_fn_fired_masks_fuel 0 th partials queue seen acc budget = .timeout := rfl

theorem fired_masks_raw_succ (__k : Nat) (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) :
    runFuel kayo_fired_masks_step (__k + 1) (.call_fired_masks th partials queue seen acc budget) =
      tagOutcome kayo_fired_masksOut.ret_fired_masks (KayoProg.run (__kayo_body_fired_masks th partials queue seen acc budget) (runFuel kayo_fired_masks_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fired_masks th partials queue seen acc budget) (runFuel kayo_fired_masks_step __k) kayo_fired_masksOut.ret_fired_masks

theorem fired_masks_succ (__k : Nat) (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) :
    __kayo_fn_fired_masks_fuel (__k + 1) th partials queue seen acc budget = KayoProg.run (__kayo_body_fired_masks th partials queue seen acc budget) (runFuel kayo_fired_masks_step __k) := by
  unfold __kayo_fn_fired_masks_fuel
  rw [fired_masks_raw_succ]
  cases KayoProg.run (__kayo_body_fired_masks th partials queue seen acc budget) (runFuel kayo_fired_masks_step __k) <;> rfl

theorem fired_masks_dispatch (__k : Nat) (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) :
    runFuel kayo_fired_masks_step __k (.call_fired_masks th partials queue seen acc budget) = tagOutcome kayo_fired_masksOut.ret_fired_masks (__kayo_fn_fired_masks_fuel __k th partials queue seen acc budget) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fired_masks_raw_succ, fired_masks_succ]

theorem fired_masks_return_tag (__k : Nat) (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) (__out : kayo_fired_masksOut)
    (__h : runFuel kayo_fired_masks_step __k (.call_fired_masks th partials queue seen acc budget) = .ok __out) :
    ∃ __v : Fired, __out = .ret_fired_masks __v ∧ __kayo_fn_fired_masks_fuel __k th partials queue seen acc budget = .ok __v := by
  rw [fired_masks_dispatch] at __h
  cases __r : __kayo_fn_fired_masks_fuel __k th partials queue seen acc budget <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fired_masks_request_eval {ε : Type} (__k : Nat) (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) :
    KayoProg.eval (__kayo_req_fired_masks (ε := ε) th partials queue seen acc budget) (runFuel kayo_fired_masks_step __k) =
      match __kayo_fn_fired_masks_fuel __k th partials queue seen acc budget with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fired_masks KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fired_masks_dispatch]
  cases __kayo_fn_fired_masks_fuel __k th partials queue seen acc budget <;> rfl

theorem fired_masks_request_run (__k : Nat) (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) :
    KayoProg.run (__kayo_req_fired_masks (ε := Empty) th partials queue seen acc budget) (runFuel kayo_fired_masks_step __k) = __kayo_fn_fired_masks_fuel __k th partials queue seen acc budget := by
  unfold KayoProg.run
  rw [fired_masks_request_eval]
  cases __kayo_fn_fired_masks_fuel __k th partials queue seen acc budget <;> rfl


theorem casts_zero (p : KorePattern) :
    __kayo_fn_casts_fuel 0 p = .timeout := rfl

theorem casts_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_casts_step (__k + 1) (.call_casts p) =
      tagOutcome kayo_castsOut.ret_casts (KayoProg.run (__kayo_body_casts p) (runFuel kayo_casts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_casts p) (runFuel kayo_casts_step __k) kayo_castsOut.ret_casts

theorem casts_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_casts_fuel (__k + 1) p = KayoProg.run (__kayo_body_casts p) (runFuel kayo_casts_step __k) := by
  unfold __kayo_fn_casts_fuel
  rw [casts_raw_succ]
  cases KayoProg.run (__kayo_body_casts p) (runFuel kayo_casts_step __k) <;> rfl

theorem casts_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_casts_step __k (.call_casts p) = tagOutcome kayo_castsOut.ret_casts (__kayo_fn_casts_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [casts_raw_succ, casts_succ]

theorem casts_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_castsOut)
    (__h : runFuel kayo_casts_step __k (.call_casts p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_casts __v ∧ __kayo_fn_casts_fuel __k p = .ok __v := by
  rw [casts_dispatch] at __h
  cases __r : __kayo_fn_casts_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem casts_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_casts (ε := ε) p) (runFuel kayo_casts_step __k) =
      match __kayo_fn_casts_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_casts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, casts_dispatch]
  cases __kayo_fn_casts_fuel __k p <;> rfl

theorem casts_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_casts (ε := Empty) p) (runFuel kayo_casts_step __k) = __kayo_fn_casts_fuel __k p := by
  unfold KayoProg.run
  rw [casts_request_eval]
  cases __kayo_fn_casts_fuel __k p <;> rfl


theorem every_mask_zero (th : Theory) (p : KorePattern) (acc : (List Int)) :
    __kayo_fn_every_mask_fuel 0 th p acc = .timeout := rfl

theorem every_mask_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    runFuel kayo_every_mask_step (__k + 1) (.call_every_mask th p acc) =
      tagOutcome kayo_every_maskOut.ret_every_mask (KayoProg.run (__kayo_body_every_mask th p acc) (runFuel kayo_every_mask_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_every_mask th p acc) (runFuel kayo_every_mask_step __k) kayo_every_maskOut.ret_every_mask

theorem every_mask_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    __kayo_fn_every_mask_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_every_mask th p acc) (runFuel kayo_every_mask_step __k) := by
  unfold __kayo_fn_every_mask_fuel
  rw [every_mask_raw_succ]
  cases KayoProg.run (__kayo_body_every_mask th p acc) (runFuel kayo_every_mask_step __k) <;> rfl

theorem every_mask_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    runFuel kayo_every_mask_step __k (.call_every_mask th p acc) = tagOutcome kayo_every_maskOut.ret_every_mask (__kayo_fn_every_mask_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [every_mask_raw_succ, every_mask_succ]

theorem every_mask_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) (__out : kayo_every_maskOut)
    (__h : runFuel kayo_every_mask_step __k (.call_every_mask th p acc) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_every_mask __v ∧ __kayo_fn_every_mask_fuel __k th p acc = .ok __v := by
  rw [every_mask_dispatch] at __h
  cases __r : __kayo_fn_every_mask_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem every_mask_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_every_mask (ε := ε) th p acc) (runFuel kayo_every_mask_step __k) =
      match __kayo_fn_every_mask_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_every_mask KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, every_mask_dispatch]
  cases __kayo_fn_every_mask_fuel __k th p acc <;> rfl

theorem every_mask_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    KayoProg.run (__kayo_req_every_mask (ε := Empty) th p acc) (runFuel kayo_every_mask_step __k) = __kayo_fn_every_mask_fuel __k th p acc := by
  unfold KayoProg.run
  rw [every_mask_request_eval]
  cases __kayo_fn_every_mask_fuel __k th p acc <;> rfl


end KayoSpec
