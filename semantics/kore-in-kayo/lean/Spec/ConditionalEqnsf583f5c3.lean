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


theorem cn_stuck_total_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_stuck_total_fuel 0 th p = .timeout := rfl

theorem cn_stuck_total_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_stuck_total_step (__k + 1) (.call_cn_stuck_total th p) =
      tagOutcome kayo_cn_stuck_totalOut.ret_cn_stuck_total (KayoProg.run (__kayo_body_cn_stuck_total th p) (runFuel kayo_cn_stuck_total_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_stuck_total th p) (runFuel kayo_cn_stuck_total_step __k) kayo_cn_stuck_totalOut.ret_cn_stuck_total

theorem cn_stuck_total_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_stuck_total_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cn_stuck_total th p) (runFuel kayo_cn_stuck_total_step __k) := by
  unfold __kayo_fn_cn_stuck_total_fuel
  rw [cn_stuck_total_raw_succ]
  cases KayoProg.run (__kayo_body_cn_stuck_total th p) (runFuel kayo_cn_stuck_total_step __k) <;> rfl

theorem cn_stuck_total_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_stuck_total_step __k (.call_cn_stuck_total th p) = tagOutcome kayo_cn_stuck_totalOut.ret_cn_stuck_total (__kayo_fn_cn_stuck_total_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_stuck_total_raw_succ, cn_stuck_total_succ]

theorem cn_stuck_total_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cn_stuck_totalOut)
    (__h : runFuel kayo_cn_stuck_total_step __k (.call_cn_stuck_total th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cn_stuck_total __v ∧ __kayo_fn_cn_stuck_total_fuel __k th p = .ok __v := by
  rw [cn_stuck_total_dispatch] at __h
  cases __r : __kayo_fn_cn_stuck_total_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_stuck_total_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cn_stuck_total (ε := ε) th p) (runFuel kayo_cn_stuck_total_step __k) =
      match __kayo_fn_cn_stuck_total_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_stuck_total KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_stuck_total_dispatch]
  cases __kayo_fn_cn_stuck_total_fuel __k th p <;> rfl

theorem cn_stuck_total_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cn_stuck_total (ε := Empty) th p) (runFuel kayo_cn_stuck_total_step __k) = __kayo_fn_cn_stuck_total_fuel __k th p := by
  unfold KayoProg.run
  rw [cn_stuck_total_request_eval]
  cases __kayo_fn_cn_stuck_total_fuel __k th p <;> rfl


theorem cn_args_apart_zero (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    __kayo_fn_cn_args_apart_fuel 0 th tight ls ts = .timeout := rfl

theorem cn_args_apart_raw_succ (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    runFuel kayo_cn_args_apart_step (__k + 1) (.call_cn_args_apart th tight ls ts) =
      tagOutcome kayo_cn_args_apartOut.ret_cn_args_apart (KayoProg.run (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k) kayo_cn_args_apartOut.ret_cn_args_apart

theorem cn_args_apart_succ (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    __kayo_fn_cn_args_apart_fuel (__k + 1) th tight ls ts = KayoProg.run (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k) := by
  unfold __kayo_fn_cn_args_apart_fuel
  rw [cn_args_apart_raw_succ]
  cases KayoProg.run (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k) <;> rfl

theorem cn_args_apart_dispatch (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    runFuel kayo_cn_args_apart_step __k (.call_cn_args_apart th tight ls ts) = tagOutcome kayo_cn_args_apartOut.ret_cn_args_apart (__kayo_fn_cn_args_apart_fuel __k th tight ls ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_args_apart_raw_succ, cn_args_apart_succ]

theorem cn_args_apart_return_tag (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) (__out : kayo_cn_args_apartOut)
    (__h : runFuel kayo_cn_args_apart_step __k (.call_cn_args_apart th tight ls ts) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_cn_args_apart __v ∧ __kayo_fn_cn_args_apart_fuel __k th tight ls ts = .ok __v := by
  rw [cn_args_apart_dispatch] at __h
  cases __r : __kayo_fn_cn_args_apart_fuel __k th tight ls ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_args_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_cn_args_apart (ε := ε) th tight ls ts) (runFuel kayo_cn_args_apart_step __k) =
      match __kayo_fn_cn_args_apart_fuel __k th tight ls ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_args_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_args_apart_dispatch]
  cases __kayo_fn_cn_args_apart_fuel __k th tight ls ts <;> rfl

theorem cn_args_apart_request_run (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    KayoProg.run (__kayo_req_cn_args_apart (ε := Empty) th tight ls ts) (runFuel kayo_cn_args_apart_step __k) = __kayo_fn_cn_args_apart_fuel __k th tight ls ts := by
  unfold KayoProg.run
  rw [cn_args_apart_request_eval]
  cases __kayo_fn_cn_args_apart_fuel __k th tight ls ts <;> rfl


theorem cn_lhs_apart_zero (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    __kayo_fn_cn_lhs_apart_fuel 0 th tight l t = .timeout := rfl

theorem cn_lhs_apart_raw_succ (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    runFuel kayo_cn_args_apart_step (__k + 1) (.call_cn_lhs_apart th tight l t) =
      tagOutcome kayo_cn_args_apartOut.ret_cn_lhs_apart (KayoProg.run (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k) kayo_cn_args_apartOut.ret_cn_lhs_apart

theorem cn_lhs_apart_succ (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    __kayo_fn_cn_lhs_apart_fuel (__k + 1) th tight l t = KayoProg.run (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k) := by
  unfold __kayo_fn_cn_lhs_apart_fuel
  rw [cn_lhs_apart_raw_succ]
  cases KayoProg.run (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k) <;> rfl

theorem cn_lhs_apart_dispatch (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    runFuel kayo_cn_args_apart_step __k (.call_cn_lhs_apart th tight l t) = tagOutcome kayo_cn_args_apartOut.ret_cn_lhs_apart (__kayo_fn_cn_lhs_apart_fuel __k th tight l t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_lhs_apart_raw_succ, cn_lhs_apart_succ]

theorem cn_lhs_apart_return_tag (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) (__out : kayo_cn_args_apartOut)
    (__h : runFuel kayo_cn_args_apart_step __k (.call_cn_lhs_apart th tight l t) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_cn_lhs_apart __v ∧ __kayo_fn_cn_lhs_apart_fuel __k th tight l t = .ok __v := by
  rw [cn_lhs_apart_dispatch] at __h
  cases __r : __kayo_fn_cn_lhs_apart_fuel __k th tight l t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_lhs_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_cn_lhs_apart (ε := ε) th tight l t) (runFuel kayo_cn_args_apart_step __k) =
      match __kayo_fn_cn_lhs_apart_fuel __k th tight l t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_lhs_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_lhs_apart_dispatch]
  cases __kayo_fn_cn_lhs_apart_fuel __k th tight l t <;> rfl

theorem cn_lhs_apart_request_run (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_cn_lhs_apart (ε := Empty) th tight l t) (runFuel kayo_cn_args_apart_step __k) = __kayo_fn_cn_lhs_apart_fuel __k th tight l t := by
  unfold KayoProg.run
  rw [cn_lhs_apart_request_eval]
  cases __kayo_fn_cn_lhs_apart_fuel __k th tight l t <;> rfl


end KayoSpec
