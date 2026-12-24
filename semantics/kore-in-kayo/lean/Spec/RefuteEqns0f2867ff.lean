module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_free_zero (bound : (List String)) (p : KorePattern) :
    __kayo_fn_rf_free_fuel 0 bound p = .timeout := rfl

theorem rf_free_raw_succ (__k : Nat) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_rf_free_step (__k + 1) (.call_rf_free bound p) =
      tagOutcome kayo_rf_freeOut.ret_rf_free (KayoProg.run (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k) kayo_rf_freeOut.ret_rf_free

theorem rf_free_succ (__k : Nat) (bound : (List String)) (p : KorePattern) :
    __kayo_fn_rf_free_fuel (__k + 1) bound p = KayoProg.run (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k) := by
  unfold __kayo_fn_rf_free_fuel
  rw [rf_free_raw_succ]
  cases KayoProg.run (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k) <;> rfl

theorem rf_free_dispatch (__k : Nat) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_rf_free_step __k (.call_rf_free bound p) = tagOutcome kayo_rf_freeOut.ret_rf_free (__kayo_fn_rf_free_fuel __k bound p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_free_raw_succ, rf_free_succ]

theorem rf_free_return_tag (__k : Nat) (bound : (List String)) (p : KorePattern) (__out : kayo_rf_freeOut)
    (__h : runFuel kayo_rf_free_step __k (.call_rf_free bound p) = .ok __out) :
    ∃ __v : (Option (List (String × KoreSort))), __out = .ret_rf_free __v ∧ __kayo_fn_rf_free_fuel __k bound p = .ok __v := by
  rw [rf_free_dispatch] at __h
  cases __r : __kayo_fn_rf_free_fuel __k bound p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_free_request_eval {ε : Type} (__k : Nat) (bound : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_free (ε := ε) bound p) (runFuel kayo_rf_free_step __k) =
      match __kayo_fn_rf_free_fuel __k bound p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_free KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_free_dispatch]
  cases __kayo_fn_rf_free_fuel __k bound p <;> rfl

theorem rf_free_request_run (__k : Nat) (bound : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_free (ε := Empty) bound p) (runFuel kayo_rf_free_step __k) = __kayo_fn_rf_free_fuel __k bound p := by
  unfold KayoProg.run
  rw [rf_free_request_eval]
  cases __kayo_fn_rf_free_fuel __k bound p <;> rfl


theorem rf_plain_zero (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_plain_fuel 0 kb p = .timeout := rfl

theorem rf_plain_raw_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_plain_step (__k + 1) (.call_rf_plain kb p) =
      tagOutcome kayo_rf_plainOut.ret_rf_plain (KayoProg.run (__kayo_body_rf_plain kb p) (runFuel kayo_rf_plain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_plain kb p) (runFuel kayo_rf_plain_step __k) kayo_rf_plainOut.ret_rf_plain

theorem rf_plain_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_plain_fuel (__k + 1) kb p = KayoProg.run (__kayo_body_rf_plain kb p) (runFuel kayo_rf_plain_step __k) := by
  unfold __kayo_fn_rf_plain_fuel
  rw [rf_plain_raw_succ]
  cases KayoProg.run (__kayo_body_rf_plain kb p) (runFuel kayo_rf_plain_step __k) <;> rfl

theorem rf_plain_dispatch (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_plain_step __k (.call_rf_plain kb p) = tagOutcome kayo_rf_plainOut.ret_rf_plain (__kayo_fn_rf_plain_fuel __k kb p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_plain_raw_succ, rf_plain_succ]

theorem rf_plain_return_tag (__k : Nat) (kb : RfKb) (p : KorePattern) (__out : kayo_rf_plainOut)
    (__h : runFuel kayo_rf_plain_step __k (.call_rf_plain kb p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_plain __v ∧ __kayo_fn_rf_plain_fuel __k kb p = .ok __v := by
  rw [rf_plain_dispatch] at __h
  cases __r : __kayo_fn_rf_plain_fuel __k kb p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_plain_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_plain (ε := ε) kb p) (runFuel kayo_rf_plain_step __k) =
      match __kayo_fn_rf_plain_fuel __k kb p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_plain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_plain_dispatch]
  cases __kayo_fn_rf_plain_fuel __k kb p <;> rfl

theorem rf_plain_request_run (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_plain (ε := Empty) kb p) (runFuel kayo_rf_plain_step __k) = __kayo_fn_rf_plain_fuel __k kb p := by
  unfold KayoProg.run
  rw [rf_plain_request_eval]
  cases __kayo_fn_rf_plain_fuel __k kb p <;> rfl


theorem rf_mentions_inj_zero (p : KorePattern) :
    __kayo_fn_rf_mentions_inj_fuel 0 p = .timeout := rfl

theorem rf_mentions_inj_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_mentions_inj_step (__k + 1) (.call_rf_mentions_inj p) =
      tagOutcome kayo_rf_mentions_injOut.ret_rf_mentions_inj (KayoProg.run (__kayo_body_rf_mentions_inj p) (runFuel kayo_rf_mentions_inj_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_mentions_inj p) (runFuel kayo_rf_mentions_inj_step __k) kayo_rf_mentions_injOut.ret_rf_mentions_inj

theorem rf_mentions_inj_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_mentions_inj_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_mentions_inj p) (runFuel kayo_rf_mentions_inj_step __k) := by
  unfold __kayo_fn_rf_mentions_inj_fuel
  rw [rf_mentions_inj_raw_succ]
  cases KayoProg.run (__kayo_body_rf_mentions_inj p) (runFuel kayo_rf_mentions_inj_step __k) <;> rfl

theorem rf_mentions_inj_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_mentions_inj_step __k (.call_rf_mentions_inj p) = tagOutcome kayo_rf_mentions_injOut.ret_rf_mentions_inj (__kayo_fn_rf_mentions_inj_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_mentions_inj_raw_succ, rf_mentions_inj_succ]

theorem rf_mentions_inj_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_mentions_injOut)
    (__h : runFuel kayo_rf_mentions_inj_step __k (.call_rf_mentions_inj p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_mentions_inj __v ∧ __kayo_fn_rf_mentions_inj_fuel __k p = .ok __v := by
  rw [rf_mentions_inj_dispatch] at __h
  cases __r : __kayo_fn_rf_mentions_inj_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_mentions_inj_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_mentions_inj (ε := ε) p) (runFuel kayo_rf_mentions_inj_step __k) =
      match __kayo_fn_rf_mentions_inj_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_mentions_inj KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_mentions_inj_dispatch]
  cases __kayo_fn_rf_mentions_inj_fuel __k p <;> rfl

theorem rf_mentions_inj_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_mentions_inj (ε := Empty) p) (runFuel kayo_rf_mentions_inj_step __k) = __kayo_fn_rf_mentions_inj_fuel __k p := by
  unfold KayoProg.run
  rw [rf_mentions_inj_request_eval]
  cases __kayo_fn_rf_mentions_inj_fuel __k p <;> rfl


theorem rf_room_zero (budget : Int) (p : KorePattern) :
    __kayo_fn_rf_room_fuel 0 budget p = .timeout := rfl

theorem rf_room_raw_succ (__k : Nat) (budget : Int) (p : KorePattern) :
    runFuel kayo_rf_room_step (__k + 1) (.call_rf_room budget p) =
      tagOutcome kayo_rf_roomOut.ret_rf_room (KayoProg.run (__kayo_body_rf_room budget p) (runFuel kayo_rf_room_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_room budget p) (runFuel kayo_rf_room_step __k) kayo_rf_roomOut.ret_rf_room

theorem rf_room_succ (__k : Nat) (budget : Int) (p : KorePattern) :
    __kayo_fn_rf_room_fuel (__k + 1) budget p = KayoProg.run (__kayo_body_rf_room budget p) (runFuel kayo_rf_room_step __k) := by
  unfold __kayo_fn_rf_room_fuel
  rw [rf_room_raw_succ]
  cases KayoProg.run (__kayo_body_rf_room budget p) (runFuel kayo_rf_room_step __k) <;> rfl

theorem rf_room_dispatch (__k : Nat) (budget : Int) (p : KorePattern) :
    runFuel kayo_rf_room_step __k (.call_rf_room budget p) = tagOutcome kayo_rf_roomOut.ret_rf_room (__kayo_fn_rf_room_fuel __k budget p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_room_raw_succ, rf_room_succ]

theorem rf_room_return_tag (__k : Nat) (budget : Int) (p : KorePattern) (__out : kayo_rf_roomOut)
    (__h : runFuel kayo_rf_room_step __k (.call_rf_room budget p) = .ok __out) :
    ∃ __v : Int, __out = .ret_rf_room __v ∧ __kayo_fn_rf_room_fuel __k budget p = .ok __v := by
  rw [rf_room_dispatch] at __h
  cases __r : __kayo_fn_rf_room_fuel __k budget p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_room_request_eval {ε : Type} (__k : Nat) (budget : Int) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_room (ε := ε) budget p) (runFuel kayo_rf_room_step __k) =
      match __kayo_fn_rf_room_fuel __k budget p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_room KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_room_dispatch]
  cases __kayo_fn_rf_room_fuel __k budget p <;> rfl

theorem rf_room_request_run (__k : Nat) (budget : Int) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_room (ε := Empty) budget p) (runFuel kayo_rf_room_step __k) = __kayo_fn_rf_room_fuel __k budget p := by
  unfold KayoProg.run
  rw [rf_room_request_eval]
  cases __kayo_fn_rf_room_fuel __k budget p <;> rfl


end KayoSpec
