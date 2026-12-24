module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_steps_zero (s : KoreSort) (p : KorePattern) :
    __kayo_fn_gk_steps_fuel 0 s p = .timeout := rfl

theorem gk_steps_raw_succ (__k : Nat) (s : KoreSort) (p : KorePattern) :
    runFuel kayo_gk_steps_step (__k + 1) (.call_gk_steps s p) =
      tagOutcome kayo_gk_stepsOut.ret_gk_steps (KayoProg.run (__kayo_body_gk_steps s p) (runFuel kayo_gk_steps_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_steps s p) (runFuel kayo_gk_steps_step __k) kayo_gk_stepsOut.ret_gk_steps

theorem gk_steps_succ (__k : Nat) (s : KoreSort) (p : KorePattern) :
    __kayo_fn_gk_steps_fuel (__k + 1) s p = KayoProg.run (__kayo_body_gk_steps s p) (runFuel kayo_gk_steps_step __k) := by
  unfold __kayo_fn_gk_steps_fuel
  rw [gk_steps_raw_succ]
  cases KayoProg.run (__kayo_body_gk_steps s p) (runFuel kayo_gk_steps_step __k) <;> rfl

theorem gk_steps_dispatch (__k : Nat) (s : KoreSort) (p : KorePattern) :
    runFuel kayo_gk_steps_step __k (.call_gk_steps s p) = tagOutcome kayo_gk_stepsOut.ret_gk_steps (__kayo_fn_gk_steps_fuel __k s p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_steps_raw_succ, gk_steps_succ]

theorem gk_steps_return_tag (__k : Nat) (s : KoreSort) (p : KorePattern) (__out : kayo_gk_stepsOut)
    (__h : runFuel kayo_gk_steps_step __k (.call_gk_steps s p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_steps __v ∧ __kayo_fn_gk_steps_fuel __k s p = .ok __v := by
  rw [gk_steps_dispatch] at __h
  cases __r : __kayo_fn_gk_steps_fuel __k s p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_steps_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_steps (ε := ε) s p) (runFuel kayo_gk_steps_step __k) =
      match __kayo_fn_gk_steps_fuel __k s p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_steps KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_steps_dispatch]
  cases __kayo_fn_gk_steps_fuel __k s p <;> rfl

theorem gk_steps_request_run (__k : Nat) (s : KoreSort) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_steps (ε := Empty) s p) (runFuel kayo_gk_steps_step __k) = __kayo_fn_gk_steps_fuel __k s p := by
  unfold KayoProg.run
  rw [gk_steps_request_eval]
  cases __kayo_fn_gk_steps_fuel __k s p <;> rfl


theorem gk_rounds_zero (cx : GkCx) (st : GkSt) (spare : Int) :
    __kayo_fn_gk_rounds_fuel 0 cx st spare = .timeout := rfl

theorem gk_rounds_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (spare : Int) :
    runFuel kayo_gk_rounds_step (__k + 1) (.call_gk_rounds cx st spare) =
      tagOutcome kayo_gk_roundsOut.ret_gk_rounds (KayoProg.run (__kayo_body_gk_rounds cx st spare) (runFuel kayo_gk_rounds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_rounds cx st spare) (runFuel kayo_gk_rounds_step __k) kayo_gk_roundsOut.ret_gk_rounds

theorem gk_rounds_succ (__k : Nat) (cx : GkCx) (st : GkSt) (spare : Int) :
    __kayo_fn_gk_rounds_fuel (__k + 1) cx st spare = KayoProg.run (__kayo_body_gk_rounds cx st spare) (runFuel kayo_gk_rounds_step __k) := by
  unfold __kayo_fn_gk_rounds_fuel
  rw [gk_rounds_raw_succ]
  cases KayoProg.run (__kayo_body_gk_rounds cx st spare) (runFuel kayo_gk_rounds_step __k) <;> rfl

theorem gk_rounds_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (spare : Int) :
    runFuel kayo_gk_rounds_step __k (.call_gk_rounds cx st spare) = tagOutcome kayo_gk_roundsOut.ret_gk_rounds (__kayo_fn_gk_rounds_fuel __k cx st spare) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_rounds_raw_succ, gk_rounds_succ]

theorem gk_rounds_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (spare : Int) (__out : kayo_gk_roundsOut)
    (__h : runFuel kayo_gk_rounds_step __k (.call_gk_rounds cx st spare) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_rounds __v ∧ __kayo_fn_gk_rounds_fuel __k cx st spare = .ok __v := by
  rw [gk_rounds_dispatch] at __h
  cases __r : __kayo_fn_gk_rounds_fuel __k cx st spare <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_rounds_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (spare : Int) :
    KayoProg.eval (__kayo_req_gk_rounds (ε := ε) cx st spare) (runFuel kayo_gk_rounds_step __k) =
      match __kayo_fn_gk_rounds_fuel __k cx st spare with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_rounds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_rounds_dispatch]
  cases __kayo_fn_gk_rounds_fuel __k cx st spare <;> rfl

theorem gk_rounds_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (spare : Int) :
    KayoProg.run (__kayo_req_gk_rounds (ε := Empty) cx st spare) (runFuel kayo_gk_rounds_step __k) = __kayo_fn_gk_rounds_fuel __k cx st spare := by
  unfold KayoProg.run
  rw [gk_rounds_request_eval]
  cases __kayo_fn_gk_rounds_fuel __k cx st spare <;> rfl


theorem gk_contains_zero (p : KorePattern) (x : KorePattern) :
    __kayo_fn_gk_contains_fuel 0 p x = .timeout := rfl

theorem gk_contains_raw_succ (__k : Nat) (p : KorePattern) (x : KorePattern) :
    runFuel kayo_gk_contains_step (__k + 1) (.call_gk_contains p x) =
      tagOutcome kayo_gk_containsOut.ret_gk_contains (KayoProg.run (__kayo_body_gk_contains p x) (runFuel kayo_gk_contains_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_contains p x) (runFuel kayo_gk_contains_step __k) kayo_gk_containsOut.ret_gk_contains

theorem gk_contains_succ (__k : Nat) (p : KorePattern) (x : KorePattern) :
    __kayo_fn_gk_contains_fuel (__k + 1) p x = KayoProg.run (__kayo_body_gk_contains p x) (runFuel kayo_gk_contains_step __k) := by
  unfold __kayo_fn_gk_contains_fuel
  rw [gk_contains_raw_succ]
  cases KayoProg.run (__kayo_body_gk_contains p x) (runFuel kayo_gk_contains_step __k) <;> rfl

theorem gk_contains_dispatch (__k : Nat) (p : KorePattern) (x : KorePattern) :
    runFuel kayo_gk_contains_step __k (.call_gk_contains p x) = tagOutcome kayo_gk_containsOut.ret_gk_contains (__kayo_fn_gk_contains_fuel __k p x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_contains_raw_succ, gk_contains_succ]

theorem gk_contains_return_tag (__k : Nat) (p : KorePattern) (x : KorePattern) (__out : kayo_gk_containsOut)
    (__h : runFuel kayo_gk_contains_step __k (.call_gk_contains p x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_contains __v ∧ __kayo_fn_gk_contains_fuel __k p x = .ok __v := by
  rw [gk_contains_dispatch] at __h
  cases __r : __kayo_fn_gk_contains_fuel __k p x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_contains_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (x : KorePattern) :
    KayoProg.eval (__kayo_req_gk_contains (ε := ε) p x) (runFuel kayo_gk_contains_step __k) =
      match __kayo_fn_gk_contains_fuel __k p x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_contains KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_contains_dispatch]
  cases __kayo_fn_gk_contains_fuel __k p x <;> rfl

theorem gk_contains_request_run (__k : Nat) (p : KorePattern) (x : KorePattern) :
    KayoProg.run (__kayo_req_gk_contains (ε := Empty) p x) (runFuel kayo_gk_contains_step __k) = __kayo_fn_gk_contains_fuel __k p x := by
  unfold KayoProg.run
  rw [gk_contains_request_eval]
  cases __kayo_fn_gk_contains_fuel __k p x <;> rfl


theorem gk_partial_zero (cx : GkCx) (st : GkSt) (q : KorePattern) :
    __kayo_fn_gk_partial_fuel 0 cx st q = .timeout := rfl

theorem gk_partial_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    runFuel kayo_gk_partial_step (__k + 1) (.call_gk_partial cx st q) =
      tagOutcome kayo_gk_partialOut.ret_gk_partial (KayoProg.run (__kayo_body_gk_partial cx st q) (runFuel kayo_gk_partial_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_partial cx st q) (runFuel kayo_gk_partial_step __k) kayo_gk_partialOut.ret_gk_partial

theorem gk_partial_succ (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    __kayo_fn_gk_partial_fuel (__k + 1) cx st q = KayoProg.run (__kayo_body_gk_partial cx st q) (runFuel kayo_gk_partial_step __k) := by
  unfold __kayo_fn_gk_partial_fuel
  rw [gk_partial_raw_succ]
  cases KayoProg.run (__kayo_body_gk_partial cx st q) (runFuel kayo_gk_partial_step __k) <;> rfl

theorem gk_partial_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    runFuel kayo_gk_partial_step __k (.call_gk_partial cx st q) = tagOutcome kayo_gk_partialOut.ret_gk_partial (__kayo_fn_gk_partial_fuel __k cx st q) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_partial_raw_succ, gk_partial_succ]

theorem gk_partial_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) (__out : kayo_gk_partialOut)
    (__h : runFuel kayo_gk_partial_step __k (.call_gk_partial cx st q) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_partial __v ∧ __kayo_fn_gk_partial_fuel __k cx st q = .ok __v := by
  rw [gk_partial_dispatch] at __h
  cases __r : __kayo_fn_gk_partial_fuel __k cx st q <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_partial_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    KayoProg.eval (__kayo_req_gk_partial (ε := ε) cx st q) (runFuel kayo_gk_partial_step __k) =
      match __kayo_fn_gk_partial_fuel __k cx st q with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_partial KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_partial_dispatch]
  cases __kayo_fn_gk_partial_fuel __k cx st q <;> rfl

theorem gk_partial_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    KayoProg.run (__kayo_req_gk_partial (ε := Empty) cx st q) (runFuel kayo_gk_partial_step __k) = __kayo_fn_gk_partial_fuel __k cx st q := by
  unfold KayoProg.run
  rw [gk_partial_request_eval]
  cases __kayo_fn_gk_partial_fuel __k cx st q <;> rfl


end KayoSpec
