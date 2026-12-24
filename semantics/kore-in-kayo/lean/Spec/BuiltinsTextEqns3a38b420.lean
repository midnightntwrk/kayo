module
public import Spec.BuiltinsText

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem any_char_from_zero (s : (List Int)) (t : (List Int)) (i : Int) :
    __kayo_fn_any_char_from_fuel 0 s t i = .timeout := rfl

theorem any_char_from_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    runFuel kayo_any_char_from_step (__k + 1) (.call_any_char_from s t i) =
      tagOutcome kayo_any_char_fromOut.ret_any_char_from (KayoProg.run (__kayo_body_any_char_from s t i) (runFuel kayo_any_char_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_any_char_from s t i) (runFuel kayo_any_char_from_step __k) kayo_any_char_fromOut.ret_any_char_from

theorem any_char_from_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    __kayo_fn_any_char_from_fuel (__k + 1) s t i = KayoProg.run (__kayo_body_any_char_from s t i) (runFuel kayo_any_char_from_step __k) := by
  unfold __kayo_fn_any_char_from_fuel
  rw [any_char_from_raw_succ]
  cases KayoProg.run (__kayo_body_any_char_from s t i) (runFuel kayo_any_char_from_step __k) <;> rfl

theorem any_char_from_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    runFuel kayo_any_char_from_step __k (.call_any_char_from s t i) = tagOutcome kayo_any_char_fromOut.ret_any_char_from (__kayo_fn_any_char_from_fuel __k s t i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [any_char_from_raw_succ, any_char_from_succ]

theorem any_char_from_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) (__out : kayo_any_char_fromOut)
    (__h : runFuel kayo_any_char_from_step __k (.call_any_char_from s t i) = .ok __out) :
    ∃ __v : Int, __out = .ret_any_char_from __v ∧ __kayo_fn_any_char_from_fuel __k s t i = .ok __v := by
  rw [any_char_from_dispatch] at __h
  cases __r : __kayo_fn_any_char_from_fuel __k s t i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem any_char_from_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_any_char_from (ε := ε) s t i) (runFuel kayo_any_char_from_step __k) =
      match __kayo_fn_any_char_from_fuel __k s t i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_any_char_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, any_char_from_dispatch]
  cases __kayo_fn_any_char_from_fuel __k s t i <;> rfl

theorem any_char_from_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_any_char_from (ε := Empty) s t i) (runFuel kayo_any_char_from_step __k) = __kayo_fn_any_char_from_fuel __k s t i := by
  unfold KayoProg.run
  rw [any_char_from_request_eval]
  cases __kayo_fn_any_char_from_fuel __k s t i <;> rfl


theorem replace_n_zero (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) :
    __kayo_fn_replace_n_fuel 0 s t r n = .timeout := rfl

theorem replace_n_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) :
    runFuel kayo_replace_n_step (__k + 1) (.call_replace_n s t r n) =
      tagOutcome kayo_replace_nOut.ret_replace_n (KayoProg.run (__kayo_body_replace_n s t r n) (runFuel kayo_replace_n_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replace_n s t r n) (runFuel kayo_replace_n_step __k) kayo_replace_nOut.ret_replace_n

theorem replace_n_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) :
    __kayo_fn_replace_n_fuel (__k + 1) s t r n = KayoProg.run (__kayo_body_replace_n s t r n) (runFuel kayo_replace_n_step __k) := by
  unfold __kayo_fn_replace_n_fuel
  rw [replace_n_raw_succ]
  cases KayoProg.run (__kayo_body_replace_n s t r n) (runFuel kayo_replace_n_step __k) <;> rfl

theorem replace_n_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) :
    runFuel kayo_replace_n_step __k (.call_replace_n s t r n) = tagOutcome kayo_replace_nOut.ret_replace_n (__kayo_fn_replace_n_fuel __k s t r n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replace_n_raw_succ, replace_n_succ]

theorem replace_n_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) (__out : kayo_replace_nOut)
    (__h : runFuel kayo_replace_n_step __k (.call_replace_n s t r n) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_replace_n __v ∧ __kayo_fn_replace_n_fuel __k s t r n = .ok __v := by
  rw [replace_n_dispatch] at __h
  cases __r : __kayo_fn_replace_n_fuel __k s t r n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replace_n_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) :
    KayoProg.eval (__kayo_req_replace_n (ε := ε) s t r n) (runFuel kayo_replace_n_step __k) =
      match __kayo_fn_replace_n_fuel __k s t r n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replace_n KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replace_n_dispatch]
  cases __kayo_fn_replace_n_fuel __k s t r n <;> rfl

theorem replace_n_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) :
    KayoProg.run (__kayo_req_replace_n (ε := Empty) s t r n) (runFuel kayo_replace_n_step __k) = __kayo_fn_replace_n_fuel __k s t r n := by
  unfold KayoProg.run
  rw [replace_n_request_eval]
  cases __kayo_fn_replace_n_fuel __k s t r n <;> rfl


theorem char_last_up_to_zero (s : (List Int)) (t : (List Int)) (p : Int) :
    __kayo_fn_char_last_up_to_fuel 0 s t p = .timeout := rfl

theorem char_last_up_to_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (p : Int) :
    runFuel kayo_char_last_up_to_step (__k + 1) (.call_char_last_up_to s t p) =
      tagOutcome kayo_char_last_up_toOut.ret_char_last_up_to (KayoProg.run (__kayo_body_char_last_up_to s t p) (runFuel kayo_char_last_up_to_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_char_last_up_to s t p) (runFuel kayo_char_last_up_to_step __k) kayo_char_last_up_toOut.ret_char_last_up_to

theorem char_last_up_to_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (p : Int) :
    __kayo_fn_char_last_up_to_fuel (__k + 1) s t p = KayoProg.run (__kayo_body_char_last_up_to s t p) (runFuel kayo_char_last_up_to_step __k) := by
  unfold __kayo_fn_char_last_up_to_fuel
  rw [char_last_up_to_raw_succ]
  cases KayoProg.run (__kayo_body_char_last_up_to s t p) (runFuel kayo_char_last_up_to_step __k) <;> rfl

theorem char_last_up_to_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) (p : Int) :
    runFuel kayo_char_last_up_to_step __k (.call_char_last_up_to s t p) = tagOutcome kayo_char_last_up_toOut.ret_char_last_up_to (__kayo_fn_char_last_up_to_fuel __k s t p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [char_last_up_to_raw_succ, char_last_up_to_succ]

theorem char_last_up_to_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (p : Int) (__out : kayo_char_last_up_toOut)
    (__h : runFuel kayo_char_last_up_to_step __k (.call_char_last_up_to s t p) = .ok __out) :
    ∃ __v : Int, __out = .ret_char_last_up_to __v ∧ __kayo_fn_char_last_up_to_fuel __k s t p = .ok __v := by
  rw [char_last_up_to_dispatch] at __h
  cases __r : __kayo_fn_char_last_up_to_fuel __k s t p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem char_last_up_to_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) (p : Int) :
    KayoProg.eval (__kayo_req_char_last_up_to (ε := ε) s t p) (runFuel kayo_char_last_up_to_step __k) =
      match __kayo_fn_char_last_up_to_fuel __k s t p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_char_last_up_to KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, char_last_up_to_dispatch]
  cases __kayo_fn_char_last_up_to_fuel __k s t p <;> rfl

theorem char_last_up_to_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) (p : Int) :
    KayoProg.run (__kayo_req_char_last_up_to (ε := Empty) s t p) (runFuel kayo_char_last_up_to_step __k) = __kayo_fn_char_last_up_to_fuel __k s t p := by
  unfold KayoProg.run
  rw [char_last_up_to_request_eval]
  cases __kayo_fn_char_last_up_to_fuel __k s t p <;> rfl


end KayoSpec
