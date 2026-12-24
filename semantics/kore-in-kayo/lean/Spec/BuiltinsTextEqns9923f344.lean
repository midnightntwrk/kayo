module
public import Spec.BuiltinsText

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem overlap_from_zero (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) :
    __kayo_fn_overlap_from_fuel 0 s t prev i = .timeout := rfl

theorem overlap_from_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) :
    runFuel kayo_overlap_from_step (__k + 1) (.call_overlap_from s t prev i) =
      tagOutcome kayo_overlap_fromOut.ret_overlap_from (KayoProg.run (__kayo_body_overlap_from s t prev i) (runFuel kayo_overlap_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_overlap_from s t prev i) (runFuel kayo_overlap_from_step __k) kayo_overlap_fromOut.ret_overlap_from

theorem overlap_from_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) :
    __kayo_fn_overlap_from_fuel (__k + 1) s t prev i = KayoProg.run (__kayo_body_overlap_from s t prev i) (runFuel kayo_overlap_from_step __k) := by
  unfold __kayo_fn_overlap_from_fuel
  rw [overlap_from_raw_succ]
  cases KayoProg.run (__kayo_body_overlap_from s t prev i) (runFuel kayo_overlap_from_step __k) <;> rfl

theorem overlap_from_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) :
    runFuel kayo_overlap_from_step __k (.call_overlap_from s t prev i) = tagOutcome kayo_overlap_fromOut.ret_overlap_from (__kayo_fn_overlap_from_fuel __k s t prev i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [overlap_from_raw_succ, overlap_from_succ]

theorem overlap_from_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) (__out : kayo_overlap_fromOut)
    (__h : runFuel kayo_overlap_from_step __k (.call_overlap_from s t prev i) = .ok __out) :
    ∃ __v : Bool, __out = .ret_overlap_from __v ∧ __kayo_fn_overlap_from_fuel __k s t prev i = .ok __v := by
  rw [overlap_from_dispatch] at __h
  cases __r : __kayo_fn_overlap_from_fuel __k s t prev i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem overlap_from_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) :
    KayoProg.eval (__kayo_req_overlap_from (ε := ε) s t prev i) (runFuel kayo_overlap_from_step __k) =
      match __kayo_fn_overlap_from_fuel __k s t prev i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_overlap_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, overlap_from_dispatch]
  cases __kayo_fn_overlap_from_fuel __k s t prev i <;> rfl

theorem overlap_from_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) :
    KayoProg.run (__kayo_req_overlap_from (ε := Empty) s t prev i) (runFuel kayo_overlap_from_step __k) = __kayo_fn_overlap_from_fuel __k s t prev i := by
  unfold KayoProg.run
  rw [overlap_from_request_eval]
  cases __kayo_fn_overlap_from_fuel __k s t prev i <;> rfl


theorem before_each_zero (s : (List Int)) (r : (List Int)) (k : Int) :
    __kayo_fn_before_each_fuel 0 s r k = .timeout := rfl

theorem before_each_raw_succ (__k : Nat) (s : (List Int)) (r : (List Int)) (k : Int) :
    runFuel kayo_before_each_step (__k + 1) (.call_before_each s r k) =
      tagOutcome kayo_before_eachOut.ret_before_each (KayoProg.run (__kayo_body_before_each s r k) (runFuel kayo_before_each_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_before_each s r k) (runFuel kayo_before_each_step __k) kayo_before_eachOut.ret_before_each

theorem before_each_succ (__k : Nat) (s : (List Int)) (r : (List Int)) (k : Int) :
    __kayo_fn_before_each_fuel (__k + 1) s r k = KayoProg.run (__kayo_body_before_each s r k) (runFuel kayo_before_each_step __k) := by
  unfold __kayo_fn_before_each_fuel
  rw [before_each_raw_succ]
  cases KayoProg.run (__kayo_body_before_each s r k) (runFuel kayo_before_each_step __k) <;> rfl

theorem before_each_dispatch (__k : Nat) (s : (List Int)) (r : (List Int)) (k : Int) :
    runFuel kayo_before_each_step __k (.call_before_each s r k) = tagOutcome kayo_before_eachOut.ret_before_each (__kayo_fn_before_each_fuel __k s r k) := by
  cases __k with
  | zero => rfl
  | succ k => rw [before_each_raw_succ, before_each_succ]

theorem before_each_return_tag (__k : Nat) (s : (List Int)) (r : (List Int)) (k : Int) (__out : kayo_before_eachOut)
    (__h : runFuel kayo_before_each_step __k (.call_before_each s r k) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_before_each __v ∧ __kayo_fn_before_each_fuel __k s r k = .ok __v := by
  rw [before_each_dispatch] at __h
  cases __r : __kayo_fn_before_each_fuel __k s r k <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem before_each_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (r : (List Int)) (k : Int) :
    KayoProg.eval (__kayo_req_before_each (ε := ε) s r k) (runFuel kayo_before_each_step __k) =
      match __kayo_fn_before_each_fuel __k s r k with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_before_each KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, before_each_dispatch]
  cases __kayo_fn_before_each_fuel __k s r k <;> rfl

theorem before_each_request_run (__k : Nat) (s : (List Int)) (r : (List Int)) (k : Int) :
    KayoProg.run (__kayo_req_before_each (ε := Empty) s r k) (runFuel kayo_before_each_step __k) = __kayo_fn_before_each_fuel __k s r k := by
  unfold KayoProg.run
  rw [before_each_request_eval]
  cases __kayo_fn_before_each_fuel __k s r k <;> rfl


theorem text_codes_zero (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) :
    __kayo_worker_text_codes 0 t i acc __prev = .timeout := rfl

theorem text_codes_raw_succ (__k : Nat) (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) :
    runFuel kayo_text_codes_step (__k + 1) (.call_text_codes t i acc __prev) =
      tagOutcome kayo_text_codesOut.ret_text_codes (KayoProg.run (__kayo_body_text_codes t i acc __prev) (runFuel kayo_text_codes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_text_codes t i acc __prev) (runFuel kayo_text_codes_step __k) kayo_text_codesOut.ret_text_codes

theorem text_codes_succ (__k : Nat) (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) :
    __kayo_worker_text_codes (__k + 1) t i acc __prev = KayoProg.run (__kayo_body_text_codes t i acc __prev) (runFuel kayo_text_codes_step __k) := by
  unfold __kayo_worker_text_codes
  rw [text_codes_raw_succ]
  cases KayoProg.run (__kayo_body_text_codes t i acc __prev) (runFuel kayo_text_codes_step __k) <;> rfl

theorem text_codes_dispatch (__k : Nat) (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) :
    runFuel kayo_text_codes_step __k (.call_text_codes t i acc __prev) = tagOutcome kayo_text_codesOut.ret_text_codes (__kayo_worker_text_codes __k t i acc __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [text_codes_raw_succ, text_codes_succ]

theorem text_codes_return_tag (__k : Nat) (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) (__out : kayo_text_codesOut)
    (__h : runFuel kayo_text_codes_step __k (.call_text_codes t i acc __prev) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_text_codes __v ∧ __kayo_worker_text_codes __k t i acc __prev = .ok __v := by
  rw [text_codes_dispatch] at __h
  cases __r : __kayo_worker_text_codes __k t i acc __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem text_codes_request_eval {ε : Type} (__k : Nat) (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_text_codes (ε := ε) t i acc __prev) (runFuel kayo_text_codes_step __k) =
      match __kayo_worker_text_codes __k t i acc __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_text_codes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, text_codes_dispatch]
  cases __kayo_worker_text_codes __k t i acc __prev <;> rfl

theorem text_codes_request_run (__k : Nat) (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) :
    KayoProg.run (__kayo_req_text_codes (ε := Empty) t i acc __prev) (runFuel kayo_text_codes_step __k) = __kayo_worker_text_codes __k t i acc __prev := by
  unfold KayoProg.run
  rw [text_codes_request_eval]
  cases __kayo_worker_text_codes __k t i acc __prev <;> rfl


end KayoSpec
