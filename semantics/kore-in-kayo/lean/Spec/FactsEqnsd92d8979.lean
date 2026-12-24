module
public import Spec.Facts

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fc_member_zero (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) :
    __kayo_fn_fc_member_fuel 0 th us pos path x p = .timeout := rfl

theorem fc_member_raw_succ (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_fc_member_step (__k + 1) (.call_fc_member th us pos path x p) =
      tagOutcome kayo_fc_memberOut.ret_fc_member (KayoProg.run (__kayo_body_fc_member th us pos path x p) (runFuel kayo_fc_member_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_member th us pos path x p) (runFuel kayo_fc_member_step __k) kayo_fc_memberOut.ret_fc_member

theorem fc_member_succ (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) :
    __kayo_fn_fc_member_fuel (__k + 1) th us pos path x p = KayoProg.run (__kayo_body_fc_member th us pos path x p) (runFuel kayo_fc_member_step __k) := by
  unfold __kayo_fn_fc_member_fuel
  rw [fc_member_raw_succ]
  cases KayoProg.run (__kayo_body_fc_member th us pos path x p) (runFuel kayo_fc_member_step __k) <;> rfl

theorem fc_member_dispatch (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_fc_member_step __k (.call_fc_member th us pos path x p) = tagOutcome kayo_fc_memberOut.ret_fc_member (__kayo_fn_fc_member_fuel __k th us pos path x p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_member_raw_succ, fc_member_succ]

theorem fc_member_return_tag (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) (__out : kayo_fc_memberOut)
    (__h : runFuel kayo_fc_member_step __k (.call_fc_member th us pos path x p) = .ok __out) :
    ∃ __v : Fm, __out = .ret_fc_member __v ∧ __kayo_fn_fc_member_fuel __k th us pos path x p = .ok __v := by
  rw [fc_member_dispatch] at __h
  cases __r : __kayo_fn_fc_member_fuel __k th us pos path x p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_member_request_eval {ε : Type} (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_fc_member (ε := ε) th us pos path x p) (runFuel kayo_fc_member_step __k) =
      match __kayo_fn_fc_member_fuel __k th us pos path x p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_member KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_member_dispatch]
  cases __kayo_fn_fc_member_fuel __k th us pos path x p <;> rfl

theorem fc_member_request_run (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_fc_member (ε := Empty) th us pos path x p) (runFuel kayo_fc_member_step __k) = __kayo_fn_fc_member_fuel __k th us pos path x p := by
  unfold KayoProg.run
  rw [fc_member_request_eval]
  cases __kayo_fn_fc_member_fuel __k th us pos path x p <;> rfl


theorem fc_meets_zero (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    __kayo_fn_fc_meets_fuel 0 th us pos path p xs = .timeout := rfl

theorem fc_meets_raw_succ (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    runFuel kayo_fc_member_step (__k + 1) (.call_fc_meets th us pos path p xs) =
      tagOutcome kayo_fc_memberOut.ret_fc_meets (KayoProg.run (__kayo_body_fc_meets th us pos path p xs) (runFuel kayo_fc_member_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_meets th us pos path p xs) (runFuel kayo_fc_member_step __k) kayo_fc_memberOut.ret_fc_meets

theorem fc_meets_succ (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    __kayo_fn_fc_meets_fuel (__k + 1) th us pos path p xs = KayoProg.run (__kayo_body_fc_meets th us pos path p xs) (runFuel kayo_fc_member_step __k) := by
  unfold __kayo_fn_fc_meets_fuel
  rw [fc_meets_raw_succ]
  cases KayoProg.run (__kayo_body_fc_meets th us pos path p xs) (runFuel kayo_fc_member_step __k) <;> rfl

theorem fc_meets_dispatch (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    runFuel kayo_fc_member_step __k (.call_fc_meets th us pos path p xs) = tagOutcome kayo_fc_memberOut.ret_fc_meets (__kayo_fn_fc_meets_fuel __k th us pos path p xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_meets_raw_succ, fc_meets_succ]

theorem fc_meets_return_tag (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) (__out : kayo_fc_memberOut)
    (__h : runFuel kayo_fc_member_step __k (.call_fc_meets th us pos path p xs) = .ok __out) :
    ∃ __v : Fm, __out = .ret_fc_meets __v ∧ __kayo_fn_fc_meets_fuel __k th us pos path p xs = .ok __v := by
  rw [fc_meets_dispatch] at __h
  cases __r : __kayo_fn_fc_meets_fuel __k th us pos path p xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_meets_request_eval {ε : Type} (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_fc_meets (ε := ε) th us pos path p xs) (runFuel kayo_fc_member_step __k) =
      match __kayo_fn_fc_meets_fuel __k th us pos path p xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_meets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_meets_dispatch]
  cases __kayo_fn_fc_meets_fuel __k th us pos path p xs <;> rfl

theorem fc_meets_request_run (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_fc_meets (ε := Empty) th us pos path p xs) (runFuel kayo_fc_member_step __k) = __kayo_fn_fc_meets_fuel __k th us pos path p xs := by
  unfold KayoProg.run
  rw [fc_meets_request_eval]
  cases __kayo_fn_fc_meets_fuel __k th us pos path p xs <;> rfl


theorem fc_holds_zero (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) :
    __kayo_fn_fc_holds_fuel 0 th us pos path p = .timeout := rfl

theorem fc_holds_raw_succ (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) :
    runFuel kayo_fc_member_step (__k + 1) (.call_fc_holds th us pos path p) =
      tagOutcome kayo_fc_memberOut.ret_fc_holds (KayoProg.run (__kayo_body_fc_holds th us pos path p) (runFuel kayo_fc_member_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_holds th us pos path p) (runFuel kayo_fc_member_step __k) kayo_fc_memberOut.ret_fc_holds

theorem fc_holds_succ (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) :
    __kayo_fn_fc_holds_fuel (__k + 1) th us pos path p = KayoProg.run (__kayo_body_fc_holds th us pos path p) (runFuel kayo_fc_member_step __k) := by
  unfold __kayo_fn_fc_holds_fuel
  rw [fc_holds_raw_succ]
  cases KayoProg.run (__kayo_body_fc_holds th us pos path p) (runFuel kayo_fc_member_step __k) <;> rfl

theorem fc_holds_dispatch (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) :
    runFuel kayo_fc_member_step __k (.call_fc_holds th us pos path p) = tagOutcome kayo_fc_memberOut.ret_fc_holds (__kayo_fn_fc_holds_fuel __k th us pos path p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_holds_raw_succ, fc_holds_succ]

theorem fc_holds_return_tag (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (__out : kayo_fc_memberOut)
    (__h : runFuel kayo_fc_member_step __k (.call_fc_holds th us pos path p) = .ok __out) :
    ∃ __v : Fm, __out = .ret_fc_holds __v ∧ __kayo_fn_fc_holds_fuel __k th us pos path p = .ok __v := by
  rw [fc_holds_dispatch] at __h
  cases __r : __kayo_fn_fc_holds_fuel __k th us pos path p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_holds_request_eval {ε : Type} (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_fc_holds (ε := ε) th us pos path p) (runFuel kayo_fc_member_step __k) =
      match __kayo_fn_fc_holds_fuel __k th us pos path p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_holds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_holds_dispatch]
  cases __kayo_fn_fc_holds_fuel __k th us pos path p <;> rfl

theorem fc_holds_request_run (__k : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_fc_holds (ε := Empty) th us pos path p) (runFuel kayo_fc_member_step __k) = __kayo_fn_fc_holds_fuel __k th us pos path p := by
  unfold KayoProg.run
  rw [fc_holds_request_eval]
  cases __kayo_fn_fc_holds_fuel __k th us pos path p <;> rfl


theorem fc_one_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_fc_one_fuel 0 th p = .timeout := rfl

theorem fc_one_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_fc_one_step (__k + 1) (.call_fc_one th p) =
      tagOutcome kayo_fc_oneOut.ret_fc_one (KayoProg.run (__kayo_body_fc_one th p) (runFuel kayo_fc_one_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_one th p) (runFuel kayo_fc_one_step __k) kayo_fc_oneOut.ret_fc_one

theorem fc_one_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_fc_one_fuel (__k + 1) th p = KayoProg.run (__kayo_body_fc_one th p) (runFuel kayo_fc_one_step __k) := by
  unfold __kayo_fn_fc_one_fuel
  rw [fc_one_raw_succ]
  cases KayoProg.run (__kayo_body_fc_one th p) (runFuel kayo_fc_one_step __k) <;> rfl

theorem fc_one_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_fc_one_step __k (.call_fc_one th p) = tagOutcome kayo_fc_oneOut.ret_fc_one (__kayo_fn_fc_one_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_one_raw_succ, fc_one_succ]

theorem fc_one_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_fc_oneOut)
    (__h : runFuel kayo_fc_one_step __k (.call_fc_one th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_fc_one __v ∧ __kayo_fn_fc_one_fuel __k th p = .ok __v := by
  rw [fc_one_dispatch] at __h
  cases __r : __kayo_fn_fc_one_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_one_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_fc_one (ε := ε) th p) (runFuel kayo_fc_one_step __k) =
      match __kayo_fn_fc_one_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_one KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_one_dispatch]
  cases __kayo_fn_fc_one_fuel __k th p <;> rfl

theorem fc_one_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_fc_one (ε := Empty) th p) (runFuel kayo_fc_one_step __k) = __kayo_fn_fc_one_fuel __k th p := by
  unfold KayoProg.run
  rw [fc_one_request_eval]
  cases __kayo_fn_fc_one_fuel __k th p <;> rfl


end KayoSpec
