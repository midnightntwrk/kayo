module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem commuted_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_commuted_fuel 0 th p = .timeout := rfl

theorem commuted_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_commuted_step (__k + 1) (.call_commuted th p) =
      tagOutcome kayo_commutedOut.ret_commuted (KayoProg.run (__kayo_body_commuted th p) (runFuel kayo_commuted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_commuted th p) (runFuel kayo_commuted_step __k) kayo_commutedOut.ret_commuted

theorem commuted_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_commuted_fuel (__k + 1) th p = KayoProg.run (__kayo_body_commuted th p) (runFuel kayo_commuted_step __k) := by
  unfold __kayo_fn_commuted_fuel
  rw [commuted_raw_succ]
  cases KayoProg.run (__kayo_body_commuted th p) (runFuel kayo_commuted_step __k) <;> rfl

theorem commuted_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_commuted_step __k (.call_commuted th p) = tagOutcome kayo_commutedOut.ret_commuted (__kayo_fn_commuted_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [commuted_raw_succ, commuted_succ]

theorem commuted_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_commutedOut)
    (__h : runFuel kayo_commuted_step __k (.call_commuted th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_commuted __v ∧ __kayo_fn_commuted_fuel __k th p = .ok __v := by
  rw [commuted_dispatch] at __h
  cases __r : __kayo_fn_commuted_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem commuted_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_commuted (ε := ε) th p) (runFuel kayo_commuted_step __k) =
      match __kayo_fn_commuted_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_commuted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, commuted_dispatch]
  cases __kayo_fn_commuted_fuel __k th p <;> rfl

theorem commuted_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_commuted (ε := Empty) th p) (runFuel kayo_commuted_step __k) = __kayo_fn_commuted_fuel __k th p := by
  unfold KayoProg.run
  rw [commuted_request_eval]
  cases __kayo_fn_commuted_fuel __k th p <;> rfl


theorem kids_cmp_zero (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_kids_cmp_fuel 0 xs ys = .timeout := rfl

theorem kids_cmp_raw_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_kids_cmp_step (__k + 1) (.call_kids_cmp xs ys) =
      tagOutcome kayo_kids_cmpOut.ret_kids_cmp (KayoProg.run (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k) kayo_kids_cmpOut.ret_kids_cmp

theorem kids_cmp_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_kids_cmp_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k) := by
  unfold __kayo_fn_kids_cmp_fuel
  rw [kids_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k) <;> rfl

theorem kids_cmp_dispatch (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_kids_cmp_step __k (.call_kids_cmp xs ys) = tagOutcome kayo_kids_cmpOut.ret_kids_cmp (__kayo_fn_kids_cmp_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [kids_cmp_raw_succ, kids_cmp_succ]

theorem kids_cmp_return_tag (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_kids_cmpOut)
    (__h : runFuel kayo_kids_cmp_step __k (.call_kids_cmp xs ys) = .ok __out) :
    ∃ __v : Int, __out = .ret_kids_cmp __v ∧ __kayo_fn_kids_cmp_fuel __k xs ys = .ok __v := by
  rw [kids_cmp_dispatch] at __h
  cases __r : __kayo_fn_kids_cmp_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem kids_cmp_request_eval {ε : Type} (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_kids_cmp (ε := ε) xs ys) (runFuel kayo_kids_cmp_step __k) =
      match __kayo_fn_kids_cmp_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_kids_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, kids_cmp_dispatch]
  cases __kayo_fn_kids_cmp_fuel __k xs ys <;> rfl

theorem kids_cmp_request_run (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_kids_cmp (ε := Empty) xs ys) (runFuel kayo_kids_cmp_step __k) = __kayo_fn_kids_cmp_fuel __k xs ys := by
  unfold KayoProg.run
  rw [kids_cmp_request_eval]
  cases __kayo_fn_kids_cmp_fuel __k xs ys <;> rfl


theorem pat_cmp_zero (a : KorePattern) (b : KorePattern) :
    __kayo_fn_pat_cmp_fuel 0 a b = .timeout := rfl

theorem pat_cmp_raw_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_kids_cmp_step (__k + 1) (.call_pat_cmp a b) =
      tagOutcome kayo_kids_cmpOut.ret_pat_cmp (KayoProg.run (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k) kayo_kids_cmpOut.ret_pat_cmp

theorem pat_cmp_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_pat_cmp_fuel (__k + 1) a b = KayoProg.run (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k) := by
  unfold __kayo_fn_pat_cmp_fuel
  rw [pat_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k) <;> rfl

theorem pat_cmp_dispatch (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_kids_cmp_step __k (.call_pat_cmp a b) = tagOutcome kayo_kids_cmpOut.ret_pat_cmp (__kayo_fn_pat_cmp_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_cmp_raw_succ, pat_cmp_succ]

theorem pat_cmp_return_tag (__k : Nat) (a : KorePattern) (b : KorePattern) (__out : kayo_kids_cmpOut)
    (__h : runFuel kayo_kids_cmp_step __k (.call_pat_cmp a b) = .ok __out) :
    ∃ __v : Int, __out = .ret_pat_cmp __v ∧ __kayo_fn_pat_cmp_fuel __k a b = .ok __v := by
  rw [pat_cmp_dispatch] at __h
  cases __r : __kayo_fn_pat_cmp_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_cmp_request_eval {ε : Type} (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_pat_cmp (ε := ε) a b) (runFuel kayo_kids_cmp_step __k) =
      match __kayo_fn_pat_cmp_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_cmp_dispatch]
  cases __kayo_fn_pat_cmp_fuel __k a b <;> rfl

theorem pat_cmp_request_run (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_pat_cmp (ε := Empty) a b) (runFuel kayo_kids_cmp_step __k) = __kayo_fn_pat_cmp_fuel __k a b := by
  unfold KayoProg.run
  rw [pat_cmp_request_eval]
  cases __kayo_fn_pat_cmp_fuel __k a b <;> rfl


theorem cast_apart_zero (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    __kayo_fn_cast_apart_fuel 0 th fs gs ys = .timeout := rfl

theorem cast_apart_raw_succ (__k : Nat) (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    runFuel kayo_cast_apart_step (__k + 1) (.call_cast_apart th fs gs ys) =
      tagOutcome kayo_cast_apartOut.ret_cast_apart (KayoProg.run (__kayo_body_cast_apart th fs gs ys) (runFuel kayo_cast_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cast_apart th fs gs ys) (runFuel kayo_cast_apart_step __k) kayo_cast_apartOut.ret_cast_apart

theorem cast_apart_succ (__k : Nat) (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    __kayo_fn_cast_apart_fuel (__k + 1) th fs gs ys = KayoProg.run (__kayo_body_cast_apart th fs gs ys) (runFuel kayo_cast_apart_step __k) := by
  unfold __kayo_fn_cast_apart_fuel
  rw [cast_apart_raw_succ]
  cases KayoProg.run (__kayo_body_cast_apart th fs gs ys) (runFuel kayo_cast_apart_step __k) <;> rfl

theorem cast_apart_dispatch (__k : Nat) (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    runFuel kayo_cast_apart_step __k (.call_cast_apart th fs gs ys) = tagOutcome kayo_cast_apartOut.ret_cast_apart (__kayo_fn_cast_apart_fuel __k th fs gs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cast_apart_raw_succ, cast_apart_succ]

theorem cast_apart_return_tag (__k : Nat) (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) (__out : kayo_cast_apartOut)
    (__h : runFuel kayo_cast_apart_step __k (.call_cast_apart th fs gs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cast_apart __v ∧ __kayo_fn_cast_apart_fuel __k th fs gs ys = .ok __v := by
  rw [cast_apart_dispatch] at __h
  cases __r : __kayo_fn_cast_apart_fuel __k th fs gs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cast_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_cast_apart (ε := ε) th fs gs ys) (runFuel kayo_cast_apart_step __k) =
      match __kayo_fn_cast_apart_fuel __k th fs gs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cast_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cast_apart_dispatch]
  cases __kayo_fn_cast_apart_fuel __k th fs gs ys <;> rfl

theorem cast_apart_request_run (__k : Nat) (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_cast_apart (ε := Empty) th fs gs ys) (runFuel kayo_cast_apart_step __k) = __kayo_fn_cast_apart_fuel __k th fs gs ys := by
  unfold KayoProg.run
  rw [cast_apart_request_eval]
  cases __kayo_fn_cast_apart_fuel __k th fs gs ys <;> rfl


theorem one_value_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_one_value_fuel 0 th p = .timeout := rfl

theorem one_value_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_one_value_step (__k + 1) (.call_one_value th p) =
      tagOutcome kayo_one_valueOut.ret_one_value (KayoProg.run (__kayo_body_one_value th p) (runFuel kayo_one_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_one_value th p) (runFuel kayo_one_value_step __k) kayo_one_valueOut.ret_one_value

theorem one_value_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_one_value_fuel (__k + 1) th p = KayoProg.run (__kayo_body_one_value th p) (runFuel kayo_one_value_step __k) := by
  unfold __kayo_fn_one_value_fuel
  rw [one_value_raw_succ]
  cases KayoProg.run (__kayo_body_one_value th p) (runFuel kayo_one_value_step __k) <;> rfl

theorem one_value_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_one_value_step __k (.call_one_value th p) = tagOutcome kayo_one_valueOut.ret_one_value (__kayo_fn_one_value_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [one_value_raw_succ, one_value_succ]

theorem one_value_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_one_valueOut)
    (__h : runFuel kayo_one_value_step __k (.call_one_value th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_one_value __v ∧ __kayo_fn_one_value_fuel __k th p = .ok __v := by
  rw [one_value_dispatch] at __h
  cases __r : __kayo_fn_one_value_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem one_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_one_value (ε := ε) th p) (runFuel kayo_one_value_step __k) =
      match __kayo_fn_one_value_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_one_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, one_value_dispatch]
  cases __kayo_fn_one_value_fuel __k th p <;> rfl

theorem one_value_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_one_value (ε := Empty) th p) (runFuel kayo_one_value_step __k) = __kayo_fn_one_value_fuel __k th p := by
  unfold KayoProg.run
  rw [one_value_request_eval]
  cases __kayo_fn_one_value_fuel __k th p <;> rfl


end KayoSpec
