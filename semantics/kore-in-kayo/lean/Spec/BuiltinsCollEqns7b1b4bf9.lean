module
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_unwritten_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_unwritten_fuel 0 th p = .timeout := rfl

theorem holds_unwritten_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_unwritten_step (__k + 1) (.call_holds_unwritten th p) =
      tagOutcome kayo_holds_unwrittenOut.ret_holds_unwritten (KayoProg.run (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k) kayo_holds_unwrittenOut.ret_holds_unwritten

theorem holds_unwritten_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_unwritten_fuel (__k + 1) th p = KayoProg.run (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k) := by
  unfold __kayo_fn_holds_unwritten_fuel
  rw [holds_unwritten_raw_succ]
  cases KayoProg.run (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k) <;> rfl

theorem holds_unwritten_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_unwritten_step __k (.call_holds_unwritten th p) = tagOutcome kayo_holds_unwrittenOut.ret_holds_unwritten (__kayo_fn_holds_unwritten_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_unwritten_raw_succ, holds_unwritten_succ]

theorem holds_unwritten_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_holds_unwrittenOut)
    (__h : runFuel kayo_holds_unwritten_step __k (.call_holds_unwritten th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_unwritten __v ∧ __kayo_fn_holds_unwritten_fuel __k th p = .ok __v := by
  rw [holds_unwritten_dispatch] at __h
  cases __r : __kayo_fn_holds_unwritten_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_unwritten_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_unwritten (ε := ε) th p) (runFuel kayo_holds_unwritten_step __k) =
      match __kayo_fn_holds_unwritten_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_unwritten KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_unwritten_dispatch]
  cases __kayo_fn_holds_unwritten_fuel __k th p <;> rfl

theorem holds_unwritten_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_unwritten (ε := Empty) th p) (runFuel kayo_holds_unwritten_step __k) = __kayo_fn_holds_unwritten_fuel __k th p := by
  unfold KayoProg.run
  rw [holds_unwritten_request_eval]
  cases __kayo_fn_holds_unwritten_fuel __k th p <;> rfl


theorem occurs_in_zero (x : KorePattern) (p : KorePattern) :
    __kayo_fn_occurs_in_fuel 0 x p = .timeout := rfl

theorem occurs_in_raw_succ (__k : Nat) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_occurs_in_step (__k + 1) (.call_occurs_in x p) =
      tagOutcome kayo_occurs_inOut.ret_occurs_in (KayoProg.run (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k) kayo_occurs_inOut.ret_occurs_in

theorem occurs_in_succ (__k : Nat) (x : KorePattern) (p : KorePattern) :
    __kayo_fn_occurs_in_fuel (__k + 1) x p = KayoProg.run (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k) := by
  unfold __kayo_fn_occurs_in_fuel
  rw [occurs_in_raw_succ]
  cases KayoProg.run (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k) <;> rfl

theorem occurs_in_dispatch (__k : Nat) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_occurs_in_step __k (.call_occurs_in x p) = tagOutcome kayo_occurs_inOut.ret_occurs_in (__kayo_fn_occurs_in_fuel __k x p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [occurs_in_raw_succ, occurs_in_succ]

theorem occurs_in_return_tag (__k : Nat) (x : KorePattern) (p : KorePattern) (__out : kayo_occurs_inOut)
    (__h : runFuel kayo_occurs_in_step __k (.call_occurs_in x p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_occurs_in __v ∧ __kayo_fn_occurs_in_fuel __k x p = .ok __v := by
  rw [occurs_in_dispatch] at __h
  cases __r : __kayo_fn_occurs_in_fuel __k x p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem occurs_in_request_eval {ε : Type} (__k : Nat) (x : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_occurs_in (ε := ε) x p) (runFuel kayo_occurs_in_step __k) =
      match __kayo_fn_occurs_in_fuel __k x p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_occurs_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, occurs_in_dispatch]
  cases __kayo_fn_occurs_in_fuel __k x p <;> rfl

theorem occurs_in_request_run (__k : Nat) (x : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_occurs_in (ε := Empty) x p) (runFuel kayo_occurs_in_step __k) = __kayo_fn_occurs_in_fuel __k x p := by
  unfold KayoProg.run
  rw [occurs_in_request_eval]
  cases __kayo_fn_occurs_in_fuel __k x p <;> rfl


theorem dedup_zero (th : Theory) (xs : (List KorePattern)) :
    __kayo_fn_dedup_fuel 0 th xs = .timeout := rfl

theorem dedup_raw_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    runFuel kayo_dedup_step (__k + 1) (.call_dedup th xs) =
      tagOutcome kayo_dedupOut.ret_dedup (KayoProg.run (__kayo_body_dedup th xs) (runFuel kayo_dedup_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_dedup th xs) (runFuel kayo_dedup_step __k) kayo_dedupOut.ret_dedup

theorem dedup_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    __kayo_fn_dedup_fuel (__k + 1) th xs = KayoProg.run (__kayo_body_dedup th xs) (runFuel kayo_dedup_step __k) := by
  unfold __kayo_fn_dedup_fuel
  rw [dedup_raw_succ]
  cases KayoProg.run (__kayo_body_dedup th xs) (runFuel kayo_dedup_step __k) <;> rfl

theorem dedup_dispatch (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    runFuel kayo_dedup_step __k (.call_dedup th xs) = tagOutcome kayo_dedupOut.ret_dedup (__kayo_fn_dedup_fuel __k th xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [dedup_raw_succ, dedup_succ]

theorem dedup_return_tag (__k : Nat) (th : Theory) (xs : (List KorePattern)) (__out : kayo_dedupOut)
    (__h : runFuel kayo_dedup_step __k (.call_dedup th xs) = .ok __out) :
    ∃ __v : (Option (List KorePattern)), __out = .ret_dedup __v ∧ __kayo_fn_dedup_fuel __k th xs = .ok __v := by
  rw [dedup_dispatch] at __h
  cases __r : __kayo_fn_dedup_fuel __k th xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem dedup_request_eval {ε : Type} (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_dedup (ε := ε) th xs) (runFuel kayo_dedup_step __k) =
      match __kayo_fn_dedup_fuel __k th xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_dedup KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, dedup_dispatch]
  cases __kayo_fn_dedup_fuel __k th xs <;> rfl

theorem dedup_request_run (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_dedup (ε := Empty) th xs) (runFuel kayo_dedup_step __k) = __kayo_fn_dedup_fuel __k th xs := by
  unfold KayoProg.run
  rw [dedup_request_eval]
  cases __kayo_fn_dedup_fuel __k th xs <;> rfl


theorem repeat_zero (x : KorePattern) (n : Int) (acc : (List KorePattern)) :
    __kayo_fn_repeat_fuel 0 x n acc = .timeout := rfl

theorem repeat_raw_succ (__k : Nat) (x : KorePattern) (n : Int) (acc : (List KorePattern)) :
    runFuel kayo_repeat_step (__k + 1) (.call_repeat x n acc) =
      tagOutcome kayo_repeatOut.ret_repeat (KayoProg.run (__kayo_body_repeat x n acc) (runFuel kayo_repeat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_repeat x n acc) (runFuel kayo_repeat_step __k) kayo_repeatOut.ret_repeat

theorem repeat_succ (__k : Nat) (x : KorePattern) (n : Int) (acc : (List KorePattern)) :
    __kayo_fn_repeat_fuel (__k + 1) x n acc = KayoProg.run (__kayo_body_repeat x n acc) (runFuel kayo_repeat_step __k) := by
  unfold __kayo_fn_repeat_fuel
  rw [repeat_raw_succ]
  cases KayoProg.run (__kayo_body_repeat x n acc) (runFuel kayo_repeat_step __k) <;> rfl

theorem repeat_dispatch (__k : Nat) (x : KorePattern) (n : Int) (acc : (List KorePattern)) :
    runFuel kayo_repeat_step __k (.call_repeat x n acc) = tagOutcome kayo_repeatOut.ret_repeat (__kayo_fn_repeat_fuel __k x n acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [repeat_raw_succ, repeat_succ]

theorem repeat_return_tag (__k : Nat) (x : KorePattern) (n : Int) (acc : (List KorePattern)) (__out : kayo_repeatOut)
    (__h : runFuel kayo_repeat_step __k (.call_repeat x n acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_repeat __v ∧ __kayo_fn_repeat_fuel __k x n acc = .ok __v := by
  rw [repeat_dispatch] at __h
  cases __r : __kayo_fn_repeat_fuel __k x n acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem repeat_request_eval {ε : Type} (__k : Nat) (x : KorePattern) (n : Int) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_repeat (ε := ε) x n acc) (runFuel kayo_repeat_step __k) =
      match __kayo_fn_repeat_fuel __k x n acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_repeat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, repeat_dispatch]
  cases __kayo_fn_repeat_fuel __k x n acc <;> rfl

theorem repeat_request_run (__k : Nat) (x : KorePattern) (n : Int) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_repeat (ε := Empty) x n acc) (runFuel kayo_repeat_step __k) = __kayo_fn_repeat_fuel __k x n acc := by
  unfold KayoProg.run
  rw [repeat_request_eval]
  cases __kayo_fn_repeat_fuel __k x n acc <;> rfl


end KayoSpec
