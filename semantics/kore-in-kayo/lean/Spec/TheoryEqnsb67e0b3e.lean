module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem prop_fold_zero (p : KorePattern) :
    __kayo_fn_prop_fold_fuel 0 p = .timeout := rfl

theorem prop_fold_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_prop_fold_step (__k + 1) (.call_prop_fold p) =
      tagOutcome kayo_prop_foldOut.ret_prop_fold (KayoProg.run (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k) kayo_prop_foldOut.ret_prop_fold

theorem prop_fold_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_prop_fold_fuel (__k + 1) p = KayoProg.run (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k) := by
  unfold __kayo_fn_prop_fold_fuel
  rw [prop_fold_raw_succ]
  cases KayoProg.run (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k) <;> rfl

theorem prop_fold_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_prop_fold_step __k (.call_prop_fold p) = tagOutcome kayo_prop_foldOut.ret_prop_fold (__kayo_fn_prop_fold_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [prop_fold_raw_succ, prop_fold_succ]

theorem prop_fold_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_prop_foldOut)
    (__h : runFuel kayo_prop_fold_step __k (.call_prop_fold p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_prop_fold __v ∧ __kayo_fn_prop_fold_fuel __k p = .ok __v := by
  rw [prop_fold_dispatch] at __h
  cases __r : __kayo_fn_prop_fold_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem prop_fold_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_prop_fold (ε := ε) p) (runFuel kayo_prop_fold_step __k) =
      match __kayo_fn_prop_fold_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_prop_fold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, prop_fold_dispatch]
  cases __kayo_fn_prop_fold_fuel __k p <;> rfl

theorem prop_fold_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_prop_fold (ε := Empty) p) (runFuel kayo_prop_fold_step __k) = __kayo_fn_prop_fold_fuel __k p := by
  unfold KayoProg.run
  rw [prop_fold_request_eval]
  cases __kayo_fn_prop_fold_fuel __k p <;> rfl


theorem same_spelling_zero (a : KorePattern) (b : KorePattern) :
    __kayo_fn_same_spelling_fuel 0 a b = .timeout := rfl

theorem same_spelling_raw_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_same_spelling_step (__k + 1) (.call_same_spelling a b) =
      tagOutcome kayo_same_spellingOut.ret_same_spelling (KayoProg.run (__kayo_body_same_spelling a b) (runFuel kayo_same_spelling_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_same_spelling a b) (runFuel kayo_same_spelling_step __k) kayo_same_spellingOut.ret_same_spelling

theorem same_spelling_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_same_spelling_fuel (__k + 1) a b = KayoProg.run (__kayo_body_same_spelling a b) (runFuel kayo_same_spelling_step __k) := by
  unfold __kayo_fn_same_spelling_fuel
  rw [same_spelling_raw_succ]
  cases KayoProg.run (__kayo_body_same_spelling a b) (runFuel kayo_same_spelling_step __k) <;> rfl

theorem same_spelling_dispatch (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_same_spelling_step __k (.call_same_spelling a b) = tagOutcome kayo_same_spellingOut.ret_same_spelling (__kayo_fn_same_spelling_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [same_spelling_raw_succ, same_spelling_succ]

theorem same_spelling_return_tag (__k : Nat) (a : KorePattern) (b : KorePattern) (__out : kayo_same_spellingOut)
    (__h : runFuel kayo_same_spelling_step __k (.call_same_spelling a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_same_spelling __v ∧ __kayo_fn_same_spelling_fuel __k a b = .ok __v := by
  rw [same_spelling_dispatch] at __h
  cases __r : __kayo_fn_same_spelling_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem same_spelling_request_eval {ε : Type} (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_same_spelling (ε := ε) a b) (runFuel kayo_same_spelling_step __k) =
      match __kayo_fn_same_spelling_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_same_spelling KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, same_spelling_dispatch]
  cases __kayo_fn_same_spelling_fuel __k a b <;> rfl

theorem same_spelling_request_run (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_same_spelling (ε := Empty) a b) (runFuel kayo_same_spelling_step __k) = __kayo_fn_same_spelling_fuel __k a b := by
  unfold KayoProg.run
  rw [same_spelling_request_eval]
  cases __kayo_fn_same_spelling_fuel __k a b <;> rfl


theorem same_spellings_zero (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_same_spellings_fuel 0 xs ys = .timeout := rfl

theorem same_spellings_raw_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_same_spelling_step (__k + 1) (.call_same_spellings xs ys) =
      tagOutcome kayo_same_spellingOut.ret_same_spellings (KayoProg.run (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spelling_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spelling_step __k) kayo_same_spellingOut.ret_same_spellings

theorem same_spellings_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_same_spellings_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spelling_step __k) := by
  unfold __kayo_fn_same_spellings_fuel
  rw [same_spellings_raw_succ]
  cases KayoProg.run (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spelling_step __k) <;> rfl

theorem same_spellings_dispatch (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_same_spelling_step __k (.call_same_spellings xs ys) = tagOutcome kayo_same_spellingOut.ret_same_spellings (__kayo_fn_same_spellings_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [same_spellings_raw_succ, same_spellings_succ]

theorem same_spellings_return_tag (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_same_spellingOut)
    (__h : runFuel kayo_same_spelling_step __k (.call_same_spellings xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_same_spellings __v ∧ __kayo_fn_same_spellings_fuel __k xs ys = .ok __v := by
  rw [same_spellings_dispatch] at __h
  cases __r : __kayo_fn_same_spellings_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem same_spellings_request_eval {ε : Type} (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_same_spellings (ε := ε) xs ys) (runFuel kayo_same_spelling_step __k) =
      match __kayo_fn_same_spellings_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_same_spellings KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, same_spellings_dispatch]
  cases __kayo_fn_same_spellings_fuel __k xs ys <;> rfl

theorem same_spellings_request_run (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_same_spellings (ε := Empty) xs ys) (runFuel kayo_same_spelling_step __k) = __kayo_fn_same_spellings_fuel __k xs ys := by
  unfold KayoProg.run
  rw [same_spellings_request_eval]
  cases __kayo_fn_same_spellings_fuel __k xs ys <;> rfl


end KayoSpec
