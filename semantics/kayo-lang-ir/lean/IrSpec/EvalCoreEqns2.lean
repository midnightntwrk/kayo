module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem lex_before_zero (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    __kayo_fn_lex_before_fuel 0 ds xs ys = .timeout := rfl

theorem lex_before_raw_succ (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    runFuel kayo_lex_before_step (__k + 1) (.call_lex_before ds xs ys) =
      tagOutcome kayo_lex_beforeOut.ret_lex_before (KayoProg.run (__kayo_body_lex_before ds xs ys) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lex_before ds xs ys) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_lex_before

theorem lex_before_succ (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    __kayo_fn_lex_before_fuel (__k + 1) ds xs ys = KayoProg.run (__kayo_body_lex_before ds xs ys) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_lex_before_fuel
  rw [lex_before_raw_succ]
  cases KayoProg.run (__kayo_body_lex_before ds xs ys) (runFuel kayo_lex_before_step __k) <;> rfl

theorem lex_before_dispatch (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    runFuel kayo_lex_before_step __k (.call_lex_before ds xs ys) = tagOutcome kayo_lex_beforeOut.ret_lex_before (__kayo_fn_lex_before_fuel __k ds xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lex_before_raw_succ, lex_before_succ]

theorem lex_before_return_tag (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_lex_before ds xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_lex_before __v ∧ __kayo_fn_lex_before_fuel __k ds xs ys = .ok __v := by
  rw [lex_before_dispatch] at __h
  cases __r : __kayo_fn_lex_before_fuel __k ds xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lex_before_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    KayoProg.eval (__kayo_req_lex_before (ε := ε) ds xs ys) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_lex_before_fuel __k ds xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lex_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lex_before_dispatch]
  cases __kayo_fn_lex_before_fuel __k ds xs ys <;> rfl

theorem lex_before_request_run (__k : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    KayoProg.run (__kayo_req_lex_before (ε := Empty) ds xs ys) (runFuel kayo_lex_before_step __k) = __kayo_fn_lex_before_fuel __k ds xs ys := by
  unfold KayoProg.run
  rw [lex_before_request_eval]
  cases __kayo_fn_lex_before_fuel __k ds xs ys <;> rfl


theorem before_zero (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) :
    __kayo_fn_before_fuel 0 ds a b = .timeout := rfl

theorem before_raw_succ (__k : Nat) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) :
    runFuel kayo_lex_before_step (__k + 1) (.call_before ds a b) =
      tagOutcome kayo_lex_beforeOut.ret_before (KayoProg.run (__kayo_body_before ds a b) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_before ds a b) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_before

theorem before_succ (__k : Nat) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) :
    __kayo_fn_before_fuel (__k + 1) ds a b = KayoProg.run (__kayo_body_before ds a b) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_before_fuel
  rw [before_raw_succ]
  cases KayoProg.run (__kayo_body_before ds a b) (runFuel kayo_lex_before_step __k) <;> rfl

theorem before_dispatch (__k : Nat) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) :
    runFuel kayo_lex_before_step __k (.call_before ds a b) = tagOutcome kayo_lex_beforeOut.ret_before (__kayo_fn_before_fuel __k ds a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [before_raw_succ, before_succ]

theorem before_return_tag (__k : Nat) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_before ds a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_before __v ∧ __kayo_fn_before_fuel __k ds a b = .ok __v := by
  rw [before_dispatch] at __h
  cases __r : __kayo_fn_before_fuel __k ds a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem before_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) :
    KayoProg.eval (__kayo_req_before (ε := ε) ds a b) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_before_fuel __k ds a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, before_dispatch]
  cases __kayo_fn_before_fuel __k ds a b <;> rfl

theorem before_request_run (__k : Nat) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) :
    KayoProg.run (__kayo_req_before (ε := Empty) ds a b) (runFuel kayo_lex_before_step __k) = __kayo_fn_before_fuel __k ds a b := by
  unfold KayoProg.run
  rw [before_request_eval]
  cases __kayo_fn_before_fuel __k ds a b <;> rfl


theorem insert_entry_zero (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    __kayo_fn_insert_entry_fuel 0 ds p xs = .timeout := rfl

theorem insert_entry_raw_succ (__k : Nat) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    runFuel kayo_lex_before_step (__k + 1) (.call_insert_entry ds p xs) =
      tagOutcome kayo_lex_beforeOut.ret_insert_entry (KayoProg.run (__kayo_body_insert_entry ds p xs) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_insert_entry ds p xs) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_insert_entry

theorem insert_entry_succ (__k : Nat) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    __kayo_fn_insert_entry_fuel (__k + 1) ds p xs = KayoProg.run (__kayo_body_insert_entry ds p xs) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_insert_entry_fuel
  rw [insert_entry_raw_succ]
  cases KayoProg.run (__kayo_body_insert_entry ds p xs) (runFuel kayo_lex_before_step __k) <;> rfl

theorem insert_entry_dispatch (__k : Nat) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    runFuel kayo_lex_before_step __k (.call_insert_entry ds p xs) = tagOutcome kayo_lex_beforeOut.ret_insert_entry (__kayo_fn_insert_entry_fuel __k ds p xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [insert_entry_raw_succ, insert_entry_succ]

theorem insert_entry_return_tag (__k : Nat) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_insert_entry ds p xs) = .ok __out) :
    ∃ __v : (List (CoreVal × CoreVal)), __out = .ret_insert_entry __v ∧ __kayo_fn_insert_entry_fuel __k ds p xs = .ok __v := by
  rw [insert_entry_dispatch] at __h
  cases __r : __kayo_fn_insert_entry_fuel __k ds p xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem insert_entry_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    KayoProg.eval (__kayo_req_insert_entry (ε := ε) ds p xs) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_insert_entry_fuel __k ds p xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_insert_entry KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, insert_entry_dispatch]
  cases __kayo_fn_insert_entry_fuel __k ds p xs <;> rfl

theorem insert_entry_request_run (__k : Nat) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    KayoProg.run (__kayo_req_insert_entry (ε := Empty) ds p xs) (runFuel kayo_lex_before_step __k) = __kayo_fn_insert_entry_fuel __k ds p xs := by
  unfold KayoProg.run
  rw [insert_entry_request_eval]
  cases __kayo_fn_insert_entry_fuel __k ds p xs <;> rfl


theorem ordered_zero (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_ordered_fuel 0 ds m = .timeout := rfl

theorem ordered_raw_succ (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step (__k + 1) (.call_ordered ds m) =
      tagOutcome kayo_lex_beforeOut.ret_ordered (KayoProg.run (__kayo_body_ordered ds m) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ordered ds m) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_ordered

theorem ordered_succ (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_ordered_fuel (__k + 1) ds m = KayoProg.run (__kayo_body_ordered ds m) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_ordered_fuel
  rw [ordered_raw_succ]
  cases KayoProg.run (__kayo_body_ordered ds m) (runFuel kayo_lex_before_step __k) <;> rfl

theorem ordered_dispatch (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step __k (.call_ordered ds m) = tagOutcome kayo_lex_beforeOut.ret_ordered (__kayo_fn_ordered_fuel __k ds m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ordered_raw_succ, ordered_succ]

theorem ordered_return_tag (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_ordered ds m) = .ok __out) :
    ∃ __v : (List (CoreVal × CoreVal)), __out = .ret_ordered __v ∧ __kayo_fn_ordered_fuel __k ds m = .ok __v := by
  rw [ordered_dispatch] at __h
  cases __r : __kayo_fn_ordered_fuel __k ds m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ordered_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.eval (__kayo_req_ordered (ε := ε) ds m) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_ordered_fuel __k ds m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ordered KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ordered_dispatch]
  cases __kayo_fn_ordered_fuel __k ds m <;> rfl

theorem ordered_request_run (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.run (__kayo_req_ordered (ε := Empty) ds m) (runFuel kayo_lex_before_step __k) = __kayo_fn_ordered_fuel __k ds m := by
  unfold KayoProg.run
  rw [ordered_request_eval]
  cases __kayo_fn_ordered_fuel __k ds m <;> rfl


theorem entry_pairs_zero (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_entry_pairs_fuel 0 ds m = .timeout := rfl

theorem entry_pairs_raw_succ (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step (__k + 1) (.call_entry_pairs ds m) =
      tagOutcome kayo_lex_beforeOut.ret_entry_pairs (KayoProg.run (__kayo_body_entry_pairs ds m) (runFuel kayo_lex_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_entry_pairs ds m) (runFuel kayo_lex_before_step __k) kayo_lex_beforeOut.ret_entry_pairs

theorem entry_pairs_succ (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    __kayo_fn_entry_pairs_fuel (__k + 1) ds m = KayoProg.run (__kayo_body_entry_pairs ds m) (runFuel kayo_lex_before_step __k) := by
  unfold __kayo_fn_entry_pairs_fuel
  rw [entry_pairs_raw_succ]
  cases KayoProg.run (__kayo_body_entry_pairs ds m) (runFuel kayo_lex_before_step __k) <;> rfl

theorem entry_pairs_dispatch (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    runFuel kayo_lex_before_step __k (.call_entry_pairs ds m) = tagOutcome kayo_lex_beforeOut.ret_entry_pairs (__kayo_fn_entry_pairs_fuel __k ds m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [entry_pairs_raw_succ, entry_pairs_succ]

theorem entry_pairs_return_tag (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) (__out : kayo_lex_beforeOut)
    (__h : runFuel kayo_lex_before_step __k (.call_entry_pairs ds m) = .ok __out) :
    ∃ __v : (List CoreVal), __out = .ret_entry_pairs __v ∧ __kayo_fn_entry_pairs_fuel __k ds m = .ok __v := by
  rw [entry_pairs_dispatch] at __h
  cases __r : __kayo_fn_entry_pairs_fuel __k ds m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem entry_pairs_request_eval {ε : Type} (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.eval (__kayo_req_entry_pairs (ε := ε) ds m) (runFuel kayo_lex_before_step __k) =
      match __kayo_fn_entry_pairs_fuel __k ds m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_entry_pairs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, entry_pairs_dispatch]
  cases __kayo_fn_entry_pairs_fuel __k ds m <;> rfl

theorem entry_pairs_request_run (__k : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    KayoProg.run (__kayo_req_entry_pairs (ε := Empty) ds m) (runFuel kayo_lex_before_step __k) = __kayo_fn_entry_pairs_fuel __k ds m := by
  unfold KayoProg.run
  rw [entry_pairs_request_eval]
  cases __kayo_fn_entry_pairs_fuel __k ds m <;> rfl


end KayoSpec.IrSpec
