module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem flatten_and_zero (p : KorePattern) :
    __kayo_fn_flatten_and_fuel 0 p = .timeout := rfl

theorem flatten_and_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_flatten_and_step (__k + 1) (.call_flatten_and p) =
      tagOutcome kayo_flatten_andOut.ret_flatten_and (KayoProg.run (__kayo_body_flatten_and p) (runFuel kayo_flatten_and_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_flatten_and p) (runFuel kayo_flatten_and_step __k) kayo_flatten_andOut.ret_flatten_and

theorem flatten_and_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_flatten_and_fuel (__k + 1) p = KayoProg.run (__kayo_body_flatten_and p) (runFuel kayo_flatten_and_step __k) := by
  unfold __kayo_fn_flatten_and_fuel
  rw [flatten_and_raw_succ]
  cases KayoProg.run (__kayo_body_flatten_and p) (runFuel kayo_flatten_and_step __k) <;> rfl

theorem flatten_and_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_flatten_and_step __k (.call_flatten_and p) = tagOutcome kayo_flatten_andOut.ret_flatten_and (__kayo_fn_flatten_and_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [flatten_and_raw_succ, flatten_and_succ]

theorem flatten_and_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_flatten_andOut)
    (__h : runFuel kayo_flatten_and_step __k (.call_flatten_and p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_flatten_and __v ∧ __kayo_fn_flatten_and_fuel __k p = .ok __v := by
  rw [flatten_and_dispatch] at __h
  cases __r : __kayo_fn_flatten_and_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem flatten_and_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_flatten_and (ε := ε) p) (runFuel kayo_flatten_and_step __k) =
      match __kayo_fn_flatten_and_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_flatten_and KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, flatten_and_dispatch]
  cases __kayo_fn_flatten_and_fuel __k p <;> rfl

theorem flatten_and_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_flatten_and (ε := Empty) p) (runFuel kayo_flatten_and_step __k) = __kayo_fn_flatten_and_fuel __k p := by
  unfold KayoProg.run
  rw [flatten_and_request_eval]
  cases __kayo_fn_flatten_and_fuel __k p <;> rfl


theorem plain_zero (p : KorePattern) :
    __kayo_fn_plain_fuel 0 p = .timeout := rfl

theorem plain_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_plain_step (__k + 1) (.call_plain p) =
      tagOutcome kayo_plainOut.ret_plain (KayoProg.run (__kayo_body_plain p) (runFuel kayo_plain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_plain p) (runFuel kayo_plain_step __k) kayo_plainOut.ret_plain

theorem plain_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_plain_fuel (__k + 1) p = KayoProg.run (__kayo_body_plain p) (runFuel kayo_plain_step __k) := by
  unfold __kayo_fn_plain_fuel
  rw [plain_raw_succ]
  cases KayoProg.run (__kayo_body_plain p) (runFuel kayo_plain_step __k) <;> rfl

theorem plain_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_plain_step __k (.call_plain p) = tagOutcome kayo_plainOut.ret_plain (__kayo_fn_plain_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [plain_raw_succ, plain_succ]

theorem plain_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_plainOut)
    (__h : runFuel kayo_plain_step __k (.call_plain p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_plain __v ∧ __kayo_fn_plain_fuel __k p = .ok __v := by
  rw [plain_dispatch] at __h
  cases __r : __kayo_fn_plain_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem plain_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_plain (ε := ε) p) (runFuel kayo_plain_step __k) =
      match __kayo_fn_plain_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_plain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, plain_dispatch]
  cases __kayo_fn_plain_fuel __k p <;> rfl

theorem plain_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_plain (ε := Empty) p) (runFuel kayo_plain_step __k) = __kayo_fn_plain_fuel __k p := by
  unfold KayoProg.run
  rw [plain_request_eval]
  cases __kayo_fn_plain_fuel __k p <;> rfl


theorem plain_all_zero (ps : (List KorePattern)) :
    __kayo_fn_plain_all_fuel 0 ps = .timeout := rfl

theorem plain_all_raw_succ (__k : Nat) (ps : (List KorePattern)) :
    runFuel kayo_plain_step (__k + 1) (.call_plain_all ps) =
      tagOutcome kayo_plainOut.ret_plain_all (KayoProg.run (__kayo_body_plain_all ps) (runFuel kayo_plain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_plain_all ps) (runFuel kayo_plain_step __k) kayo_plainOut.ret_plain_all

theorem plain_all_succ (__k : Nat) (ps : (List KorePattern)) :
    __kayo_fn_plain_all_fuel (__k + 1) ps = KayoProg.run (__kayo_body_plain_all ps) (runFuel kayo_plain_step __k) := by
  unfold __kayo_fn_plain_all_fuel
  rw [plain_all_raw_succ]
  cases KayoProg.run (__kayo_body_plain_all ps) (runFuel kayo_plain_step __k) <;> rfl

theorem plain_all_dispatch (__k : Nat) (ps : (List KorePattern)) :
    runFuel kayo_plain_step __k (.call_plain_all ps) = tagOutcome kayo_plainOut.ret_plain_all (__kayo_fn_plain_all_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [plain_all_raw_succ, plain_all_succ]

theorem plain_all_return_tag (__k : Nat) (ps : (List KorePattern)) (__out : kayo_plainOut)
    (__h : runFuel kayo_plain_step __k (.call_plain_all ps) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_plain_all __v ∧ __kayo_fn_plain_all_fuel __k ps = .ok __v := by
  rw [plain_all_dispatch] at __h
  cases __r : __kayo_fn_plain_all_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem plain_all_request_eval {ε : Type} (__k : Nat) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_plain_all (ε := ε) ps) (runFuel kayo_plain_step __k) =
      match __kayo_fn_plain_all_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_plain_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, plain_all_dispatch]
  cases __kayo_fn_plain_all_fuel __k ps <;> rfl

theorem plain_all_request_run (__k : Nat) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_plain_all (ε := Empty) ps) (runFuel kayo_plain_step __k) = __kayo_fn_plain_all_fuel __k ps := by
  unfold KayoProg.run
  rw [plain_all_request_eval]
  cases __kayo_fn_plain_all_fuel __k ps <;> rfl


theorem open_sort_zero (s : KoreSort) :
    __kayo_fn_open_sort_fuel 0 s = .timeout := rfl

theorem open_sort_raw_succ (__k : Nat) (s : KoreSort) :
    runFuel kayo_open_sort_step (__k + 1) (.call_open_sort s) =
      tagOutcome kayo_open_sortOut.ret_open_sort (KayoProg.run (__kayo_body_open_sort s) (runFuel kayo_open_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_sort s) (runFuel kayo_open_sort_step __k) kayo_open_sortOut.ret_open_sort

theorem open_sort_succ (__k : Nat) (s : KoreSort) :
    __kayo_fn_open_sort_fuel (__k + 1) s = KayoProg.run (__kayo_body_open_sort s) (runFuel kayo_open_sort_step __k) := by
  unfold __kayo_fn_open_sort_fuel
  rw [open_sort_raw_succ]
  cases KayoProg.run (__kayo_body_open_sort s) (runFuel kayo_open_sort_step __k) <;> rfl

theorem open_sort_dispatch (__k : Nat) (s : KoreSort) :
    runFuel kayo_open_sort_step __k (.call_open_sort s) = tagOutcome kayo_open_sortOut.ret_open_sort (__kayo_fn_open_sort_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_sort_raw_succ, open_sort_succ]

theorem open_sort_return_tag (__k : Nat) (s : KoreSort) (__out : kayo_open_sortOut)
    (__h : runFuel kayo_open_sort_step __k (.call_open_sort s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_open_sort __v ∧ __kayo_fn_open_sort_fuel __k s = .ok __v := by
  rw [open_sort_dispatch] at __h
  cases __r : __kayo_fn_open_sort_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_sort_request_eval {ε : Type} (__k : Nat) (s : KoreSort) :
    KayoProg.eval (__kayo_req_open_sort (ε := ε) s) (runFuel kayo_open_sort_step __k) =
      match __kayo_fn_open_sort_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_sort_dispatch]
  cases __kayo_fn_open_sort_fuel __k s <;> rfl

theorem open_sort_request_run (__k : Nat) (s : KoreSort) :
    KayoProg.run (__kayo_req_open_sort (ε := Empty) s) (runFuel kayo_open_sort_step __k) = __kayo_fn_open_sort_fuel __k s := by
  unfold KayoProg.run
  rw [open_sort_request_eval]
  cases __kayo_fn_open_sort_fuel __k s <;> rfl


theorem has_vars_zero (p : KorePattern) :
    __kayo_fn_has_vars_fuel 0 p = .timeout := rfl

theorem has_vars_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_vars_step (__k + 1) (.call_has_vars p) =
      tagOutcome kayo_has_varsOut.ret_has_vars (KayoProg.run (__kayo_body_has_vars p) (runFuel kayo_has_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_vars p) (runFuel kayo_has_vars_step __k) kayo_has_varsOut.ret_has_vars

theorem has_vars_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_has_vars_fuel (__k + 1) p = KayoProg.run (__kayo_body_has_vars p) (runFuel kayo_has_vars_step __k) := by
  unfold __kayo_fn_has_vars_fuel
  rw [has_vars_raw_succ]
  cases KayoProg.run (__kayo_body_has_vars p) (runFuel kayo_has_vars_step __k) <;> rfl

theorem has_vars_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_vars_step __k (.call_has_vars p) = tagOutcome kayo_has_varsOut.ret_has_vars (__kayo_fn_has_vars_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_vars_raw_succ, has_vars_succ]

theorem has_vars_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_has_varsOut)
    (__h : runFuel kayo_has_vars_step __k (.call_has_vars p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_vars __v ∧ __kayo_fn_has_vars_fuel __k p = .ok __v := by
  rw [has_vars_dispatch] at __h
  cases __r : __kayo_fn_has_vars_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_has_vars (ε := ε) p) (runFuel kayo_has_vars_step __k) =
      match __kayo_fn_has_vars_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_vars_dispatch]
  cases __kayo_fn_has_vars_fuel __k p <;> rfl

theorem has_vars_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_has_vars (ε := Empty) p) (runFuel kayo_has_vars_step __k) = __kayo_fn_has_vars_fuel __k p := by
  unfold KayoProg.run
  rw [has_vars_request_eval]
  cases __kayo_fn_has_vars_fuel __k p <;> rfl


end KayoSpec
