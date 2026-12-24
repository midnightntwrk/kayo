module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem mentions_open_zero (t : KType) :
    __kayo_fn_mentions_open_fuel 0 t = .timeout := rfl

theorem mentions_open_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_mentions_open_step (__k + 1) (.call_mentions_open t) =
      tagOutcome kayo_mentions_openOut.ret_mentions_open (KayoProg.run (__kayo_body_mentions_open t) (runFuel kayo_mentions_open_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mentions_open t) (runFuel kayo_mentions_open_step __k) kayo_mentions_openOut.ret_mentions_open

theorem mentions_open_succ (__k : Nat) (t : KType) :
    __kayo_fn_mentions_open_fuel (__k + 1) t = KayoProg.run (__kayo_body_mentions_open t) (runFuel kayo_mentions_open_step __k) := by
  unfold __kayo_fn_mentions_open_fuel
  rw [mentions_open_raw_succ]
  cases KayoProg.run (__kayo_body_mentions_open t) (runFuel kayo_mentions_open_step __k) <;> rfl

theorem mentions_open_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_mentions_open_step __k (.call_mentions_open t) = tagOutcome kayo_mentions_openOut.ret_mentions_open (__kayo_fn_mentions_open_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mentions_open_raw_succ, mentions_open_succ]

theorem mentions_open_return_tag (__k : Nat) (t : KType) (__out : kayo_mentions_openOut)
    (__h : runFuel kayo_mentions_open_step __k (.call_mentions_open t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_mentions_open __v ∧ __kayo_fn_mentions_open_fuel __k t = .ok __v := by
  rw [mentions_open_dispatch] at __h
  cases __r : __kayo_fn_mentions_open_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mentions_open_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_mentions_open (ε := ε) t) (runFuel kayo_mentions_open_step __k) =
      match __kayo_fn_mentions_open_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mentions_open KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mentions_open_dispatch]
  cases __kayo_fn_mentions_open_fuel __k t <;> rfl

theorem mentions_open_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_mentions_open (ε := Empty) t) (runFuel kayo_mentions_open_step __k) = __kayo_fn_mentions_open_fuel __k t := by
  unfold KayoProg.run
  rw [mentions_open_request_eval]
  cases __kayo_fn_mentions_open_fuel __k t <;> rfl


theorem merge_components_zero (a : KType) (b : KType) :
    __kayo_fn_merge_components_fuel 0 a b = .timeout := rfl

theorem merge_components_raw_succ (__k : Nat) (a : KType) (b : KType) :
    runFuel kayo_merge_components_step (__k + 1) (.call_merge_components a b) =
      tagOutcome kayo_merge_componentsOut.ret_merge_components (KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_components_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_merge_components a b) (runFuel kayo_merge_components_step __k) kayo_merge_componentsOut.ret_merge_components

theorem merge_components_succ (__k : Nat) (a : KType) (b : KType) :
    __kayo_fn_merge_components_fuel (__k + 1) a b = KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_components_step __k) := by
  unfold __kayo_fn_merge_components_fuel
  rw [merge_components_raw_succ]
  cases KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_components_step __k) <;> rfl

theorem merge_components_dispatch (__k : Nat) (a : KType) (b : KType) :
    runFuel kayo_merge_components_step __k (.call_merge_components a b) = tagOutcome kayo_merge_componentsOut.ret_merge_components (__kayo_fn_merge_components_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [merge_components_raw_succ, merge_components_succ]

theorem merge_components_return_tag (__k : Nat) (a : KType) (b : KType) (__out : kayo_merge_componentsOut)
    (__h : runFuel kayo_merge_components_step __k (.call_merge_components a b) = .ok __out) :
    ∃ __v : KType, __out = .ret_merge_components __v ∧ __kayo_fn_merge_components_fuel __k a b = .ok __v := by
  rw [merge_components_dispatch] at __h
  cases __r : __kayo_fn_merge_components_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem merge_components_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) :
    KayoProg.eval (__kayo_req_merge_components (ε := ε) a b) (runFuel kayo_merge_components_step __k) =
      match __kayo_fn_merge_components_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_merge_components KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, merge_components_dispatch]
  cases __kayo_fn_merge_components_fuel __k a b <;> rfl

theorem merge_components_request_run (__k : Nat) (a : KType) (b : KType) :
    KayoProg.run (__kayo_req_merge_components (ε := Empty) a b) (runFuel kayo_merge_components_step __k) = __kayo_fn_merge_components_fuel __k a b := by
  unfold KayoProg.run
  rw [merge_components_request_eval]
  cases __kayo_fn_merge_components_fuel __k a b <;> rfl


theorem merge_type_lists_zero (xs : KTypeList) (ys : KTypeList) :
    __kayo_fn_merge_type_lists_fuel 0 xs ys = .timeout := rfl

theorem merge_type_lists_raw_succ (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    runFuel kayo_merge_components_step (__k + 1) (.call_merge_type_lists xs ys) =
      tagOutcome kayo_merge_componentsOut.ret_merge_type_lists (KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_components_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_components_step __k) kayo_merge_componentsOut.ret_merge_type_lists

theorem merge_type_lists_succ (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    __kayo_fn_merge_type_lists_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_components_step __k) := by
  unfold __kayo_fn_merge_type_lists_fuel
  rw [merge_type_lists_raw_succ]
  cases KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_components_step __k) <;> rfl

theorem merge_type_lists_dispatch (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    runFuel kayo_merge_components_step __k (.call_merge_type_lists xs ys) = tagOutcome kayo_merge_componentsOut.ret_merge_type_lists (__kayo_fn_merge_type_lists_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [merge_type_lists_raw_succ, merge_type_lists_succ]

theorem merge_type_lists_return_tag (__k : Nat) (xs : KTypeList) (ys : KTypeList) (__out : kayo_merge_componentsOut)
    (__h : runFuel kayo_merge_components_step __k (.call_merge_type_lists xs ys) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_merge_type_lists __v ∧ __kayo_fn_merge_type_lists_fuel __k xs ys = .ok __v := by
  rw [merge_type_lists_dispatch] at __h
  cases __r : __kayo_fn_merge_type_lists_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem merge_type_lists_request_eval {ε : Type} (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    KayoProg.eval (__kayo_req_merge_type_lists (ε := ε) xs ys) (runFuel kayo_merge_components_step __k) =
      match __kayo_fn_merge_type_lists_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_merge_type_lists KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, merge_type_lists_dispatch]
  cases __kayo_fn_merge_type_lists_fuel __k xs ys <;> rfl

theorem merge_type_lists_request_run (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    KayoProg.run (__kayo_req_merge_type_lists (ε := Empty) xs ys) (runFuel kayo_merge_components_step __k) = __kayo_fn_merge_type_lists_fuel __k xs ys := by
  unfold KayoProg.run
  rw [merge_type_lists_request_eval]
  cases __kayo_fn_merge_type_lists_fuel __k xs ys <;> rfl


theorem v2_nat_negatives_zero (t : KType) :
    __kayo_fn_v2_nat_negatives_fuel 0 t = .timeout := rfl

theorem v2_nat_negatives_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_negatives_step (__k + 1) (.call_v2_nat_negatives t) =
      tagOutcome kayo_v2_nat_negativesOut.ret_v2_nat_negatives (KayoProg.run (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k) kayo_v2_nat_negativesOut.ret_v2_nat_negatives

theorem v2_nat_negatives_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_negatives_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k) := by
  unfold __kayo_fn_v2_nat_negatives_fuel
  rw [v2_nat_negatives_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k) <;> rfl

theorem v2_nat_negatives_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_negatives_step __k (.call_v2_nat_negatives t) = tagOutcome kayo_v2_nat_negativesOut.ret_v2_nat_negatives (__kayo_fn_v2_nat_negatives_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_negatives_raw_succ, v2_nat_negatives_succ]

theorem v2_nat_negatives_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_negativesOut)
    (__h : runFuel kayo_v2_nat_negatives_step __k (.call_v2_nat_negatives t) = .ok __out) :
    ∃ __v : (List NatForm), __out = .ret_v2_nat_negatives __v ∧ __kayo_fn_v2_nat_negatives_fuel __k t = .ok __v := by
  rw [v2_nat_negatives_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_negatives_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_negatives_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_negatives (ε := ε) t) (runFuel kayo_v2_nat_negatives_step __k) =
      match __kayo_fn_v2_nat_negatives_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_negatives KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_negatives_dispatch]
  cases __kayo_fn_v2_nat_negatives_fuel __k t <;> rfl

theorem v2_nat_negatives_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_negatives (ε := Empty) t) (runFuel kayo_v2_nat_negatives_step __k) = __kayo_fn_v2_nat_negatives_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_negatives_request_eval]
  cases __kayo_fn_v2_nat_negatives_fuel __k t <;> rfl


end KayoSpec
