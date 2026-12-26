module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem cn_one_value_zero (th : Theory) (t : KorePattern) :
    __kayo_fn_cn_one_value_fuel 0 th t = .timeout := rfl

theorem cn_one_value_raw_succ (__k : Nat) (th : Theory) (t : KorePattern) :
    runFuel kayo_cn_one_value_step (__k + 1) (.call_cn_one_value th t) =
      tagOutcome kayo_cn_one_valueOut.ret_cn_one_value (KayoProg.run (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k) kayo_cn_one_valueOut.ret_cn_one_value

theorem cn_one_value_succ (__k : Nat) (th : Theory) (t : KorePattern) :
    __kayo_fn_cn_one_value_fuel (__k + 1) th t = KayoProg.run (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k) := by
  unfold __kayo_fn_cn_one_value_fuel
  rw [cn_one_value_raw_succ]
  cases KayoProg.run (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k) <;> rfl

theorem cn_one_value_dispatch (__k : Nat) (th : Theory) (t : KorePattern) :
    runFuel kayo_cn_one_value_step __k (.call_cn_one_value th t) = tagOutcome kayo_cn_one_valueOut.ret_cn_one_value (__kayo_fn_cn_one_value_fuel __k th t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_one_value_raw_succ, cn_one_value_succ]

theorem cn_one_value_return_tag (__k : Nat) (th : Theory) (t : KorePattern) (__out : kayo_cn_one_valueOut)
    (__h : runFuel kayo_cn_one_value_step __k (.call_cn_one_value th t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cn_one_value __v ∧ __kayo_fn_cn_one_value_fuel __k th t = .ok __v := by
  rw [cn_one_value_dispatch] at __h
  cases __r : __kayo_fn_cn_one_value_fuel __k th t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_one_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (t : KorePattern) :
    KayoProg.eval (__kayo_req_cn_one_value (ε := ε) th t) (runFuel kayo_cn_one_value_step __k) =
      match __kayo_fn_cn_one_value_fuel __k th t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_one_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_one_value_dispatch]
  cases __kayo_fn_cn_one_value_fuel __k th t <;> rfl

theorem cn_one_value_request_run (__k : Nat) (th : Theory) (t : KorePattern) :
    KayoProg.run (__kayo_req_cn_one_value (ε := Empty) th t) (runFuel kayo_cn_one_value_step __k) = __kayo_fn_cn_one_value_fuel __k th t := by
  unfold KayoProg.run
  rw [cn_one_value_request_eval]
  cases __kayo_fn_cn_one_value_fuel __k th t <;> rfl


theorem cd_narrowed_zero (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) :
    __kayo_fn_cd_narrowed_fuel 0 th start target base cands = .timeout := rfl

theorem cd_narrowed_raw_succ (__k : Nat) (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) :
    runFuel kayo_cd_narrowed_step (__k + 1) (.call_cd_narrowed th start target base cands) =
      tagOutcome kayo_cd_narrowedOut.ret_cd_narrowed (KayoProg.run (__kayo_body_cd_narrowed th start target base cands) (runFuel kayo_cd_narrowed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cd_narrowed th start target base cands) (runFuel kayo_cd_narrowed_step __k) kayo_cd_narrowedOut.ret_cd_narrowed

theorem cd_narrowed_succ (__k : Nat) (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) :
    __kayo_fn_cd_narrowed_fuel (__k + 1) th start target base cands = KayoProg.run (__kayo_body_cd_narrowed th start target base cands) (runFuel kayo_cd_narrowed_step __k) := by
  unfold __kayo_fn_cd_narrowed_fuel
  rw [cd_narrowed_raw_succ]
  cases KayoProg.run (__kayo_body_cd_narrowed th start target base cands) (runFuel kayo_cd_narrowed_step __k) <;> rfl

theorem cd_narrowed_dispatch (__k : Nat) (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) :
    runFuel kayo_cd_narrowed_step __k (.call_cd_narrowed th start target base cands) = tagOutcome kayo_cd_narrowedOut.ret_cd_narrowed (__kayo_fn_cd_narrowed_fuel __k th start target base cands) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cd_narrowed_raw_succ, cd_narrowed_succ]

theorem cd_narrowed_return_tag (__k : Nat) (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) (__out : kayo_cd_narrowedOut)
    (__h : runFuel kayo_cd_narrowed_step __k (.call_cd_narrowed th start target base cands) = .ok __out) :
    ∃ __v : (List (String × (String × String))), __out = .ret_cd_narrowed __v ∧ __kayo_fn_cd_narrowed_fuel __k th start target base cands = .ok __v := by
  rw [cd_narrowed_dispatch] at __h
  cases __r : __kayo_fn_cd_narrowed_fuel __k th start target base cands <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cd_narrowed_request_eval {ε : Type} (__k : Nat) (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) :
    KayoProg.eval (__kayo_req_cd_narrowed (ε := ε) th start target base cands) (runFuel kayo_cd_narrowed_step __k) =
      match __kayo_fn_cd_narrowed_fuel __k th start target base cands with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cd_narrowed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cd_narrowed_dispatch]
  cases __kayo_fn_cd_narrowed_fuel __k th start target base cands <;> rfl

theorem cd_narrowed_request_run (__k : Nat) (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) :
    KayoProg.run (__kayo_req_cd_narrowed (ε := Empty) th start target base cands) (runFuel kayo_cd_narrowed_step __k) = __kayo_fn_cd_narrowed_fuel __k th start target base cands := by
  unfold KayoProg.run
  rw [cd_narrowed_request_eval]
  cases __kayo_fn_cd_narrowed_fuel __k th start target base cands <;> rfl


theorem cd_names_literal_zero (codes : (List Int)) (p : KorePattern) :
    __kayo_fn_cd_names_literal_fuel 0 codes p = .timeout := rfl

theorem cd_names_literal_raw_succ (__k : Nat) (codes : (List Int)) (p : KorePattern) :
    runFuel kayo_cd_names_literal_step (__k + 1) (.call_cd_names_literal codes p) =
      tagOutcome kayo_cd_names_literalOut.ret_cd_names_literal (KayoProg.run (__kayo_body_cd_names_literal codes p) (runFuel kayo_cd_names_literal_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cd_names_literal codes p) (runFuel kayo_cd_names_literal_step __k) kayo_cd_names_literalOut.ret_cd_names_literal

theorem cd_names_literal_succ (__k : Nat) (codes : (List Int)) (p : KorePattern) :
    __kayo_fn_cd_names_literal_fuel (__k + 1) codes p = KayoProg.run (__kayo_body_cd_names_literal codes p) (runFuel kayo_cd_names_literal_step __k) := by
  unfold __kayo_fn_cd_names_literal_fuel
  rw [cd_names_literal_raw_succ]
  cases KayoProg.run (__kayo_body_cd_names_literal codes p) (runFuel kayo_cd_names_literal_step __k) <;> rfl

theorem cd_names_literal_dispatch (__k : Nat) (codes : (List Int)) (p : KorePattern) :
    runFuel kayo_cd_names_literal_step __k (.call_cd_names_literal codes p) = tagOutcome kayo_cd_names_literalOut.ret_cd_names_literal (__kayo_fn_cd_names_literal_fuel __k codes p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cd_names_literal_raw_succ, cd_names_literal_succ]

theorem cd_names_literal_return_tag (__k : Nat) (codes : (List Int)) (p : KorePattern) (__out : kayo_cd_names_literalOut)
    (__h : runFuel kayo_cd_names_literal_step __k (.call_cd_names_literal codes p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cd_names_literal __v ∧ __kayo_fn_cd_names_literal_fuel __k codes p = .ok __v := by
  rw [cd_names_literal_dispatch] at __h
  cases __r : __kayo_fn_cd_names_literal_fuel __k codes p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cd_names_literal_request_eval {ε : Type} (__k : Nat) (codes : (List Int)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cd_names_literal (ε := ε) codes p) (runFuel kayo_cd_names_literal_step __k) =
      match __kayo_fn_cd_names_literal_fuel __k codes p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cd_names_literal KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cd_names_literal_dispatch]
  cases __kayo_fn_cd_names_literal_fuel __k codes p <;> rfl

theorem cd_names_literal_request_run (__k : Nat) (codes : (List Int)) (p : KorePattern) :
    KayoProg.run (__kayo_req_cd_names_literal (ε := Empty) codes p) (runFuel kayo_cd_names_literal_step __k) = __kayo_fn_cd_names_literal_fuel __k codes p := by
  unfold KayoProg.run
  rw [cd_names_literal_request_eval]
  cases __kayo_fn_cd_names_literal_fuel __k codes p <;> rfl


theorem cn_canon_lit_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_canon_lit_fuel 0 th p = .timeout := rfl

theorem cn_canon_lit_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_canon_lit_step (__k + 1) (.call_cn_canon_lit th p) =
      tagOutcome kayo_cn_canon_litOut.ret_cn_canon_lit (KayoProg.run (__kayo_body_cn_canon_lit th p) (runFuel kayo_cn_canon_lit_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_canon_lit th p) (runFuel kayo_cn_canon_lit_step __k) kayo_cn_canon_litOut.ret_cn_canon_lit

theorem cn_canon_lit_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_canon_lit_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cn_canon_lit th p) (runFuel kayo_cn_canon_lit_step __k) := by
  unfold __kayo_fn_cn_canon_lit_fuel
  rw [cn_canon_lit_raw_succ]
  cases KayoProg.run (__kayo_body_cn_canon_lit th p) (runFuel kayo_cn_canon_lit_step __k) <;> rfl

theorem cn_canon_lit_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_canon_lit_step __k (.call_cn_canon_lit th p) = tagOutcome kayo_cn_canon_litOut.ret_cn_canon_lit (__kayo_fn_cn_canon_lit_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_canon_lit_raw_succ, cn_canon_lit_succ]

theorem cn_canon_lit_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cn_canon_litOut)
    (__h : runFuel kayo_cn_canon_lit_step __k (.call_cn_canon_lit th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_cn_canon_lit __v ∧ __kayo_fn_cn_canon_lit_fuel __k th p = .ok __v := by
  rw [cn_canon_lit_dispatch] at __h
  cases __r : __kayo_fn_cn_canon_lit_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_canon_lit_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cn_canon_lit (ε := ε) th p) (runFuel kayo_cn_canon_lit_step __k) =
      match __kayo_fn_cn_canon_lit_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_canon_lit KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_canon_lit_dispatch]
  cases __kayo_fn_cn_canon_lit_fuel __k th p <;> rfl

theorem cn_canon_lit_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cn_canon_lit (ε := Empty) th p) (runFuel kayo_cn_canon_lit_step __k) = __kayo_fn_cn_canon_lit_fuel __k th p := by
  unfold KayoProg.run
  rw [cn_canon_lit_request_eval]
  cases __kayo_fn_cn_canon_lit_fuel __k th p <;> rfl


theorem count_masks_zero (th : Theory) (p : KorePattern) (acc : (List Int)) :
    __kayo_fn_count_masks_fuel 0 th p acc = .timeout := rfl

theorem count_masks_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    runFuel kayo_count_masks_step (__k + 1) (.call_count_masks th p acc) =
      tagOutcome kayo_count_masksOut.ret_count_masks (KayoProg.run (__kayo_body_count_masks th p acc) (runFuel kayo_count_masks_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_count_masks th p acc) (runFuel kayo_count_masks_step __k) kayo_count_masksOut.ret_count_masks

theorem count_masks_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    __kayo_fn_count_masks_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_count_masks th p acc) (runFuel kayo_count_masks_step __k) := by
  unfold __kayo_fn_count_masks_fuel
  rw [count_masks_raw_succ]
  cases KayoProg.run (__kayo_body_count_masks th p acc) (runFuel kayo_count_masks_step __k) <;> rfl

theorem count_masks_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    runFuel kayo_count_masks_step __k (.call_count_masks th p acc) = tagOutcome kayo_count_masksOut.ret_count_masks (__kayo_fn_count_masks_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [count_masks_raw_succ, count_masks_succ]

theorem count_masks_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) (__out : kayo_count_masksOut)
    (__h : runFuel kayo_count_masks_step __k (.call_count_masks th p acc) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_count_masks __v ∧ __kayo_fn_count_masks_fuel __k th p acc = .ok __v := by
  rw [count_masks_dispatch] at __h
  cases __r : __kayo_fn_count_masks_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem count_masks_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_count_masks (ε := ε) th p acc) (runFuel kayo_count_masks_step __k) =
      match __kayo_fn_count_masks_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_count_masks KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, count_masks_dispatch]
  cases __kayo_fn_count_masks_fuel __k th p acc <;> rfl

theorem count_masks_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) :
    KayoProg.run (__kayo_req_count_masks (ε := Empty) th p acc) (runFuel kayo_count_masks_step __k) = __kayo_fn_count_masks_fuel __k th p acc := by
  unfold KayoProg.run
  rw [count_masks_request_eval]
  cases __kayo_fn_count_masks_fuel __k th p acc <;> rfl


end KayoSpec
