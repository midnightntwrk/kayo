module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_merge_zero (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_gk_merge_fuel 0 cx st fuel a b = .timeout := rfl

theorem gk_merge_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_gk_merge_step (__k + 1) (.call_gk_merge cx st fuel a b) =
      tagOutcome kayo_gk_mergeOut.ret_gk_merge (KayoProg.run (__kayo_body_gk_merge cx st fuel a b) (runFuel kayo_gk_merge_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_merge cx st fuel a b) (runFuel kayo_gk_merge_step __k) kayo_gk_mergeOut.ret_gk_merge

theorem gk_merge_succ (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_gk_merge_fuel (__k + 1) cx st fuel a b = KayoProg.run (__kayo_body_gk_merge cx st fuel a b) (runFuel kayo_gk_merge_step __k) := by
  unfold __kayo_fn_gk_merge_fuel
  rw [gk_merge_raw_succ]
  cases KayoProg.run (__kayo_body_gk_merge cx st fuel a b) (runFuel kayo_gk_merge_step __k) <;> rfl

theorem gk_merge_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_gk_merge_step __k (.call_gk_merge cx st fuel a b) = tagOutcome kayo_gk_mergeOut.ret_gk_merge (__kayo_fn_gk_merge_fuel __k cx st fuel a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_merge_raw_succ, gk_merge_succ]

theorem gk_merge_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) (__out : kayo_gk_mergeOut)
    (__h : runFuel kayo_gk_merge_step __k (.call_gk_merge cx st fuel a b) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_merge __v ∧ __kayo_fn_gk_merge_fuel __k cx st fuel a b = .ok __v := by
  rw [gk_merge_dispatch] at __h
  cases __r : __kayo_fn_gk_merge_fuel __k cx st fuel a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_merge_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_gk_merge (ε := ε) cx st fuel a b) (runFuel kayo_gk_merge_step __k) =
      match __kayo_fn_gk_merge_fuel __k cx st fuel a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_merge KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_merge_dispatch]
  cases __kayo_fn_gk_merge_fuel __k cx st fuel a b <;> rfl

theorem gk_merge_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_gk_merge (ε := Empty) cx st fuel a b) (runFuel kayo_gk_merge_step __k) = __kayo_fn_gk_merge_fuel __k cx st fuel a b := by
  unfold KayoProg.run
  rw [gk_merge_request_eval]
  cases __kayo_fn_gk_merge_fuel __k cx st fuel a b <;> rfl


theorem gk_single_zero (cx : GkCx) (p : KorePattern) :
    __kayo_fn_gk_single_fuel 0 cx p = .timeout := rfl

theorem gk_single_raw_succ (__k : Nat) (cx : GkCx) (p : KorePattern) :
    runFuel kayo_gk_single_step (__k + 1) (.call_gk_single cx p) =
      tagOutcome kayo_gk_singleOut.ret_gk_single (KayoProg.run (__kayo_body_gk_single cx p) (runFuel kayo_gk_single_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_single cx p) (runFuel kayo_gk_single_step __k) kayo_gk_singleOut.ret_gk_single

theorem gk_single_succ (__k : Nat) (cx : GkCx) (p : KorePattern) :
    __kayo_fn_gk_single_fuel (__k + 1) cx p = KayoProg.run (__kayo_body_gk_single cx p) (runFuel kayo_gk_single_step __k) := by
  unfold __kayo_fn_gk_single_fuel
  rw [gk_single_raw_succ]
  cases KayoProg.run (__kayo_body_gk_single cx p) (runFuel kayo_gk_single_step __k) <;> rfl

theorem gk_single_dispatch (__k : Nat) (cx : GkCx) (p : KorePattern) :
    runFuel kayo_gk_single_step __k (.call_gk_single cx p) = tagOutcome kayo_gk_singleOut.ret_gk_single (__kayo_fn_gk_single_fuel __k cx p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_single_raw_succ, gk_single_succ]

theorem gk_single_return_tag (__k : Nat) (cx : GkCx) (p : KorePattern) (__out : kayo_gk_singleOut)
    (__h : runFuel kayo_gk_single_step __k (.call_gk_single cx p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_single __v ∧ __kayo_fn_gk_single_fuel __k cx p = .ok __v := by
  rw [gk_single_dispatch] at __h
  cases __r : __kayo_fn_gk_single_fuel __k cx p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_single_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_single (ε := ε) cx p) (runFuel kayo_gk_single_step __k) =
      match __kayo_fn_gk_single_fuel __k cx p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_single KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_single_dispatch]
  cases __kayo_fn_gk_single_fuel __k cx p <;> rfl

theorem gk_single_request_run (__k : Nat) (cx : GkCx) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_single (ε := Empty) cx p) (runFuel kayo_gk_single_step __k) = __kayo_fn_gk_single_fuel __k cx p := by
  unfold KayoProg.run
  rw [gk_single_request_eval]
  cases __kayo_fn_gk_single_fuel __k cx p <;> rfl


theorem gk_equated_in_zero (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_gk_equated_in_fuel 0 funcs acc p = .timeout := rfl

theorem gk_equated_in_raw_succ (__k : Nat) (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_gk_equated_in_step (__k + 1) (.call_gk_equated_in funcs acc p) =
      tagOutcome kayo_gk_equated_inOut.ret_gk_equated_in (KayoProg.run (__kayo_body_gk_equated_in funcs acc p) (runFuel kayo_gk_equated_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_equated_in funcs acc p) (runFuel kayo_gk_equated_in_step __k) kayo_gk_equated_inOut.ret_gk_equated_in

theorem gk_equated_in_succ (__k : Nat) (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_gk_equated_in_fuel (__k + 1) funcs acc p = KayoProg.run (__kayo_body_gk_equated_in funcs acc p) (runFuel kayo_gk_equated_in_step __k) := by
  unfold __kayo_fn_gk_equated_in_fuel
  rw [gk_equated_in_raw_succ]
  cases KayoProg.run (__kayo_body_gk_equated_in funcs acc p) (runFuel kayo_gk_equated_in_step __k) <;> rfl

theorem gk_equated_in_dispatch (__k : Nat) (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_gk_equated_in_step __k (.call_gk_equated_in funcs acc p) = tagOutcome kayo_gk_equated_inOut.ret_gk_equated_in (__kayo_fn_gk_equated_in_fuel __k funcs acc p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_equated_in_raw_succ, gk_equated_in_succ]

theorem gk_equated_in_return_tag (__k : Nat) (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) (__out : kayo_gk_equated_inOut)
    (__h : runFuel kayo_gk_equated_in_step __k (.call_gk_equated_in funcs acc p) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_gk_equated_in __v ∧ __kayo_fn_gk_equated_in_fuel __k funcs acc p = .ok __v := by
  rw [gk_equated_in_dispatch] at __h
  cases __r : __kayo_fn_gk_equated_in_fuel __k funcs acc p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_equated_in_request_eval {ε : Type} (__k : Nat) (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_equated_in (ε := ε) funcs acc p) (runFuel kayo_gk_equated_in_step __k) =
      match __kayo_fn_gk_equated_in_fuel __k funcs acc p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_equated_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_equated_in_dispatch]
  cases __kayo_fn_gk_equated_in_fuel __k funcs acc p <;> rfl

theorem gk_equated_in_request_run (__k : Nat) (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_equated_in (ε := Empty) funcs acc p) (runFuel kayo_gk_equated_in_step __k) = __kayo_fn_gk_equated_in_fuel __k funcs acc p := by
  unfold KayoProg.run
  rw [gk_equated_in_request_eval]
  cases __kayo_fn_gk_equated_in_fuel __k funcs acc p <;> rfl


theorem gk_all_below_zero (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) :
    __kayo_fn_gk_all_below_fuel 0 th a b = .timeout := rfl

theorem gk_all_below_raw_succ (__k : Nat) (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) :
    runFuel kayo_gk_all_below_step (__k + 1) (.call_gk_all_below th a b) =
      tagOutcome kayo_gk_all_belowOut.ret_gk_all_below (KayoProg.run (__kayo_body_gk_all_below th a b) (runFuel kayo_gk_all_below_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_all_below th a b) (runFuel kayo_gk_all_below_step __k) kayo_gk_all_belowOut.ret_gk_all_below

theorem gk_all_below_succ (__k : Nat) (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) :
    __kayo_fn_gk_all_below_fuel (__k + 1) th a b = KayoProg.run (__kayo_body_gk_all_below th a b) (runFuel kayo_gk_all_below_step __k) := by
  unfold __kayo_fn_gk_all_below_fuel
  rw [gk_all_below_raw_succ]
  cases KayoProg.run (__kayo_body_gk_all_below th a b) (runFuel kayo_gk_all_below_step __k) <;> rfl

theorem gk_all_below_dispatch (__k : Nat) (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) :
    runFuel kayo_gk_all_below_step __k (.call_gk_all_below th a b) = tagOutcome kayo_gk_all_belowOut.ret_gk_all_below (__kayo_fn_gk_all_below_fuel __k th a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_all_below_raw_succ, gk_all_below_succ]

theorem gk_all_below_return_tag (__k : Nat) (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) (__out : kayo_gk_all_belowOut)
    (__h : runFuel kayo_gk_all_below_step __k (.call_gk_all_below th a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_all_below __v ∧ __kayo_fn_gk_all_below_fuel __k th a b = .ok __v := by
  rw [gk_all_below_dispatch] at __h
  cases __r : __kayo_fn_gk_all_below_fuel __k th a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_all_below_request_eval {ε : Type} (__k : Nat) (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) :
    KayoProg.eval (__kayo_req_gk_all_below (ε := ε) th a b) (runFuel kayo_gk_all_below_step __k) =
      match __kayo_fn_gk_all_below_fuel __k th a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_all_below KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_all_below_dispatch]
  cases __kayo_fn_gk_all_below_fuel __k th a b <;> rfl

theorem gk_all_below_request_run (__k : Nat) (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) :
    KayoProg.run (__kayo_req_gk_all_below (ε := Empty) th a b) (runFuel kayo_gk_all_below_step __k) = __kayo_fn_gk_all_below_fuel __k th a b := by
  unfold KayoProg.run
  rw [gk_all_below_request_eval]
  cases __kayo_fn_gk_all_below_fuel __k th a b <;> rfl


theorem gk_match_args_zero (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_gk_match_args_fuel 0 cx st fuel xs ys = .timeout := rfl

theorem gk_match_args_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_gk_match_args_step (__k + 1) (.call_gk_match_args cx st fuel xs ys) =
      tagOutcome kayo_gk_match_argsOut.ret_gk_match_args (KayoProg.run (__kayo_body_gk_match_args cx st fuel xs ys) (runFuel kayo_gk_match_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_match_args cx st fuel xs ys) (runFuel kayo_gk_match_args_step __k) kayo_gk_match_argsOut.ret_gk_match_args

theorem gk_match_args_succ (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_gk_match_args_fuel (__k + 1) cx st fuel xs ys = KayoProg.run (__kayo_body_gk_match_args cx st fuel xs ys) (runFuel kayo_gk_match_args_step __k) := by
  unfold __kayo_fn_gk_match_args_fuel
  rw [gk_match_args_raw_succ]
  cases KayoProg.run (__kayo_body_gk_match_args cx st fuel xs ys) (runFuel kayo_gk_match_args_step __k) <;> rfl

theorem gk_match_args_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_gk_match_args_step __k (.call_gk_match_args cx st fuel xs ys) = tagOutcome kayo_gk_match_argsOut.ret_gk_match_args (__kayo_fn_gk_match_args_fuel __k cx st fuel xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_match_args_raw_succ, gk_match_args_succ]

theorem gk_match_args_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_gk_match_argsOut)
    (__h : runFuel kayo_gk_match_args_step __k (.call_gk_match_args cx st fuel xs ys) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_match_args __v ∧ __kayo_fn_gk_match_args_fuel __k cx st fuel xs ys = .ok __v := by
  rw [gk_match_args_dispatch] at __h
  cases __r : __kayo_fn_gk_match_args_fuel __k cx st fuel xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_match_args_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_gk_match_args (ε := ε) cx st fuel xs ys) (runFuel kayo_gk_match_args_step __k) =
      match __kayo_fn_gk_match_args_fuel __k cx st fuel xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_match_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_match_args_dispatch]
  cases __kayo_fn_gk_match_args_fuel __k cx st fuel xs ys <;> rfl

theorem gk_match_args_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_gk_match_args (ε := Empty) cx st fuel xs ys) (runFuel kayo_gk_match_args_step __k) = __kayo_fn_gk_match_args_fuel __k cx st fuel xs ys := by
  unfold KayoProg.run
  rw [gk_match_args_request_eval]
  cases __kayo_fn_gk_match_args_fuel __k cx st fuel xs ys <;> rfl


end KayoSpec
