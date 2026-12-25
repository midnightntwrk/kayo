module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem gk_sep_from_zero (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) :
    __kayo_fn_gk_sep_from_fuel 0 cx st depth level seen = .timeout := rfl

theorem gk_sep_from_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) :
    runFuel kayo_gk_sep_from_step (__k + 1) (.call_gk_sep_from cx st depth level seen) =
      tagOutcome kayo_gk_sep_fromOut.ret_gk_sep_from (KayoProg.run (__kayo_body_gk_sep_from cx st depth level seen) (runFuel kayo_gk_sep_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_sep_from cx st depth level seen) (runFuel kayo_gk_sep_from_step __k) kayo_gk_sep_fromOut.ret_gk_sep_from

theorem gk_sep_from_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) :
    __kayo_fn_gk_sep_from_fuel (__k + 1) cx st depth level seen = KayoProg.run (__kayo_body_gk_sep_from cx st depth level seen) (runFuel kayo_gk_sep_from_step __k) := by
  unfold __kayo_fn_gk_sep_from_fuel
  rw [gk_sep_from_raw_succ]
  cases KayoProg.run (__kayo_body_gk_sep_from cx st depth level seen) (runFuel kayo_gk_sep_from_step __k) <;> rfl

theorem gk_sep_from_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) :
    runFuel kayo_gk_sep_from_step __k (.call_gk_sep_from cx st depth level seen) = tagOutcome kayo_gk_sep_fromOut.ret_gk_sep_from (__kayo_fn_gk_sep_from_fuel __k cx st depth level seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_sep_from_raw_succ, gk_sep_from_succ]

theorem gk_sep_from_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) (__out : kayo_gk_sep_fromOut)
    (__h : runFuel kayo_gk_sep_from_step __k (.call_gk_sep_from cx st depth level seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_sep_from __v ∧ __kayo_fn_gk_sep_from_fuel __k cx st depth level seen = .ok __v := by
  rw [gk_sep_from_dispatch] at __h
  cases __r : __kayo_fn_gk_sep_from_fuel __k cx st depth level seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_sep_from_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) :
    KayoProg.eval (__kayo_req_gk_sep_from (ε := ε) cx st depth level seen) (runFuel kayo_gk_sep_from_step __k) =
      match __kayo_fn_gk_sep_from_fuel __k cx st depth level seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_sep_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_sep_from_dispatch]
  cases __kayo_fn_gk_sep_from_fuel __k cx st depth level seen <;> rfl

theorem gk_sep_from_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) :
    KayoProg.run (__kayo_req_gk_sep_from (ε := Empty) cx st depth level seen) (runFuel kayo_gk_sep_from_step __k) = __kayo_fn_gk_sep_from_fuel __k cx st depth level seen := by
  unfold KayoProg.run
  rw [gk_sep_from_request_eval]
  cases __kayo_fn_gk_sep_from_fuel __k cx st depth level seen <;> rfl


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
