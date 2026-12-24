module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem cn_args_apart_zero (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    __kayo_fn_cn_args_apart_fuel 0 th tight ls ts = .timeout := rfl

theorem cn_args_apart_raw_succ (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    runFuel kayo_cn_args_apart_step (__k + 1) (.call_cn_args_apart th tight ls ts) =
      tagOutcome kayo_cn_args_apartOut.ret_cn_args_apart (KayoProg.run (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k) kayo_cn_args_apartOut.ret_cn_args_apart

theorem cn_args_apart_succ (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    __kayo_fn_cn_args_apart_fuel (__k + 1) th tight ls ts = KayoProg.run (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k) := by
  unfold __kayo_fn_cn_args_apart_fuel
  rw [cn_args_apart_raw_succ]
  cases KayoProg.run (__kayo_body_cn_args_apart th tight ls ts) (runFuel kayo_cn_args_apart_step __k) <;> rfl

theorem cn_args_apart_dispatch (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    runFuel kayo_cn_args_apart_step __k (.call_cn_args_apart th tight ls ts) = tagOutcome kayo_cn_args_apartOut.ret_cn_args_apart (__kayo_fn_cn_args_apart_fuel __k th tight ls ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_args_apart_raw_succ, cn_args_apart_succ]

theorem cn_args_apart_return_tag (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) (__out : kayo_cn_args_apartOut)
    (__h : runFuel kayo_cn_args_apart_step __k (.call_cn_args_apart th tight ls ts) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_cn_args_apart __v ∧ __kayo_fn_cn_args_apart_fuel __k th tight ls ts = .ok __v := by
  rw [cn_args_apart_dispatch] at __h
  cases __r : __kayo_fn_cn_args_apart_fuel __k th tight ls ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_args_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_cn_args_apart (ε := ε) th tight ls ts) (runFuel kayo_cn_args_apart_step __k) =
      match __kayo_fn_cn_args_apart_fuel __k th tight ls ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_args_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_args_apart_dispatch]
  cases __kayo_fn_cn_args_apart_fuel __k th tight ls ts <;> rfl

theorem cn_args_apart_request_run (__k : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    KayoProg.run (__kayo_req_cn_args_apart (ε := Empty) th tight ls ts) (runFuel kayo_cn_args_apart_step __k) = __kayo_fn_cn_args_apart_fuel __k th tight ls ts := by
  unfold KayoProg.run
  rw [cn_args_apart_request_eval]
  cases __kayo_fn_cn_args_apart_fuel __k th tight ls ts <;> rfl


theorem cn_lhs_apart_zero (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    __kayo_fn_cn_lhs_apart_fuel 0 th tight l t = .timeout := rfl

theorem cn_lhs_apart_raw_succ (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    runFuel kayo_cn_args_apart_step (__k + 1) (.call_cn_lhs_apart th tight l t) =
      tagOutcome kayo_cn_args_apartOut.ret_cn_lhs_apart (KayoProg.run (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k) kayo_cn_args_apartOut.ret_cn_lhs_apart

theorem cn_lhs_apart_succ (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    __kayo_fn_cn_lhs_apart_fuel (__k + 1) th tight l t = KayoProg.run (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k) := by
  unfold __kayo_fn_cn_lhs_apart_fuel
  rw [cn_lhs_apart_raw_succ]
  cases KayoProg.run (__kayo_body_cn_lhs_apart th tight l t) (runFuel kayo_cn_args_apart_step __k) <;> rfl

theorem cn_lhs_apart_dispatch (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    runFuel kayo_cn_args_apart_step __k (.call_cn_lhs_apart th tight l t) = tagOutcome kayo_cn_args_apartOut.ret_cn_lhs_apart (__kayo_fn_cn_lhs_apart_fuel __k th tight l t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_lhs_apart_raw_succ, cn_lhs_apart_succ]

theorem cn_lhs_apart_return_tag (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) (__out : kayo_cn_args_apartOut)
    (__h : runFuel kayo_cn_args_apart_step __k (.call_cn_lhs_apart th tight l t) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_cn_lhs_apart __v ∧ __kayo_fn_cn_lhs_apart_fuel __k th tight l t = .ok __v := by
  rw [cn_lhs_apart_dispatch] at __h
  cases __r : __kayo_fn_cn_lhs_apart_fuel __k th tight l t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_lhs_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_cn_lhs_apart (ε := ε) th tight l t) (runFuel kayo_cn_args_apart_step __k) =
      match __kayo_fn_cn_lhs_apart_fuel __k th tight l t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_lhs_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_lhs_apart_dispatch]
  cases __kayo_fn_cn_lhs_apart_fuel __k th tight l t <;> rfl

theorem cn_lhs_apart_request_run (__k : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_cn_lhs_apart (ε := Empty) th tight l t) (runFuel kayo_cn_args_apart_step __k) = __kayo_fn_cn_lhs_apart_fuel __k th tight l t := by
  unfold KayoProg.run
  rw [cn_lhs_apart_request_eval]
  cases __kayo_fn_cn_lhs_apart_fuel __k th tight l t <;> rfl


end KayoSpec
