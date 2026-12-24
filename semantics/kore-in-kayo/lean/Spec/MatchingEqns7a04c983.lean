module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lowered_zero (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_lowered_fuel 0 th ps qs ts = .timeout := rfl

theorem lowered_raw_succ (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_lowered_step (__k + 1) (.call_lowered th ps qs ts) =
      tagOutcome kayo_loweredOut.ret_lowered (KayoProg.run (__kayo_body_lowered th ps qs ts) (runFuel kayo_lowered_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lowered th ps qs ts) (runFuel kayo_lowered_step __k) kayo_loweredOut.ret_lowered

theorem lowered_succ (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_lowered_fuel (__k + 1) th ps qs ts = KayoProg.run (__kayo_body_lowered th ps qs ts) (runFuel kayo_lowered_step __k) := by
  unfold __kayo_fn_lowered_fuel
  rw [lowered_raw_succ]
  cases KayoProg.run (__kayo_body_lowered th ps qs ts) (runFuel kayo_lowered_step __k) <;> rfl

theorem lowered_dispatch (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_lowered_step __k (.call_lowered th ps qs ts) = tagOutcome kayo_loweredOut.ret_lowered (__kayo_fn_lowered_fuel __k th ps qs ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lowered_raw_succ, lowered_succ]

theorem lowered_return_tag (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) (__out : kayo_loweredOut)
    (__h : runFuel kayo_lowered_step __k (.call_lowered th ps qs ts) = .ok __out) :
    ∃ __v : (Option (List KorePattern)), __out = .ret_lowered __v ∧ __kayo_fn_lowered_fuel __k th ps qs ts = .ok __v := by
  rw [lowered_dispatch] at __h
  cases __r : __kayo_fn_lowered_fuel __k th ps qs ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lowered_request_eval {ε : Type} (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_lowered (ε := ε) th ps qs ts) (runFuel kayo_lowered_step __k) =
      match __kayo_fn_lowered_fuel __k th ps qs ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lowered KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lowered_dispatch]
  cases __kayo_fn_lowered_fuel __k th ps qs ts <;> rfl

theorem lowered_request_run (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.run (__kayo_req_lowered (ε := Empty) th ps qs ts) (runFuel kayo_lowered_step __k) = __kayo_fn_lowered_fuel __k th ps qs ts := by
  unfold KayoProg.run
  rw [lowered_request_eval]
  cases __kayo_fn_lowered_fuel __k th ps qs ts <;> rfl


end KayoSpec
