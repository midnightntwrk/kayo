module
public import Spec.Overload
public import Spec.SignatureEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem raised_zero (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_raised_fuel 0 ps qs ts = .timeout := rfl

theorem raised_raw_succ (__k : Nat) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_raised_step (__k + 1) (.call_raised ps qs ts) =
      tagOutcome kayo_raisedOut.ret_raised (KayoProg.run (__kayo_body_raised ps qs ts) (runFuel kayo_raised_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_raised ps qs ts) (runFuel kayo_raised_step __k) kayo_raisedOut.ret_raised

theorem raised_succ (__k : Nat) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_raised_fuel (__k + 1) ps qs ts = KayoProg.run (__kayo_body_raised ps qs ts) (runFuel kayo_raised_step __k) := by
  unfold __kayo_fn_raised_fuel
  rw [raised_raw_succ]
  cases KayoProg.run (__kayo_body_raised ps qs ts) (runFuel kayo_raised_step __k) <;> rfl

theorem raised_dispatch (__k : Nat) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_raised_step __k (.call_raised ps qs ts) = tagOutcome kayo_raisedOut.ret_raised (__kayo_fn_raised_fuel __k ps qs ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [raised_raw_succ, raised_succ]

theorem raised_return_tag (__k : Nat) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) (__out : kayo_raisedOut)
    (__h : runFuel kayo_raised_step __k (.call_raised ps qs ts) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_raised __v ∧ __kayo_fn_raised_fuel __k ps qs ts = .ok __v := by
  rw [raised_dispatch] at __h
  cases __r : __kayo_fn_raised_fuel __k ps qs ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem raised_request_eval {ε : Type} (__k : Nat) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_raised (ε := ε) ps qs ts) (runFuel kayo_raised_step __k) =
      match __kayo_fn_raised_fuel __k ps qs ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_raised KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, raised_dispatch]
  cases __kayo_fn_raised_fuel __k ps qs ts <;> rfl

theorem raised_request_run (__k : Nat) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.run (__kayo_req_raised (ε := Empty) ps qs ts) (runFuel kayo_raised_step __k) = __kayo_fn_raised_fuel __k ps qs ts := by
  unfold KayoProg.run
  rw [raised_request_eval]
  cases __kayo_fn_raised_fuel __k ps qs ts <;> rfl


theorem lifted_args_zero (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) :
    __kayo_fn_lifted_args_fuel 0 xs ks ps qs = .timeout := rfl

theorem lifted_args_raw_succ (__k : Nat) (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) :
    runFuel kayo_lifted_args_step (__k + 1) (.call_lifted_args xs ks ps qs) =
      tagOutcome kayo_lifted_argsOut.ret_lifted_args (KayoProg.run (__kayo_body_lifted_args xs ks ps qs) (runFuel kayo_lifted_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lifted_args xs ks ps qs) (runFuel kayo_lifted_args_step __k) kayo_lifted_argsOut.ret_lifted_args

theorem lifted_args_succ (__k : Nat) (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) :
    __kayo_fn_lifted_args_fuel (__k + 1) xs ks ps qs = KayoProg.run (__kayo_body_lifted_args xs ks ps qs) (runFuel kayo_lifted_args_step __k) := by
  unfold __kayo_fn_lifted_args_fuel
  rw [lifted_args_raw_succ]
  cases KayoProg.run (__kayo_body_lifted_args xs ks ps qs) (runFuel kayo_lifted_args_step __k) <;> rfl

theorem lifted_args_dispatch (__k : Nat) (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) :
    runFuel kayo_lifted_args_step __k (.call_lifted_args xs ks ps qs) = tagOutcome kayo_lifted_argsOut.ret_lifted_args (__kayo_fn_lifted_args_fuel __k xs ks ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lifted_args_raw_succ, lifted_args_succ]

theorem lifted_args_return_tag (__k : Nat) (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) (__out : kayo_lifted_argsOut)
    (__h : runFuel kayo_lifted_args_step __k (.call_lifted_args xs ks ps qs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_lifted_args __v ∧ __kayo_fn_lifted_args_fuel __k xs ks ps qs = .ok __v := by
  rw [lifted_args_dispatch] at __h
  cases __r : __kayo_fn_lifted_args_fuel __k xs ks ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lifted_args_request_eval {ε : Type} (__k : Nat) (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) :
    KayoProg.eval (__kayo_req_lifted_args (ε := ε) xs ks ps qs) (runFuel kayo_lifted_args_step __k) =
      match __kayo_fn_lifted_args_fuel __k xs ks ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lifted_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lifted_args_dispatch]
  cases __kayo_fn_lifted_args_fuel __k xs ks ps qs <;> rfl

theorem lifted_args_request_run (__k : Nat) (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) :
    KayoProg.run (__kayo_req_lifted_args (ε := Empty) xs ks ps qs) (runFuel kayo_lifted_args_step __k) = __kayo_fn_lifted_args_fuel __k xs ks ps qs := by
  unfold KayoProg.run
  rw [lifted_args_request_eval]
  cases __kayo_fn_lifted_args_fuel __k xs ks ps qs <;> rfl


end KayoSpec
