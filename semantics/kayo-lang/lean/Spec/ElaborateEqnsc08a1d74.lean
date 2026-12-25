module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem resolve_in_zero (t : KType) (solved : (KayoMap String KType)) :
    __kayo_fn_resolve_in_fuel 0 t solved = .timeout := rfl

theorem resolve_in_raw_succ (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    runFuel kayo_resolve_in_step (__k + 1) (.call_resolve_in t solved) =
      tagOutcome kayo_resolve_inOut.ret_resolve_in (KayoProg.run (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k) kayo_resolve_inOut.ret_resolve_in

theorem resolve_in_succ (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    __kayo_fn_resolve_in_fuel (__k + 1) t solved = KayoProg.run (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k) := by
  unfold __kayo_fn_resolve_in_fuel
  rw [resolve_in_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k) <;> rfl

theorem resolve_in_dispatch (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    runFuel kayo_resolve_in_step __k (.call_resolve_in t solved) = tagOutcome kayo_resolve_inOut.ret_resolve_in (__kayo_fn_resolve_in_fuel __k t solved) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_in_raw_succ, resolve_in_succ]

theorem resolve_in_return_tag (__k : Nat) (t : KType) (solved : (KayoMap String KType)) (__out : kayo_resolve_inOut)
    (__h : runFuel kayo_resolve_in_step __k (.call_resolve_in t solved) = .ok __out) :
    ∃ __v : KType, __out = .ret_resolve_in __v ∧ __kayo_fn_resolve_in_fuel __k t solved = .ok __v := by
  rw [resolve_in_dispatch] at __h
  cases __r : __kayo_fn_resolve_in_fuel __k t solved <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_in_request_eval {ε : Type} (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_resolve_in (ε := ε) t solved) (runFuel kayo_resolve_in_step __k) =
      match __kayo_fn_resolve_in_fuel __k t solved with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_in_dispatch]
  cases __kayo_fn_resolve_in_fuel __k t solved <;> rfl

theorem resolve_in_request_run (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_resolve_in (ε := Empty) t solved) (runFuel kayo_resolve_in_step __k) = __kayo_fn_resolve_in_fuel __k t solved := by
  unfold KayoProg.run
  rw [resolve_in_request_eval]
  cases __kayo_fn_resolve_in_fuel __k t solved <;> rfl


theorem bounded_inits_zero (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    __kayo_fn_bounded_inits_fuel 0 ps ts s = .timeout := rfl

theorem bounded_inits_raw_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    runFuel kayo_bounded_inits_step (__k + 1) (.call_bounded_inits ps ts s) =
      tagOutcome kayo_bounded_initsOut.ret_bounded_inits (KayoProg.run (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k) kayo_bounded_initsOut.ret_bounded_inits

theorem bounded_inits_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    __kayo_fn_bounded_inits_fuel (__k + 1) ps ts s = KayoProg.run (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k) := by
  unfold __kayo_fn_bounded_inits_fuel
  rw [bounded_inits_raw_succ]
  cases KayoProg.run (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k) <;> rfl

theorem bounded_inits_dispatch (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    runFuel kayo_bounded_inits_step __k (.call_bounded_inits ps ts s) = tagOutcome kayo_bounded_initsOut.ret_bounded_inits (__kayo_fn_bounded_inits_fuel __k ps ts s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bounded_inits_raw_succ, bounded_inits_succ]

theorem bounded_inits_return_tag (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) (__out : kayo_bounded_initsOut)
    (__h : runFuel kayo_bounded_inits_step __k (.call_bounded_inits ps ts s) = .ok __out) :
    ∃ __v : (Except String Elab), __out = .ret_bounded_inits __v ∧ __kayo_fn_bounded_inits_fuel __k ps ts s = .ok __v := by
  rw [bounded_inits_dispatch] at __h
  cases __r : __kayo_fn_bounded_inits_fuel __k ps ts s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bounded_inits_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_bounded_inits (ε := ε) ps ts s) (runFuel kayo_bounded_inits_step __k) =
      match __kayo_fn_bounded_inits_fuel __k ps ts s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bounded_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bounded_inits_dispatch]
  cases __kayo_fn_bounded_inits_fuel __k ps ts s <;> rfl

theorem bounded_inits_request_run (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_bounded_inits (ε := Empty) ps ts s) (runFuel kayo_bounded_inits_step __k) = __kayo_fn_bounded_inits_fuel __k ps ts s := by
  unfold KayoProg.run
  rw [bounded_inits_request_eval]
  cases __kayo_fn_bounded_inits_fuel __k ps ts s <;> rfl


theorem declare_unsupported_zero (env : VerifyEnv) (es : (List KExpr)) :
    __kayo_fn_declare_unsupported_fuel 0 env es = .timeout := rfl

theorem declare_unsupported_raw_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    runFuel kayo_declare_unsupported_step (__k + 1) (.call_declare_unsupported env es) =
      tagOutcome kayo_declare_unsupportedOut.ret_declare_unsupported (KayoProg.run (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k) kayo_declare_unsupportedOut.ret_declare_unsupported

theorem declare_unsupported_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    __kayo_fn_declare_unsupported_fuel (__k + 1) env es = KayoProg.run (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k) := by
  unfold __kayo_fn_declare_unsupported_fuel
  rw [declare_unsupported_raw_succ]
  cases KayoProg.run (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k) <;> rfl

theorem declare_unsupported_dispatch (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    runFuel kayo_declare_unsupported_step __k (.call_declare_unsupported env es) = tagOutcome kayo_declare_unsupportedOut.ret_declare_unsupported (__kayo_fn_declare_unsupported_fuel __k env es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [declare_unsupported_raw_succ, declare_unsupported_succ]

theorem declare_unsupported_return_tag (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (__out : kayo_declare_unsupportedOut)
    (__h : runFuel kayo_declare_unsupported_step __k (.call_declare_unsupported env es) = .ok __out) :
    ∃ __v : VerifyEnv, __out = .ret_declare_unsupported __v ∧ __kayo_fn_declare_unsupported_fuel __k env es = .ok __v := by
  rw [declare_unsupported_dispatch] at __h
  cases __r : __kayo_fn_declare_unsupported_fuel __k env es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem declare_unsupported_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_declare_unsupported (ε := ε) env es) (runFuel kayo_declare_unsupported_step __k) =
      match __kayo_fn_declare_unsupported_fuel __k env es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_declare_unsupported KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, declare_unsupported_dispatch]
  cases __kayo_fn_declare_unsupported_fuel __k env es <;> rfl

theorem declare_unsupported_request_run (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_declare_unsupported (ε := Empty) env es) (runFuel kayo_declare_unsupported_step __k) = __kayo_fn_declare_unsupported_fuel __k env es := by
  unfold KayoProg.run
  rw [declare_unsupported_request_eval]
  cases __kayo_fn_declare_unsupported_fuel __k env es <;> rfl


end KayoSpec
