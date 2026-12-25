module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem settle_attrs_zero (xs : (List KAttr)) (s : Elab) :
    __kayo_fn_settle_attrs_fuel 0 xs s = .timeout := rfl

theorem settle_attrs_raw_succ (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    runFuel kayo_settle_attrs_step (__k + 1) (.call_settle_attrs xs s) =
      tagOutcome kayo_settle_attrsOut.ret_settle_attrs (KayoProg.run (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k) kayo_settle_attrsOut.ret_settle_attrs

theorem settle_attrs_succ (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    __kayo_fn_settle_attrs_fuel (__k + 1) xs s = KayoProg.run (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k) := by
  unfold __kayo_fn_settle_attrs_fuel
  rw [settle_attrs_raw_succ]
  cases KayoProg.run (__kayo_body_settle_attrs xs s) (runFuel kayo_settle_attrs_step __k) <;> rfl

theorem settle_attrs_dispatch (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    runFuel kayo_settle_attrs_step __k (.call_settle_attrs xs s) = tagOutcome kayo_settle_attrsOut.ret_settle_attrs (__kayo_fn_settle_attrs_fuel __k xs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_attrs_raw_succ, settle_attrs_succ]

theorem settle_attrs_return_tag (__k : Nat) (xs : (List KAttr)) (s : Elab) (__out : kayo_settle_attrsOut)
    (__h : runFuel kayo_settle_attrs_step __k (.call_settle_attrs xs s) = .ok __out) :
    ∃ __v : (List KAttr), __out = .ret_settle_attrs __v ∧ __kayo_fn_settle_attrs_fuel __k xs s = .ok __v := by
  rw [settle_attrs_dispatch] at __h
  cases __r : __kayo_fn_settle_attrs_fuel __k xs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_attrs_request_eval {ε : Type} (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_attrs (ε := ε) xs s) (runFuel kayo_settle_attrs_step __k) =
      match __kayo_fn_settle_attrs_fuel __k xs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_attrs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_attrs_dispatch]
  cases __kayo_fn_settle_attrs_fuel __k xs s <;> rfl

theorem settle_attrs_request_run (__k : Nat) (xs : (List KAttr)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_attrs (ε := Empty) xs s) (runFuel kayo_settle_attrs_step __k) = __kayo_fn_settle_attrs_fuel __k xs s := by
  unfold KayoProg.run
  rw [settle_attrs_request_eval]
  cases __kayo_fn_settle_attrs_fuel __k xs s <;> rfl


theorem occurs_zero (n : String) (t : KType) :
    __kayo_fn_occurs_fuel 0 n t = .timeout := rfl

theorem occurs_raw_succ (__k : Nat) (n : String) (t : KType) :
    runFuel kayo_occurs_step (__k + 1) (.call_occurs n t) =
      tagOutcome kayo_occursOut.ret_occurs (KayoProg.run (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k) kayo_occursOut.ret_occurs

theorem occurs_succ (__k : Nat) (n : String) (t : KType) :
    __kayo_fn_occurs_fuel (__k + 1) n t = KayoProg.run (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k) := by
  unfold __kayo_fn_occurs_fuel
  rw [occurs_raw_succ]
  cases KayoProg.run (__kayo_body_occurs n t) (runFuel kayo_occurs_step __k) <;> rfl

theorem occurs_dispatch (__k : Nat) (n : String) (t : KType) :
    runFuel kayo_occurs_step __k (.call_occurs n t) = tagOutcome kayo_occursOut.ret_occurs (__kayo_fn_occurs_fuel __k n t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [occurs_raw_succ, occurs_succ]

theorem occurs_return_tag (__k : Nat) (n : String) (t : KType) (__out : kayo_occursOut)
    (__h : runFuel kayo_occurs_step __k (.call_occurs n t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_occurs __v ∧ __kayo_fn_occurs_fuel __k n t = .ok __v := by
  rw [occurs_dispatch] at __h
  cases __r : __kayo_fn_occurs_fuel __k n t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem occurs_request_eval {ε : Type} (__k : Nat) (n : String) (t : KType) :
    KayoProg.eval (__kayo_req_occurs (ε := ε) n t) (runFuel kayo_occurs_step __k) =
      match __kayo_fn_occurs_fuel __k n t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_occurs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, occurs_dispatch]
  cases __kayo_fn_occurs_fuel __k n t <;> rfl

theorem occurs_request_run (__k : Nat) (n : String) (t : KType) :
    KayoProg.run (__kayo_req_occurs (ε := Empty) n t) (runFuel kayo_occurs_step __k) = __kayo_fn_occurs_fuel __k n t := by
  unfold KayoProg.run
  rw [occurs_request_eval]
  cases __kayo_fn_occurs_fuel __k n t <;> rfl


theorem calls_in_zero (env : VerifyEnv) (decl : String) (e : KExpr) :
    __kayo_fn_calls_in_fuel 0 env decl e = .timeout := rfl

theorem calls_in_raw_succ (__k : Nat) (env : VerifyEnv) (decl : String) (e : KExpr) :
    runFuel kayo_calls_in_step (__k + 1) (.call_calls_in env decl e) =
      tagOutcome kayo_calls_inOut.ret_calls_in (KayoProg.run (__kayo_body_calls_in env decl e) (runFuel kayo_calls_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_in env decl e) (runFuel kayo_calls_in_step __k) kayo_calls_inOut.ret_calls_in

theorem calls_in_succ (__k : Nat) (env : VerifyEnv) (decl : String) (e : KExpr) :
    __kayo_fn_calls_in_fuel (__k + 1) env decl e = KayoProg.run (__kayo_body_calls_in env decl e) (runFuel kayo_calls_in_step __k) := by
  unfold __kayo_fn_calls_in_fuel
  rw [calls_in_raw_succ]
  cases KayoProg.run (__kayo_body_calls_in env decl e) (runFuel kayo_calls_in_step __k) <;> rfl

theorem calls_in_dispatch (__k : Nat) (env : VerifyEnv) (decl : String) (e : KExpr) :
    runFuel kayo_calls_in_step __k (.call_calls_in env decl e) = tagOutcome kayo_calls_inOut.ret_calls_in (__kayo_fn_calls_in_fuel __k env decl e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_in_raw_succ, calls_in_succ]

theorem calls_in_return_tag (__k : Nat) (env : VerifyEnv) (decl : String) (e : KExpr) (__out : kayo_calls_inOut)
    (__h : runFuel kayo_calls_in_step __k (.call_calls_in env decl e) = .ok __out) :
    ∃ __v : (List ElabCall), __out = .ret_calls_in __v ∧ __kayo_fn_calls_in_fuel __k env decl e = .ok __v := by
  rw [calls_in_dispatch] at __h
  cases __r : __kayo_fn_calls_in_fuel __k env decl e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_in_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (decl : String) (e : KExpr) :
    KayoProg.eval (__kayo_req_calls_in (ε := ε) env decl e) (runFuel kayo_calls_in_step __k) =
      match __kayo_fn_calls_in_fuel __k env decl e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_in_dispatch]
  cases __kayo_fn_calls_in_fuel __k env decl e <;> rfl

theorem calls_in_request_run (__k : Nat) (env : VerifyEnv) (decl : String) (e : KExpr) :
    KayoProg.run (__kayo_req_calls_in (ε := Empty) env decl e) (runFuel kayo_calls_in_step __k) = __kayo_fn_calls_in_fuel __k env decl e := by
  unfold KayoProg.run
  rw [calls_in_request_eval]
  cases __kayo_fn_calls_in_fuel __k env decl e <;> rfl


theorem calls_of_zero (env : VerifyEnv) (decl : String) (es : (List KExpr)) :
    __kayo_fn_calls_of_fuel 0 env decl es = .timeout := rfl

theorem calls_of_raw_succ (__k : Nat) (env : VerifyEnv) (decl : String) (es : (List KExpr)) :
    runFuel kayo_calls_in_step (__k + 1) (.call_calls_of env decl es) =
      tagOutcome kayo_calls_inOut.ret_calls_of (KayoProg.run (__kayo_body_calls_of env decl es) (runFuel kayo_calls_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_of env decl es) (runFuel kayo_calls_in_step __k) kayo_calls_inOut.ret_calls_of

theorem calls_of_succ (__k : Nat) (env : VerifyEnv) (decl : String) (es : (List KExpr)) :
    __kayo_fn_calls_of_fuel (__k + 1) env decl es = KayoProg.run (__kayo_body_calls_of env decl es) (runFuel kayo_calls_in_step __k) := by
  unfold __kayo_fn_calls_of_fuel
  rw [calls_of_raw_succ]
  cases KayoProg.run (__kayo_body_calls_of env decl es) (runFuel kayo_calls_in_step __k) <;> rfl

theorem calls_of_dispatch (__k : Nat) (env : VerifyEnv) (decl : String) (es : (List KExpr)) :
    runFuel kayo_calls_in_step __k (.call_calls_of env decl es) = tagOutcome kayo_calls_inOut.ret_calls_of (__kayo_fn_calls_of_fuel __k env decl es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_of_raw_succ, calls_of_succ]

theorem calls_of_return_tag (__k : Nat) (env : VerifyEnv) (decl : String) (es : (List KExpr)) (__out : kayo_calls_inOut)
    (__h : runFuel kayo_calls_in_step __k (.call_calls_of env decl es) = .ok __out) :
    ∃ __v : (List ElabCall), __out = .ret_calls_of __v ∧ __kayo_fn_calls_of_fuel __k env decl es = .ok __v := by
  rw [calls_of_dispatch] at __h
  cases __r : __kayo_fn_calls_of_fuel __k env decl es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_of_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (decl : String) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_calls_of (ε := ε) env decl es) (runFuel kayo_calls_in_step __k) =
      match __kayo_fn_calls_of_fuel __k env decl es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_of KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_of_dispatch]
  cases __kayo_fn_calls_of_fuel __k env decl es <;> rfl

theorem calls_of_request_run (__k : Nat) (env : VerifyEnv) (decl : String) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_calls_of (ε := Empty) env decl es) (runFuel kayo_calls_in_step __k) = __kayo_fn_calls_of_fuel __k env decl es := by
  unfold KayoProg.run
  rw [calls_of_request_eval]
  cases __kayo_fn_calls_of_fuel __k env decl es <;> rfl


theorem elab_attrs_zero (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) :
    __kayo_fn_elab_attrs_fuel 0 env xs s = .timeout := rfl

theorem elab_attrs_raw_succ (__k : Nat) (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) :
    runFuel kayo_elab_attrs_step (__k + 1) (.call_elab_attrs env xs s) =
      tagOutcome kayo_elab_attrsOut.ret_elab_attrs (KayoProg.run (__kayo_body_elab_attrs env xs s) (runFuel kayo_elab_attrs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_attrs env xs s) (runFuel kayo_elab_attrs_step __k) kayo_elab_attrsOut.ret_elab_attrs

theorem elab_attrs_succ (__k : Nat) (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) :
    __kayo_fn_elab_attrs_fuel (__k + 1) env xs s = KayoProg.run (__kayo_body_elab_attrs env xs s) (runFuel kayo_elab_attrs_step __k) := by
  unfold __kayo_fn_elab_attrs_fuel
  rw [elab_attrs_raw_succ]
  cases KayoProg.run (__kayo_body_elab_attrs env xs s) (runFuel kayo_elab_attrs_step __k) <;> rfl

theorem elab_attrs_dispatch (__k : Nat) (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) :
    runFuel kayo_elab_attrs_step __k (.call_elab_attrs env xs s) = tagOutcome kayo_elab_attrsOut.ret_elab_attrs (__kayo_fn_elab_attrs_fuel __k env xs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_attrs_raw_succ, elab_attrs_succ]

theorem elab_attrs_return_tag (__k : Nat) (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) (__out : kayo_elab_attrsOut)
    (__h : runFuel kayo_elab_attrs_step __k (.call_elab_attrs env xs s) = .ok __out) :
    ∃ __v : (Except String ((List KAttr) × Elab)), __out = .ret_elab_attrs __v ∧ __kayo_fn_elab_attrs_fuel __k env xs s = .ok __v := by
  rw [elab_attrs_dispatch] at __h
  cases __r : __kayo_fn_elab_attrs_fuel __k env xs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_attrs_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_attrs (ε := ε) env xs s) (runFuel kayo_elab_attrs_step __k) =
      match __kayo_fn_elab_attrs_fuel __k env xs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_attrs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_attrs_dispatch]
  cases __kayo_fn_elab_attrs_fuel __k env xs s <;> rfl

theorem elab_attrs_request_run (__k : Nat) (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_attrs (ε := Empty) env xs s) (runFuel kayo_elab_attrs_step __k) = __kayo_fn_elab_attrs_fuel __k env xs s := by
  unfold KayoProg.run
  rw [elab_attrs_request_eval]
  cases __kayo_fn_elab_attrs_fuel __k env xs s <;> rfl


end KayoSpec
