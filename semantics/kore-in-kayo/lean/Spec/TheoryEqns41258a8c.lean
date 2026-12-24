module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem face_overload_zero (p : KorePattern) (attrs : (List KoreApp)) :
    __kayo_fn_face_overload_fuel 0 p attrs = .timeout := rfl

theorem face_overload_raw_succ (__k : Nat) (p : KorePattern) (attrs : (List KoreApp)) :
    runFuel kayo_face_overload_step (__k + 1) (.call_face_overload p attrs) =
      tagOutcome kayo_face_overloadOut.ret_face_overload (KayoProg.run (__kayo_body_face_overload p attrs) (runFuel kayo_face_overload_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_face_overload p attrs) (runFuel kayo_face_overload_step __k) kayo_face_overloadOut.ret_face_overload

theorem face_overload_succ (__k : Nat) (p : KorePattern) (attrs : (List KoreApp)) :
    __kayo_fn_face_overload_fuel (__k + 1) p attrs = KayoProg.run (__kayo_body_face_overload p attrs) (runFuel kayo_face_overload_step __k) := by
  unfold __kayo_fn_face_overload_fuel
  rw [face_overload_raw_succ]
  cases KayoProg.run (__kayo_body_face_overload p attrs) (runFuel kayo_face_overload_step __k) <;> rfl

theorem face_overload_dispatch (__k : Nat) (p : KorePattern) (attrs : (List KoreApp)) :
    runFuel kayo_face_overload_step __k (.call_face_overload p attrs) = tagOutcome kayo_face_overloadOut.ret_face_overload (__kayo_fn_face_overload_fuel __k p attrs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [face_overload_raw_succ, face_overload_succ]

theorem face_overload_return_tag (__k : Nat) (p : KorePattern) (attrs : (List KoreApp)) (__out : kayo_face_overloadOut)
    (__h : runFuel kayo_face_overload_step __k (.call_face_overload p attrs) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_face_overload __v ∧ __kayo_fn_face_overload_fuel __k p attrs = .ok __v := by
  rw [face_overload_dispatch] at __h
  cases __r : __kayo_fn_face_overload_fuel __k p attrs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem face_overload_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (attrs : (List KoreApp)) :
    KayoProg.eval (__kayo_req_face_overload (ε := ε) p attrs) (runFuel kayo_face_overload_step __k) =
      match __kayo_fn_face_overload_fuel __k p attrs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_face_overload KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, face_overload_dispatch]
  cases __kayo_fn_face_overload_fuel __k p attrs <;> rfl

theorem face_overload_request_run (__k : Nat) (p : KorePattern) (attrs : (List KoreApp)) :
    KayoProg.run (__kayo_req_face_overload (ε := Empty) p attrs) (runFuel kayo_face_overload_step __k) = __kayo_fn_face_overload_fuel __k p attrs := by
  unfold KayoProg.run
  rw [face_overload_request_eval]
  cases __kayo_fn_face_overload_fuel __k p attrs <;> rfl


theorem ctor_only_zero (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) :
    __kayo_fn_ctor_only_fuel 0 ctors p v = .timeout := rfl

theorem ctor_only_raw_succ (__k : Nat) (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) :
    runFuel kayo_ctor_only_step (__k + 1) (.call_ctor_only ctors p v) =
      tagOutcome kayo_ctor_onlyOut.ret_ctor_only (KayoProg.run (__kayo_body_ctor_only ctors p v) (runFuel kayo_ctor_only_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ctor_only ctors p v) (runFuel kayo_ctor_only_step __k) kayo_ctor_onlyOut.ret_ctor_only

theorem ctor_only_succ (__k : Nat) (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) :
    __kayo_fn_ctor_only_fuel (__k + 1) ctors p v = KayoProg.run (__kayo_body_ctor_only ctors p v) (runFuel kayo_ctor_only_step __k) := by
  unfold __kayo_fn_ctor_only_fuel
  rw [ctor_only_raw_succ]
  cases KayoProg.run (__kayo_body_ctor_only ctors p v) (runFuel kayo_ctor_only_step __k) <;> rfl

theorem ctor_only_dispatch (__k : Nat) (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) :
    runFuel kayo_ctor_only_step __k (.call_ctor_only ctors p v) = tagOutcome kayo_ctor_onlyOut.ret_ctor_only (__kayo_fn_ctor_only_fuel __k ctors p v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ctor_only_raw_succ, ctor_only_succ]

theorem ctor_only_return_tag (__k : Nat) (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) (__out : kayo_ctor_onlyOut)
    (__h : runFuel kayo_ctor_only_step __k (.call_ctor_only ctors p v) = .ok __out) :
    ∃ __v : Bool, __out = .ret_ctor_only __v ∧ __kayo_fn_ctor_only_fuel __k ctors p v = .ok __v := by
  rw [ctor_only_dispatch] at __h
  cases __r : __kayo_fn_ctor_only_fuel __k ctors p v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ctor_only_request_eval {ε : Type} (__k : Nat) (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) :
    KayoProg.eval (__kayo_req_ctor_only (ε := ε) ctors p v) (runFuel kayo_ctor_only_step __k) =
      match __kayo_fn_ctor_only_fuel __k ctors p v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ctor_only KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ctor_only_dispatch]
  cases __kayo_fn_ctor_only_fuel __k ctors p v <;> rfl

theorem ctor_only_request_run (__k : Nat) (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) :
    KayoProg.run (__kayo_req_ctor_only (ε := Empty) ctors p v) (runFuel kayo_ctor_only_step __k) = __kayo_fn_ctor_only_fuel __k ctors p v := by
  unfold KayoProg.run
  rw [ctor_only_request_eval]
  cases __kayo_fn_ctor_only_fuel __k ctors p v <;> rfl


theorem fresh_name_zero (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    __kayo_fn_fresh_name_fuel 0 env n t x = .timeout := rfl

theorem fresh_name_raw_succ (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    runFuel kayo_fresh_name_step (__k + 1) (.call_fresh_name env n t x) =
      tagOutcome kayo_fresh_nameOut.ret_fresh_name (KayoProg.run (__kayo_body_fresh_name env n t x) (runFuel kayo_fresh_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fresh_name env n t x) (runFuel kayo_fresh_name_step __k) kayo_fresh_nameOut.ret_fresh_name

theorem fresh_name_succ (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    __kayo_fn_fresh_name_fuel (__k + 1) env n t x = KayoProg.run (__kayo_body_fresh_name env n t x) (runFuel kayo_fresh_name_step __k) := by
  unfold __kayo_fn_fresh_name_fuel
  rw [fresh_name_raw_succ]
  cases KayoProg.run (__kayo_body_fresh_name env n t x) (runFuel kayo_fresh_name_step __k) <;> rfl

theorem fresh_name_dispatch (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    runFuel kayo_fresh_name_step __k (.call_fresh_name env n t x) = tagOutcome kayo_fresh_nameOut.ret_fresh_name (__kayo_fn_fresh_name_fuel __k env n t x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fresh_name_raw_succ, fresh_name_succ]

theorem fresh_name_return_tag (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) (__out : kayo_fresh_nameOut)
    (__h : runFuel kayo_fresh_name_step __k (.call_fresh_name env n t x) = .ok __out) :
    ∃ __v : String, __out = .ret_fresh_name __v ∧ __kayo_fn_fresh_name_fuel __k env n t x = .ok __v := by
  rw [fresh_name_dispatch] at __h
  cases __r : __kayo_fn_fresh_name_fuel __k env n t x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fresh_name_request_eval {ε : Type} (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    KayoProg.eval (__kayo_req_fresh_name (ε := ε) env n t x) (runFuel kayo_fresh_name_step __k) =
      match __kayo_fn_fresh_name_fuel __k env n t x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fresh_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fresh_name_dispatch]
  cases __kayo_fn_fresh_name_fuel __k env n t x <;> rfl

theorem fresh_name_request_run (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    KayoProg.run (__kayo_req_fresh_name (ε := Empty) env n t x) (runFuel kayo_fresh_name_step __k) = __kayo_fn_fresh_name_fuel __k env n t x := by
  unfold KayoProg.run
  rw [fresh_name_request_eval]
  cases __kayo_fn_fresh_name_fuel __k env n t x <;> rfl


theorem stated_body_zero (p : KorePattern) :
    __kayo_fn_stated_body_fuel 0 p = .timeout := rfl

theorem stated_body_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_stated_body_step (__k + 1) (.call_stated_body p) =
      tagOutcome kayo_stated_bodyOut.ret_stated_body (KayoProg.run (__kayo_body_stated_body p) (runFuel kayo_stated_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stated_body p) (runFuel kayo_stated_body_step __k) kayo_stated_bodyOut.ret_stated_body

theorem stated_body_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_stated_body_fuel (__k + 1) p = KayoProg.run (__kayo_body_stated_body p) (runFuel kayo_stated_body_step __k) := by
  unfold __kayo_fn_stated_body_fuel
  rw [stated_body_raw_succ]
  cases KayoProg.run (__kayo_body_stated_body p) (runFuel kayo_stated_body_step __k) <;> rfl

theorem stated_body_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_stated_body_step __k (.call_stated_body p) = tagOutcome kayo_stated_bodyOut.ret_stated_body (__kayo_fn_stated_body_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stated_body_raw_succ, stated_body_succ]

theorem stated_body_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_stated_bodyOut)
    (__h : runFuel kayo_stated_body_step __k (.call_stated_body p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_stated_body __v ∧ __kayo_fn_stated_body_fuel __k p = .ok __v := by
  rw [stated_body_dispatch] at __h
  cases __r : __kayo_fn_stated_body_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stated_body_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stated_body (ε := ε) p) (runFuel kayo_stated_body_step __k) =
      match __kayo_fn_stated_body_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stated_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stated_body_dispatch]
  cases __kayo_fn_stated_body_fuel __k p <;> rfl

theorem stated_body_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_stated_body (ε := Empty) p) (runFuel kayo_stated_body_step __k) = __kayo_fn_stated_body_fuel __k p := by
  unfold KayoProg.run
  rw [stated_body_request_eval]
  cases __kayo_fn_stated_body_fuel __k p <;> rfl


end KayoSpec
