module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fixed_literals_zero (e : KExpr) (t : KType) :
    __kayo_fn_fixed_literals_fuel 0 e t = .timeout := rfl

theorem fixed_literals_raw_succ (__k : Nat) (e : KExpr) (t : KType) :
    runFuel kayo_fixed_literals_step (__k + 1) (.call_fixed_literals e t) =
      tagOutcome kayo_fixed_literalsOut.ret_fixed_literals (KayoProg.run (__kayo_body_fixed_literals e t) (runFuel kayo_fixed_literals_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fixed_literals e t) (runFuel kayo_fixed_literals_step __k) kayo_fixed_literalsOut.ret_fixed_literals

theorem fixed_literals_succ (__k : Nat) (e : KExpr) (t : KType) :
    __kayo_fn_fixed_literals_fuel (__k + 1) e t = KayoProg.run (__kayo_body_fixed_literals e t) (runFuel kayo_fixed_literals_step __k) := by
  unfold __kayo_fn_fixed_literals_fuel
  rw [fixed_literals_raw_succ]
  cases KayoProg.run (__kayo_body_fixed_literals e t) (runFuel kayo_fixed_literals_step __k) <;> rfl

theorem fixed_literals_dispatch (__k : Nat) (e : KExpr) (t : KType) :
    runFuel kayo_fixed_literals_step __k (.call_fixed_literals e t) = tagOutcome kayo_fixed_literalsOut.ret_fixed_literals (__kayo_fn_fixed_literals_fuel __k e t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fixed_literals_raw_succ, fixed_literals_succ]

theorem fixed_literals_return_tag (__k : Nat) (e : KExpr) (t : KType) (__out : kayo_fixed_literalsOut)
    (__h : runFuel kayo_fixed_literals_step __k (.call_fixed_literals e t) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_fixed_literals __v ∧ __kayo_fn_fixed_literals_fuel __k e t = .ok __v := by
  rw [fixed_literals_dispatch] at __h
  cases __r : __kayo_fn_fixed_literals_fuel __k e t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fixed_literals_request_eval {ε : Type} (__k : Nat) (e : KExpr) (t : KType) :
    KayoProg.eval (__kayo_req_fixed_literals (ε := ε) e t) (runFuel kayo_fixed_literals_step __k) =
      match __kayo_fn_fixed_literals_fuel __k e t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fixed_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fixed_literals_dispatch]
  cases __kayo_fn_fixed_literals_fuel __k e t <;> rfl

theorem fixed_literals_request_run (__k : Nat) (e : KExpr) (t : KType) :
    KayoProg.run (__kayo_req_fixed_literals (ε := Empty) e t) (runFuel kayo_fixed_literals_step __k) = __kayo_fn_fixed_literals_fuel __k e t := by
  unfold KayoProg.run
  rw [fixed_literals_request_eval]
  cases __kayo_fn_fixed_literals_fuel __k e t <;> rfl


theorem resolve_list_literals_zero (xs : (List KListElem)) (t : KType) :
    __kayo_fn_resolve_list_literals_fuel 0 xs t = .timeout := rfl

theorem resolve_list_literals_raw_succ (__k : Nat) (xs : (List KListElem)) (t : KType) :
    runFuel kayo_fixed_literals_step (__k + 1) (.call_resolve_list_literals xs t) =
      tagOutcome kayo_fixed_literalsOut.ret_resolve_list_literals (KayoProg.run (__kayo_body_resolve_list_literals xs t) (runFuel kayo_fixed_literals_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_list_literals xs t) (runFuel kayo_fixed_literals_step __k) kayo_fixed_literalsOut.ret_resolve_list_literals

theorem resolve_list_literals_succ (__k : Nat) (xs : (List KListElem)) (t : KType) :
    __kayo_fn_resolve_list_literals_fuel (__k + 1) xs t = KayoProg.run (__kayo_body_resolve_list_literals xs t) (runFuel kayo_fixed_literals_step __k) := by
  unfold __kayo_fn_resolve_list_literals_fuel
  rw [resolve_list_literals_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_list_literals xs t) (runFuel kayo_fixed_literals_step __k) <;> rfl

theorem resolve_list_literals_dispatch (__k : Nat) (xs : (List KListElem)) (t : KType) :
    runFuel kayo_fixed_literals_step __k (.call_resolve_list_literals xs t) = tagOutcome kayo_fixed_literalsOut.ret_resolve_list_literals (__kayo_fn_resolve_list_literals_fuel __k xs t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_list_literals_raw_succ, resolve_list_literals_succ]

theorem resolve_list_literals_return_tag (__k : Nat) (xs : (List KListElem)) (t : KType) (__out : kayo_fixed_literalsOut)
    (__h : runFuel kayo_fixed_literals_step __k (.call_resolve_list_literals xs t) = .ok __out) :
    ∃ __v : (List KListElem), __out = .ret_resolve_list_literals __v ∧ __kayo_fn_resolve_list_literals_fuel __k xs t = .ok __v := by
  rw [resolve_list_literals_dispatch] at __h
  cases __r : __kayo_fn_resolve_list_literals_fuel __k xs t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_list_literals_request_eval {ε : Type} (__k : Nat) (xs : (List KListElem)) (t : KType) :
    KayoProg.eval (__kayo_req_resolve_list_literals (ε := ε) xs t) (runFuel kayo_fixed_literals_step __k) =
      match __kayo_fn_resolve_list_literals_fuel __k xs t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_list_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_list_literals_dispatch]
  cases __kayo_fn_resolve_list_literals_fuel __k xs t <;> rfl

theorem resolve_list_literals_request_run (__k : Nat) (xs : (List KListElem)) (t : KType) :
    KayoProg.run (__kayo_req_resolve_list_literals (ε := Empty) xs t) (runFuel kayo_fixed_literals_step __k) = __kayo_fn_resolve_list_literals_fuel __k xs t := by
  unfold KayoProg.run
  rw [resolve_list_literals_request_eval]
  cases __kayo_fn_resolve_list_literals_fuel __k xs t <;> rfl


theorem resolve_literals_zero (e : KExpr) (expected : (Option KType)) :
    __kayo_fn_resolve_literals_fuel 0 e expected = .timeout := rfl

theorem resolve_literals_raw_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    runFuel kayo_fixed_literals_step (__k + 1) (.call_resolve_literals e expected) =
      tagOutcome kayo_fixed_literalsOut.ret_resolve_literals (KayoProg.run (__kayo_body_resolve_literals e expected) (runFuel kayo_fixed_literals_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_literals e expected) (runFuel kayo_fixed_literals_step __k) kayo_fixed_literalsOut.ret_resolve_literals

theorem resolve_literals_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    __kayo_fn_resolve_literals_fuel (__k + 1) e expected = KayoProg.run (__kayo_body_resolve_literals e expected) (runFuel kayo_fixed_literals_step __k) := by
  unfold __kayo_fn_resolve_literals_fuel
  rw [resolve_literals_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_literals e expected) (runFuel kayo_fixed_literals_step __k) <;> rfl

theorem resolve_literals_dispatch (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    runFuel kayo_fixed_literals_step __k (.call_resolve_literals e expected) = tagOutcome kayo_fixed_literalsOut.ret_resolve_literals (__kayo_fn_resolve_literals_fuel __k e expected) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_literals_raw_succ, resolve_literals_succ]

theorem resolve_literals_return_tag (__k : Nat) (e : KExpr) (expected : (Option KType)) (__out : kayo_fixed_literalsOut)
    (__h : runFuel kayo_fixed_literals_step __k (.call_resolve_literals e expected) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_resolve_literals __v ∧ __kayo_fn_resolve_literals_fuel __k e expected = .ok __v := by
  rw [resolve_literals_dispatch] at __h
  cases __r : __kayo_fn_resolve_literals_fuel __k e expected <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_literals_request_eval {ε : Type} (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    KayoProg.eval (__kayo_req_resolve_literals (ε := ε) e expected) (runFuel kayo_fixed_literals_step __k) =
      match __kayo_fn_resolve_literals_fuel __k e expected with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_literals_dispatch]
  cases __kayo_fn_resolve_literals_fuel __k e expected <;> rfl

theorem resolve_literals_request_run (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    KayoProg.run (__kayo_req_resolve_literals (ε := Empty) e expected) (runFuel kayo_fixed_literals_step __k) = __kayo_fn_resolve_literals_fuel __k e expected := by
  unfold KayoProg.run
  rw [resolve_literals_request_eval]
  cases __kayo_fn_resolve_literals_fuel __k e expected <;> rfl


theorem resolve_operands_zero (es : (List KExpr)) (tys : (List KType)) :
    __kayo_fn_resolve_operands_fuel 0 es tys = .timeout := rfl

theorem resolve_operands_raw_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    runFuel kayo_fixed_literals_step (__k + 1) (.call_resolve_operands es tys) =
      tagOutcome kayo_fixed_literalsOut.ret_resolve_operands (KayoProg.run (__kayo_body_resolve_operands es tys) (runFuel kayo_fixed_literals_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_operands es tys) (runFuel kayo_fixed_literals_step __k) kayo_fixed_literalsOut.ret_resolve_operands

theorem resolve_operands_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    __kayo_fn_resolve_operands_fuel (__k + 1) es tys = KayoProg.run (__kayo_body_resolve_operands es tys) (runFuel kayo_fixed_literals_step __k) := by
  unfold __kayo_fn_resolve_operands_fuel
  rw [resolve_operands_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_operands es tys) (runFuel kayo_fixed_literals_step __k) <;> rfl

theorem resolve_operands_dispatch (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    runFuel kayo_fixed_literals_step __k (.call_resolve_operands es tys) = tagOutcome kayo_fixed_literalsOut.ret_resolve_operands (__kayo_fn_resolve_operands_fuel __k es tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_operands_raw_succ, resolve_operands_succ]

theorem resolve_operands_return_tag (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (__out : kayo_fixed_literalsOut)
    (__h : runFuel kayo_fixed_literals_step __k (.call_resolve_operands es tys) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_resolve_operands __v ∧ __kayo_fn_resolve_operands_fuel __k es tys = .ok __v := by
  rw [resolve_operands_dispatch] at __h
  cases __r : __kayo_fn_resolve_operands_fuel __k es tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_operands_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    KayoProg.eval (__kayo_req_resolve_operands (ε := ε) es tys) (runFuel kayo_fixed_literals_step __k) =
      match __kayo_fn_resolve_operands_fuel __k es tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_operands KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_operands_dispatch]
  cases __kayo_fn_resolve_operands_fuel __k es tys <;> rfl

theorem resolve_operands_request_run (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    KayoProg.run (__kayo_req_resolve_operands (ε := Empty) es tys) (runFuel kayo_fixed_literals_step __k) = __kayo_fn_resolve_operands_fuel __k es tys := by
  unfold KayoProg.run
  rw [resolve_operands_request_eval]
  cases __kayo_fn_resolve_operands_fuel __k es tys <;> rfl


theorem resolve_return_zero (b : KBlock) (ty : KType) :
    __kayo_fn_resolve_return_fuel 0 b ty = .timeout := rfl

theorem resolve_return_raw_succ (__k : Nat) (b : KBlock) (ty : KType) :
    runFuel kayo_fixed_literals_step (__k + 1) (.call_resolve_return b ty) =
      tagOutcome kayo_fixed_literalsOut.ret_resolve_return (KayoProg.run (__kayo_body_resolve_return b ty) (runFuel kayo_fixed_literals_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_return b ty) (runFuel kayo_fixed_literals_step __k) kayo_fixed_literalsOut.ret_resolve_return

theorem resolve_return_succ (__k : Nat) (b : KBlock) (ty : KType) :
    __kayo_fn_resolve_return_fuel (__k + 1) b ty = KayoProg.run (__kayo_body_resolve_return b ty) (runFuel kayo_fixed_literals_step __k) := by
  unfold __kayo_fn_resolve_return_fuel
  rw [resolve_return_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_return b ty) (runFuel kayo_fixed_literals_step __k) <;> rfl

theorem resolve_return_dispatch (__k : Nat) (b : KBlock) (ty : KType) :
    runFuel kayo_fixed_literals_step __k (.call_resolve_return b ty) = tagOutcome kayo_fixed_literalsOut.ret_resolve_return (__kayo_fn_resolve_return_fuel __k b ty) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_return_raw_succ, resolve_return_succ]

theorem resolve_return_return_tag (__k : Nat) (b : KBlock) (ty : KType) (__out : kayo_fixed_literalsOut)
    (__h : runFuel kayo_fixed_literals_step __k (.call_resolve_return b ty) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_resolve_return __v ∧ __kayo_fn_resolve_return_fuel __k b ty = .ok __v := by
  rw [resolve_return_dispatch] at __h
  cases __r : __kayo_fn_resolve_return_fuel __k b ty <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_return_request_eval {ε : Type} (__k : Nat) (b : KBlock) (ty : KType) :
    KayoProg.eval (__kayo_req_resolve_return (ε := ε) b ty) (runFuel kayo_fixed_literals_step __k) =
      match __kayo_fn_resolve_return_fuel __k b ty with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_return KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_return_dispatch]
  cases __kayo_fn_resolve_return_fuel __k b ty <;> rfl

theorem resolve_return_request_run (__k : Nat) (b : KBlock) (ty : KType) :
    KayoProg.run (__kayo_req_resolve_return (ε := Empty) b ty) (runFuel kayo_fixed_literals_step __k) = __kayo_fn_resolve_return_fuel __k b ty := by
  unfold KayoProg.run
  rw [resolve_return_request_eval]
  cases __kayo_fn_resolve_return_fuel __k b ty <;> rfl


end KayoSpec
