module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem apart_zero (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_apart_fuel 0 th a b = .timeout := rfl

theorem apart_raw_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_apart_step (__k + 1) (.call_apart th a b) =
      tagOutcome kayo_apartOut.ret_apart (KayoProg.run (__kayo_body_apart th a b) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_apart th a b) (runFuel kayo_apart_step __k) kayo_apartOut.ret_apart

theorem apart_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_apart_fuel (__k + 1) th a b = KayoProg.run (__kayo_body_apart th a b) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_apart_fuel
  rw [apart_raw_succ]
  cases KayoProg.run (__kayo_body_apart th a b) (runFuel kayo_apart_step __k) <;> rfl

theorem apart_dispatch (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_apart_step __k (.call_apart th a b) = tagOutcome kayo_apartOut.ret_apart (__kayo_fn_apart_fuel __k th a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [apart_raw_succ, apart_succ]

theorem apart_return_tag (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_apart th a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_apart __v ∧ __kayo_fn_apart_fuel __k th a b = .ok __v := by
  rw [apart_dispatch] at __h
  cases __r : __kayo_fn_apart_fuel __k th a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_apart (ε := ε) th a b) (runFuel kayo_apart_step __k) =
      match __kayo_fn_apart_fuel __k th a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, apart_dispatch]
  cases __kayo_fn_apart_fuel __k th a b <;> rfl

theorem apart_request_run (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_apart (ε := Empty) th a b) (runFuel kayo_apart_step __k) = __kayo_fn_apart_fuel __k th a b := by
  unfold KayoProg.run
  rw [apart_request_eval]
  cases __kayo_fn_apart_fuel __k th a b <;> rfl


theorem colls_apart_zero (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_colls_apart_fuel 0 th c a b = .timeout := rfl

theorem colls_apart_raw_succ (__k : Nat) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_apart_step (__k + 1) (.call_colls_apart th c a b) =
      tagOutcome kayo_apartOut.ret_colls_apart (KayoProg.run (__kayo_body_colls_apart th c a b) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_colls_apart th c a b) (runFuel kayo_apart_step __k) kayo_apartOut.ret_colls_apart

theorem colls_apart_succ (__k : Nat) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_colls_apart_fuel (__k + 1) th c a b = KayoProg.run (__kayo_body_colls_apart th c a b) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_colls_apart_fuel
  rw [colls_apart_raw_succ]
  cases KayoProg.run (__kayo_body_colls_apart th c a b) (runFuel kayo_apart_step __k) <;> rfl

theorem colls_apart_dispatch (__k : Nat) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_apart_step __k (.call_colls_apart th c a b) = tagOutcome kayo_apartOut.ret_colls_apart (__kayo_fn_colls_apart_fuel __k th c a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [colls_apart_raw_succ, colls_apart_succ]

theorem colls_apart_return_tag (__k : Nat) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_colls_apart th c a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_colls_apart __v ∧ __kayo_fn_colls_apart_fuel __k th c a b = .ok __v := by
  rw [colls_apart_dispatch] at __h
  cases __r : __kayo_fn_colls_apart_fuel __k th c a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem colls_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_colls_apart (ε := ε) th c a b) (runFuel kayo_apart_step __k) =
      match __kayo_fn_colls_apart_fuel __k th c a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_colls_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, colls_apart_dispatch]
  cases __kayo_fn_colls_apart_fuel __k th c a b <;> rfl

theorem colls_apart_request_run (__k : Nat) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_colls_apart (ε := Empty) th c a b) (runFuel kayo_apart_step __k) = __kayo_fn_colls_apart_fuel __k th c a b := by
  unfold KayoProg.run
  rw [colls_apart_request_eval]
  cases __kayo_fn_colls_apart_fuel __k th c a b <;> rfl


theorem decomposes_zero (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_decomposes_fuel 0 th f xs ys = .timeout := rfl

theorem decomposes_raw_succ (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step (__k + 1) (.call_decomposes th f xs ys) =
      tagOutcome kayo_apartOut.ret_decomposes (KayoProg.run (__kayo_body_decomposes th f xs ys) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_decomposes th f xs ys) (runFuel kayo_apart_step __k) kayo_apartOut.ret_decomposes

theorem decomposes_succ (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_decomposes_fuel (__k + 1) th f xs ys = KayoProg.run (__kayo_body_decomposes th f xs ys) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_decomposes_fuel
  rw [decomposes_raw_succ]
  cases KayoProg.run (__kayo_body_decomposes th f xs ys) (runFuel kayo_apart_step __k) <;> rfl

theorem decomposes_dispatch (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step __k (.call_decomposes th f xs ys) = tagOutcome kayo_apartOut.ret_decomposes (__kayo_fn_decomposes_fuel __k th f xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [decomposes_raw_succ, decomposes_succ]

theorem decomposes_return_tag (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_decomposes th f xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_decomposes __v ∧ __kayo_fn_decomposes_fuel __k th f xs ys = .ok __v := by
  rw [decomposes_dispatch] at __h
  cases __r : __kayo_fn_decomposes_fuel __k th f xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem decomposes_request_eval {ε : Type} (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_decomposes (ε := ε) th f xs ys) (runFuel kayo_apart_step __k) =
      match __kayo_fn_decomposes_fuel __k th f xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_decomposes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, decomposes_dispatch]
  cases __kayo_fn_decomposes_fuel __k th f xs ys <;> rfl

theorem decomposes_request_run (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_decomposes (ε := Empty) th f xs ys) (runFuel kayo_apart_step __k) = __kayo_fn_decomposes_fuel __k th f xs ys := by
  unfold KayoProg.run
  rw [decomposes_request_eval]
  cases __kayo_fn_decomposes_fuel __k th f xs ys <;> rfl


theorem element_apart_zero (th : Theory) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_element_apart_fuel 0 th x y = .timeout := rfl

theorem element_apart_raw_succ (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_apart_step (__k + 1) (.call_element_apart th x y) =
      tagOutcome kayo_apartOut.ret_element_apart (KayoProg.run (__kayo_body_element_apart th x y) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_element_apart th x y) (runFuel kayo_apart_step __k) kayo_apartOut.ret_element_apart

theorem element_apart_succ (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_element_apart_fuel (__k + 1) th x y = KayoProg.run (__kayo_body_element_apart th x y) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_element_apart_fuel
  rw [element_apart_raw_succ]
  cases KayoProg.run (__kayo_body_element_apart th x y) (runFuel kayo_apart_step __k) <;> rfl

theorem element_apart_dispatch (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_apart_step __k (.call_element_apart th x y) = tagOutcome kayo_apartOut.ret_element_apart (__kayo_fn_element_apart_fuel __k th x y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [element_apart_raw_succ, element_apart_succ]

theorem element_apart_return_tag (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_element_apart th x y) = .ok __out) :
    ∃ __v : Bool, __out = .ret_element_apart __v ∧ __kayo_fn_element_apart_fuel __k th x y = .ok __v := by
  rw [element_apart_dispatch] at __h
  cases __r : __kayo_fn_element_apart_fuel __k th x y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem element_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    KayoProg.eval (__kayo_req_element_apart (ε := ε) th x y) (runFuel kayo_apart_step __k) =
      match __kayo_fn_element_apart_fuel __k th x y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_element_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, element_apart_dispatch]
  cases __kayo_fn_element_apart_fuel __k th x y <;> rfl

theorem element_apart_request_run (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    KayoProg.run (__kayo_req_element_apart (ε := Empty) th x y) (runFuel kayo_apart_step __k) = __kayo_fn_element_apart_fuel __k th x y := by
  unfold KayoProg.run
  rw [element_apart_request_eval]
  cases __kayo_fn_element_apart_fuel __k th x y <;> rfl


theorem fixed_apart_zero (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_fixed_apart_fuel 0 th f xs ys = .timeout := rfl

theorem fixed_apart_raw_succ (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step (__k + 1) (.call_fixed_apart th f xs ys) =
      tagOutcome kayo_apartOut.ret_fixed_apart (KayoProg.run (__kayo_body_fixed_apart th f xs ys) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fixed_apart th f xs ys) (runFuel kayo_apart_step __k) kayo_apartOut.ret_fixed_apart

theorem fixed_apart_succ (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_fixed_apart_fuel (__k + 1) th f xs ys = KayoProg.run (__kayo_body_fixed_apart th f xs ys) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_fixed_apart_fuel
  rw [fixed_apart_raw_succ]
  cases KayoProg.run (__kayo_body_fixed_apart th f xs ys) (runFuel kayo_apart_step __k) <;> rfl

theorem fixed_apart_dispatch (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step __k (.call_fixed_apart th f xs ys) = tagOutcome kayo_apartOut.ret_fixed_apart (__kayo_fn_fixed_apart_fuel __k th f xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fixed_apart_raw_succ, fixed_apart_succ]

theorem fixed_apart_return_tag (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_fixed_apart th f xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_fixed_apart __v ∧ __kayo_fn_fixed_apart_fuel __k th f xs ys = .ok __v := by
  rw [fixed_apart_dispatch] at __h
  cases __r : __kayo_fn_fixed_apart_fuel __k th f xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fixed_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_fixed_apart (ε := ε) th f xs ys) (runFuel kayo_apart_step __k) =
      match __kayo_fn_fixed_apart_fuel __k th f xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fixed_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fixed_apart_dispatch]
  cases __kayo_fn_fixed_apart_fuel __k th f xs ys <;> rfl

theorem fixed_apart_request_run (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_fixed_apart (ε := Empty) th f xs ys) (runFuel kayo_apart_step __k) = __kayo_fn_fixed_apart_fuel __k th f xs ys := by
  unfold KayoProg.run
  rw [fixed_apart_request_eval]
  cases __kayo_fn_fixed_apart_fuel __k th f xs ys <;> rfl


theorem idem_apart_zero (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) :
    __kayo_fn_idem_apart_fuel 0 th f xs b = .timeout := rfl

theorem idem_apart_raw_succ (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) :
    runFuel kayo_apart_step (__k + 1) (.call_idem_apart th f xs b) =
      tagOutcome kayo_apartOut.ret_idem_apart (KayoProg.run (__kayo_body_idem_apart th f xs b) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_idem_apart th f xs b) (runFuel kayo_apart_step __k) kayo_apartOut.ret_idem_apart

theorem idem_apart_succ (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) :
    __kayo_fn_idem_apart_fuel (__k + 1) th f xs b = KayoProg.run (__kayo_body_idem_apart th f xs b) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_idem_apart_fuel
  rw [idem_apart_raw_succ]
  cases KayoProg.run (__kayo_body_idem_apart th f xs b) (runFuel kayo_apart_step __k) <;> rfl

theorem idem_apart_dispatch (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) :
    runFuel kayo_apart_step __k (.call_idem_apart th f xs b) = tagOutcome kayo_apartOut.ret_idem_apart (__kayo_fn_idem_apart_fuel __k th f xs b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [idem_apart_raw_succ, idem_apart_succ]

theorem idem_apart_return_tag (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_idem_apart th f xs b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_idem_apart __v ∧ __kayo_fn_idem_apart_fuel __k th f xs b = .ok __v := by
  rw [idem_apart_dispatch] at __h
  cases __r : __kayo_fn_idem_apart_fuel __k th f xs b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem idem_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) :
    KayoProg.eval (__kayo_req_idem_apart (ε := ε) th f xs b) (runFuel kayo_apart_step __k) =
      match __kayo_fn_idem_apart_fuel __k th f xs b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_idem_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, idem_apart_dispatch]
  cases __kayo_fn_idem_apart_fuel __k th f xs b <;> rfl

theorem idem_apart_request_run (__k : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) :
    KayoProg.run (__kayo_req_idem_apart (ε := Empty) th f xs b) (runFuel kayo_apart_step __k) = __kayo_fn_idem_apart_fuel __k th f xs b := by
  unfold KayoProg.run
  rw [idem_apart_request_eval]
  cases __kayo_fn_idem_apart_fuel __k th f xs b <;> rfl


theorem overload_apart_zero (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    __kayo_fn_overload_apart_fuel 0 th f fs xs g gs ys = .timeout := rfl

theorem overload_apart_raw_succ (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step (__k + 1) (.call_overload_apart th f fs xs g gs ys) =
      tagOutcome kayo_apartOut.ret_overload_apart (KayoProg.run (__kayo_body_overload_apart th f fs xs g gs ys) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_overload_apart th f fs xs g gs ys) (runFuel kayo_apart_step __k) kayo_apartOut.ret_overload_apart

theorem overload_apart_succ (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    __kayo_fn_overload_apart_fuel (__k + 1) th f fs xs g gs ys = KayoProg.run (__kayo_body_overload_apart th f fs xs g gs ys) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_overload_apart_fuel
  rw [overload_apart_raw_succ]
  cases KayoProg.run (__kayo_body_overload_apart th f fs xs g gs ys) (runFuel kayo_apart_step __k) <;> rfl

theorem overload_apart_dispatch (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step __k (.call_overload_apart th f fs xs g gs ys) = tagOutcome kayo_apartOut.ret_overload_apart (__kayo_fn_overload_apart_fuel __k th f fs xs g gs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [overload_apart_raw_succ, overload_apart_succ]

theorem overload_apart_return_tag (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_overload_apart th f fs xs g gs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_overload_apart __v ∧ __kayo_fn_overload_apart_fuel __k th f fs xs g gs ys = .ok __v := by
  rw [overload_apart_dispatch] at __h
  cases __r : __kayo_fn_overload_apart_fuel __k th f fs xs g gs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem overload_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_overload_apart (ε := ε) th f fs xs g gs ys) (runFuel kayo_apart_step __k) =
      match __kayo_fn_overload_apart_fuel __k th f fs xs g gs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_overload_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, overload_apart_dispatch]
  cases __kayo_fn_overload_apart_fuel __k th f fs xs g gs ys <;> rfl

theorem overload_apart_request_run (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_overload_apart (ε := Empty) th f fs xs g gs ys) (runFuel kayo_apart_step __k) = __kayo_fn_overload_apart_fuel __k th f fs xs g gs ys := by
  unfold KayoProg.run
  rw [overload_apart_request_eval]
  cases __kayo_fn_overload_apart_fuel __k th f fs xs g gs ys <;> rfl


theorem pairwise_apart_zero (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_pairwise_apart_fuel 0 th xs ys = .timeout := rfl

theorem pairwise_apart_raw_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step (__k + 1) (.call_pairwise_apart th xs ys) =
      tagOutcome kayo_apartOut.ret_pairwise_apart (KayoProg.run (__kayo_body_pairwise_apart th xs ys) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pairwise_apart th xs ys) (runFuel kayo_apart_step __k) kayo_apartOut.ret_pairwise_apart

theorem pairwise_apart_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_pairwise_apart_fuel (__k + 1) th xs ys = KayoProg.run (__kayo_body_pairwise_apart th xs ys) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_pairwise_apart_fuel
  rw [pairwise_apart_raw_succ]
  cases KayoProg.run (__kayo_body_pairwise_apart th xs ys) (runFuel kayo_apart_step __k) <;> rfl

theorem pairwise_apart_dispatch (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step __k (.call_pairwise_apart th xs ys) = tagOutcome kayo_apartOut.ret_pairwise_apart (__kayo_fn_pairwise_apart_fuel __k th xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pairwise_apart_raw_succ, pairwise_apart_succ]

theorem pairwise_apart_return_tag (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_pairwise_apart th xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_pairwise_apart __v ∧ __kayo_fn_pairwise_apart_fuel __k th xs ys = .ok __v := by
  rw [pairwise_apart_dispatch] at __h
  cases __r : __kayo_fn_pairwise_apart_fuel __k th xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pairwise_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_pairwise_apart (ε := ε) th xs ys) (runFuel kayo_apart_step __k) =
      match __kayo_fn_pairwise_apart_fuel __k th xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pairwise_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pairwise_apart_dispatch]
  cases __kayo_fn_pairwise_apart_fuel __k th xs ys <;> rfl

theorem pairwise_apart_request_run (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_pairwise_apart (ε := Empty) th xs ys) (runFuel kayo_apart_step __k) = __kayo_fn_pairwise_apart_fuel __k th xs ys := by
  unfold KayoProg.run
  rw [pairwise_apart_request_eval]
  cases __kayo_fn_pairwise_apart_fuel __k th xs ys <;> rfl


theorem pairwise_element_apart_zero (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_pairwise_element_apart_fuel 0 th xs ys = .timeout := rfl

theorem pairwise_element_apart_raw_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step (__k + 1) (.call_pairwise_element_apart th xs ys) =
      tagOutcome kayo_apartOut.ret_pairwise_element_apart (KayoProg.run (__kayo_body_pairwise_element_apart th xs ys) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pairwise_element_apart th xs ys) (runFuel kayo_apart_step __k) kayo_apartOut.ret_pairwise_element_apart

theorem pairwise_element_apart_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_pairwise_element_apart_fuel (__k + 1) th xs ys = KayoProg.run (__kayo_body_pairwise_element_apart th xs ys) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_pairwise_element_apart_fuel
  rw [pairwise_element_apart_raw_succ]
  cases KayoProg.run (__kayo_body_pairwise_element_apart th xs ys) (runFuel kayo_apart_step __k) <;> rfl

theorem pairwise_element_apart_dispatch (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_apart_step __k (.call_pairwise_element_apart th xs ys) = tagOutcome kayo_apartOut.ret_pairwise_element_apart (__kayo_fn_pairwise_element_apart_fuel __k th xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pairwise_element_apart_raw_succ, pairwise_element_apart_succ]

theorem pairwise_element_apart_return_tag (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_pairwise_element_apart th xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_pairwise_element_apart __v ∧ __kayo_fn_pairwise_element_apart_fuel __k th xs ys = .ok __v := by
  rw [pairwise_element_apart_dispatch] at __h
  cases __r : __kayo_fn_pairwise_element_apart_fuel __k th xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pairwise_element_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_pairwise_element_apart (ε := ε) th xs ys) (runFuel kayo_apart_step __k) =
      match __kayo_fn_pairwise_element_apart_fuel __k th xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pairwise_element_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pairwise_element_apart_dispatch]
  cases __kayo_fn_pairwise_element_apart_fuel __k th xs ys <;> rfl

theorem pairwise_element_apart_request_run (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_pairwise_element_apart (ε := Empty) th xs ys) (runFuel kayo_apart_step __k) = __kayo_fn_pairwise_element_apart_fuel __k th xs ys := by
  unfold KayoProg.run
  rw [pairwise_element_apart_request_eval]
  cases __kayo_fn_pairwise_element_apart_fuel __k th xs ys <;> rfl


theorem raised_apart_zero (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) :
    __kayo_fn_raised_apart_fuel 0 th q f xs g ys = .timeout := rfl

theorem raised_apart_raw_succ (__k : Nat) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) :
    runFuel kayo_apart_step (__k + 1) (.call_raised_apart th q f xs g ys) =
      tagOutcome kayo_apartOut.ret_raised_apart (KayoProg.run (__kayo_body_raised_apart th q f xs g ys) (runFuel kayo_apart_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_raised_apart th q f xs g ys) (runFuel kayo_apart_step __k) kayo_apartOut.ret_raised_apart

theorem raised_apart_succ (__k : Nat) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) :
    __kayo_fn_raised_apart_fuel (__k + 1) th q f xs g ys = KayoProg.run (__kayo_body_raised_apart th q f xs g ys) (runFuel kayo_apart_step __k) := by
  unfold __kayo_fn_raised_apart_fuel
  rw [raised_apart_raw_succ]
  cases KayoProg.run (__kayo_body_raised_apart th q f xs g ys) (runFuel kayo_apart_step __k) <;> rfl

theorem raised_apart_dispatch (__k : Nat) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) :
    runFuel kayo_apart_step __k (.call_raised_apart th q f xs g ys) = tagOutcome kayo_apartOut.ret_raised_apart (__kayo_fn_raised_apart_fuel __k th q f xs g ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [raised_apart_raw_succ, raised_apart_succ]

theorem raised_apart_return_tag (__k : Nat) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) (__out : kayo_apartOut)
    (__h : runFuel kayo_apart_step __k (.call_raised_apart th q f xs g ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_raised_apart __v ∧ __kayo_fn_raised_apart_fuel __k th q f xs g ys = .ok __v := by
  rw [raised_apart_dispatch] at __h
  cases __r : __kayo_fn_raised_apart_fuel __k th q f xs g ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem raised_apart_request_eval {ε : Type} (__k : Nat) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_raised_apart (ε := ε) th q f xs g ys) (runFuel kayo_apart_step __k) =
      match __kayo_fn_raised_apart_fuel __k th q f xs g ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_raised_apart KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, raised_apart_dispatch]
  cases __kayo_fn_raised_apart_fuel __k th q f xs g ys <;> rfl

theorem raised_apart_request_run (__k : Nat) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_raised_apart (ε := Empty) th q f xs g ys) (runFuel kayo_apart_step __k) = __kayo_fn_raised_apart_fuel __k th q f xs g ys := by
  unfold KayoProg.run
  rw [raised_apart_request_eval]
  cases __kayo_fn_raised_apart_fuel __k th q f xs g ys <;> rfl


end KayoSpec
