module
public import Spec.Families

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem inner_spots_zero (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    __kayo_fn_inner_spots_fuel 0 syms p = .timeout := rfl

theorem inner_spots_raw_succ (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    runFuel kayo_inner_spots_step (__k + 1) (.call_inner_spots syms p) =
      tagOutcome kayo_inner_spotsOut.ret_inner_spots (KayoProg.run (__kayo_body_inner_spots syms p) (runFuel kayo_inner_spots_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inner_spots syms p) (runFuel kayo_inner_spots_step __k) kayo_inner_spotsOut.ret_inner_spots

theorem inner_spots_succ (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    __kayo_fn_inner_spots_fuel (__k + 1) syms p = KayoProg.run (__kayo_body_inner_spots syms p) (runFuel kayo_inner_spots_step __k) := by
  unfold __kayo_fn_inner_spots_fuel
  rw [inner_spots_raw_succ]
  cases KayoProg.run (__kayo_body_inner_spots syms p) (runFuel kayo_inner_spots_step __k) <;> rfl

theorem inner_spots_dispatch (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    runFuel kayo_inner_spots_step __k (.call_inner_spots syms p) = tagOutcome kayo_inner_spotsOut.ret_inner_spots (__kayo_fn_inner_spots_fuel __k syms p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inner_spots_raw_succ, inner_spots_succ]

theorem inner_spots_return_tag (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) (__out : kayo_inner_spotsOut)
    (__h : runFuel kayo_inner_spots_step __k (.call_inner_spots syms p) = .ok __out) :
    ∃ __v : (List Spot), __out = .ret_inner_spots __v ∧ __kayo_fn_inner_spots_fuel __k syms p = .ok __v := by
  rw [inner_spots_dispatch] at __h
  cases __r : __kayo_fn_inner_spots_fuel __k syms p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inner_spots_request_eval {ε : Type} (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_inner_spots (ε := ε) syms p) (runFuel kayo_inner_spots_step __k) =
      match __kayo_fn_inner_spots_fuel __k syms p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inner_spots KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inner_spots_dispatch]
  cases __kayo_fn_inner_spots_fuel __k syms p <;> rfl

theorem inner_spots_request_run (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    KayoProg.run (__kayo_req_inner_spots (ε := Empty) syms p) (runFuel kayo_inner_spots_step __k) = __kayo_fn_inner_spots_fuel __k syms p := by
  unfold KayoProg.run
  rw [inner_spots_request_eval]
  cases __kayo_fn_inner_spots_fuel __k syms p <;> rfl


theorem bare_side_zero (p : KorePattern) :
    __kayo_fn_bare_side_fuel 0 p = .timeout := rfl

theorem bare_side_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_bare_side_step (__k + 1) (.call_bare_side p) =
      tagOutcome kayo_bare_sideOut.ret_bare_side (KayoProg.run (__kayo_body_bare_side p) (runFuel kayo_bare_side_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bare_side p) (runFuel kayo_bare_side_step __k) kayo_bare_sideOut.ret_bare_side

theorem bare_side_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_bare_side_fuel (__k + 1) p = KayoProg.run (__kayo_body_bare_side p) (runFuel kayo_bare_side_step __k) := by
  unfold __kayo_fn_bare_side_fuel
  rw [bare_side_raw_succ]
  cases KayoProg.run (__kayo_body_bare_side p) (runFuel kayo_bare_side_step __k) <;> rfl

theorem bare_side_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_bare_side_step __k (.call_bare_side p) = tagOutcome kayo_bare_sideOut.ret_bare_side (__kayo_fn_bare_side_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bare_side_raw_succ, bare_side_succ]

theorem bare_side_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_bare_sideOut)
    (__h : runFuel kayo_bare_side_step __k (.call_bare_side p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_bare_side __v ∧ __kayo_fn_bare_side_fuel __k p = .ok __v := by
  rw [bare_side_dispatch] at __h
  cases __r : __kayo_fn_bare_side_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bare_side_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_bare_side (ε := ε) p) (runFuel kayo_bare_side_step __k) =
      match __kayo_fn_bare_side_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bare_side KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bare_side_dispatch]
  cases __kayo_fn_bare_side_fuel __k p <;> rfl

theorem bare_side_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_bare_side (ε := Empty) p) (runFuel kayo_bare_side_step __k) = __kayo_fn_bare_side_fuel __k p := by
  unfold KayoProg.run
  rw [bare_side_request_eval]
  cases __kayo_fn_bare_side_fuel __k p <;> rfl


theorem profile_meet_zero (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_profile_meet_fuel 0 edges xs ys = .timeout := rfl

theorem profile_meet_raw_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_profile_meet_step (__k + 1) (.call_profile_meet edges xs ys) =
      tagOutcome kayo_profile_meetOut.ret_profile_meet (KayoProg.run (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k) kayo_profile_meetOut.ret_profile_meet

theorem profile_meet_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_profile_meet_fuel (__k + 1) edges xs ys = KayoProg.run (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k) := by
  unfold __kayo_fn_profile_meet_fuel
  rw [profile_meet_raw_succ]
  cases KayoProg.run (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k) <;> rfl

theorem profile_meet_dispatch (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_profile_meet_step __k (.call_profile_meet edges xs ys) = tagOutcome kayo_profile_meetOut.ret_profile_meet (__kayo_fn_profile_meet_fuel __k edges xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [profile_meet_raw_succ, profile_meet_succ]

theorem profile_meet_return_tag (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) (__out : kayo_profile_meetOut)
    (__h : runFuel kayo_profile_meet_step __k (.call_profile_meet edges xs ys) = .ok __out) :
    ∃ __v : Meet, __out = .ret_profile_meet __v ∧ __kayo_fn_profile_meet_fuel __k edges xs ys = .ok __v := by
  rw [profile_meet_dispatch] at __h
  cases __r : __kayo_fn_profile_meet_fuel __k edges xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem profile_meet_request_eval {ε : Type} (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.eval (__kayo_req_profile_meet (ε := ε) edges xs ys) (runFuel kayo_profile_meet_step __k) =
      match __kayo_fn_profile_meet_fuel __k edges xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_profile_meet KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, profile_meet_dispatch]
  cases __kayo_fn_profile_meet_fuel __k edges xs ys <;> rfl

theorem profile_meet_request_run (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.run (__kayo_req_profile_meet (ε := Empty) edges xs ys) (runFuel kayo_profile_meet_step __k) = __kayo_fn_profile_meet_fuel __k edges xs ys := by
  unfold KayoProg.run
  rw [profile_meet_request_eval]
  cases __kayo_fn_profile_meet_fuel __k edges xs ys <;> rfl


end KayoSpec
