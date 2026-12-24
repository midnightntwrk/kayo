module
public import Spec.Families

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem grow_up_zero (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    __kayo_fn_grow_up_fuel 0 edges frontier seen = .timeout := rfl

theorem grow_up_raw_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    runFuel kayo_grow_up_step (__k + 1) (.call_grow_up edges frontier seen) =
      tagOutcome kayo_grow_upOut.ret_grow_up (KayoProg.run (__kayo_body_grow_up edges frontier seen) (runFuel kayo_grow_up_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_grow_up edges frontier seen) (runFuel kayo_grow_up_step __k) kayo_grow_upOut.ret_grow_up

theorem grow_up_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    __kayo_fn_grow_up_fuel (__k + 1) edges frontier seen = KayoProg.run (__kayo_body_grow_up edges frontier seen) (runFuel kayo_grow_up_step __k) := by
  unfold __kayo_fn_grow_up_fuel
  rw [grow_up_raw_succ]
  cases KayoProg.run (__kayo_body_grow_up edges frontier seen) (runFuel kayo_grow_up_step __k) <;> rfl

theorem grow_up_dispatch (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    runFuel kayo_grow_up_step __k (.call_grow_up edges frontier seen) = tagOutcome kayo_grow_upOut.ret_grow_up (__kayo_fn_grow_up_fuel __k edges frontier seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [grow_up_raw_succ, grow_up_succ]

theorem grow_up_return_tag (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) (__out : kayo_grow_upOut)
    (__h : runFuel kayo_grow_up_step __k (.call_grow_up edges frontier seen) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_grow_up __v ∧ __kayo_fn_grow_up_fuel __k edges frontier seen = .ok __v := by
  rw [grow_up_dispatch] at __h
  cases __r : __kayo_fn_grow_up_fuel __k edges frontier seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem grow_up_request_eval {ε : Type} (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    KayoProg.eval (__kayo_req_grow_up (ε := ε) edges frontier seen) (runFuel kayo_grow_up_step __k) =
      match __kayo_fn_grow_up_fuel __k edges frontier seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_grow_up KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, grow_up_dispatch]
  cases __kayo_fn_grow_up_fuel __k edges frontier seen <;> rfl

theorem grow_up_request_run (__k : Nat) (edges : (List (KoreSort × KoreSort))) (frontier : (List KoreSort)) (seen : (List KoreSort)) :
    KayoProg.run (__kayo_req_grow_up (ε := Empty) edges frontier seen) (runFuel kayo_grow_up_step __k) = __kayo_fn_grow_up_fuel __k edges frontier seen := by
  unfold KayoProg.run
  rw [grow_up_request_eval]
  cases __kayo_fn_grow_up_fuel __k edges frontier seen <;> rfl


theorem equated_spots_zero (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    __kayo_fn_equated_spots_fuel 0 syms p = .timeout := rfl

theorem equated_spots_raw_succ (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    runFuel kayo_equated_spots_step (__k + 1) (.call_equated_spots syms p) =
      tagOutcome kayo_equated_spotsOut.ret_equated_spots (KayoProg.run (__kayo_body_equated_spots syms p) (runFuel kayo_equated_spots_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_equated_spots syms p) (runFuel kayo_equated_spots_step __k) kayo_equated_spotsOut.ret_equated_spots

theorem equated_spots_succ (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    __kayo_fn_equated_spots_fuel (__k + 1) syms p = KayoProg.run (__kayo_body_equated_spots syms p) (runFuel kayo_equated_spots_step __k) := by
  unfold __kayo_fn_equated_spots_fuel
  rw [equated_spots_raw_succ]
  cases KayoProg.run (__kayo_body_equated_spots syms p) (runFuel kayo_equated_spots_step __k) <;> rfl

theorem equated_spots_dispatch (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    runFuel kayo_equated_spots_step __k (.call_equated_spots syms p) = tagOutcome kayo_equated_spotsOut.ret_equated_spots (__kayo_fn_equated_spots_fuel __k syms p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [equated_spots_raw_succ, equated_spots_succ]

theorem equated_spots_return_tag (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) (__out : kayo_equated_spotsOut)
    (__h : runFuel kayo_equated_spots_step __k (.call_equated_spots syms p) = .ok __out) :
    ∃ __v : (List Spot), __out = .ret_equated_spots __v ∧ __kayo_fn_equated_spots_fuel __k syms p = .ok __v := by
  rw [equated_spots_dispatch] at __h
  cases __r : __kayo_fn_equated_spots_fuel __k syms p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem equated_spots_request_eval {ε : Type} (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_equated_spots (ε := ε) syms p) (runFuel kayo_equated_spots_step __k) =
      match __kayo_fn_equated_spots_fuel __k syms p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_equated_spots KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, equated_spots_dispatch]
  cases __kayo_fn_equated_spots_fuel __k syms p <;> rfl

theorem equated_spots_request_run (__k : Nat) (syms : (KayoMap String SymInfo)) (p : KorePattern) :
    KayoProg.run (__kayo_req_equated_spots (ε := Empty) syms p) (runFuel kayo_equated_spots_step __k) = __kayo_fn_equated_spots_fuel __k syms p := by
  unfold KayoProg.run
  rw [equated_spots_request_eval]
  cases __kayo_fn_equated_spots_fuel __k syms p <;> rfl


theorem listed_zero (p : KorePattern) (vs : (List KorePattern)) :
    __kayo_fn_listed_fuel 0 p vs = .timeout := rfl

theorem listed_raw_succ (__k : Nat) (p : KorePattern) (vs : (List KorePattern)) :
    runFuel kayo_listed_step (__k + 1) (.call_listed p vs) =
      tagOutcome kayo_listedOut.ret_listed (KayoProg.run (__kayo_body_listed p vs) (runFuel kayo_listed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_listed p vs) (runFuel kayo_listed_step __k) kayo_listedOut.ret_listed

theorem listed_succ (__k : Nat) (p : KorePattern) (vs : (List KorePattern)) :
    __kayo_fn_listed_fuel (__k + 1) p vs = KayoProg.run (__kayo_body_listed p vs) (runFuel kayo_listed_step __k) := by
  unfold __kayo_fn_listed_fuel
  rw [listed_raw_succ]
  cases KayoProg.run (__kayo_body_listed p vs) (runFuel kayo_listed_step __k) <;> rfl

theorem listed_dispatch (__k : Nat) (p : KorePattern) (vs : (List KorePattern)) :
    runFuel kayo_listed_step __k (.call_listed p vs) = tagOutcome kayo_listedOut.ret_listed (__kayo_fn_listed_fuel __k p vs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [listed_raw_succ, listed_succ]

theorem listed_return_tag (__k : Nat) (p : KorePattern) (vs : (List KorePattern)) (__out : kayo_listedOut)
    (__h : runFuel kayo_listed_step __k (.call_listed p vs) = .ok __out) :
    ∃ __v : (Option (String × (List KoreSort))), __out = .ret_listed __v ∧ __kayo_fn_listed_fuel __k p vs = .ok __v := by
  rw [listed_dispatch] at __h
  cases __r : __kayo_fn_listed_fuel __k p vs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem listed_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (vs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_listed (ε := ε) p vs) (runFuel kayo_listed_step __k) =
      match __kayo_fn_listed_fuel __k p vs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_listed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, listed_dispatch]
  cases __kayo_fn_listed_fuel __k p vs <;> rfl

theorem listed_request_run (__k : Nat) (p : KorePattern) (vs : (List KorePattern)) :
    KayoProg.run (__kayo_req_listed (ε := Empty) p vs) (runFuel kayo_listed_step __k) = __kayo_fn_listed_fuel __k p vs := by
  unfold KayoProg.run
  rw [listed_request_eval]
  cases __kayo_fn_listed_fuel __k p vs <;> rfl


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


end KayoSpec
