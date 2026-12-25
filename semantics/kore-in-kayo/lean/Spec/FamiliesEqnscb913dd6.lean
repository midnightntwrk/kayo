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


theorem without_names_zero (n : Naming) (ps : (List KorePattern)) :
    __kayo_fn_without_names_fuel 0 n ps = .timeout := rfl

theorem without_names_raw_succ (__k : Nat) (n : Naming) (ps : (List KorePattern)) :
    runFuel kayo_without_names_step (__k + 1) (.call_without_names n ps) =
      tagOutcome kayo_without_namesOut.ret_without_names (KayoProg.run (__kayo_body_without_names n ps) (runFuel kayo_without_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_without_names n ps) (runFuel kayo_without_names_step __k) kayo_without_namesOut.ret_without_names

theorem without_names_succ (__k : Nat) (n : Naming) (ps : (List KorePattern)) :
    __kayo_fn_without_names_fuel (__k + 1) n ps = KayoProg.run (__kayo_body_without_names n ps) (runFuel kayo_without_names_step __k) := by
  unfold __kayo_fn_without_names_fuel
  rw [without_names_raw_succ]
  cases KayoProg.run (__kayo_body_without_names n ps) (runFuel kayo_without_names_step __k) <;> rfl

theorem without_names_dispatch (__k : Nat) (n : Naming) (ps : (List KorePattern)) :
    runFuel kayo_without_names_step __k (.call_without_names n ps) = tagOutcome kayo_without_namesOut.ret_without_names (__kayo_fn_without_names_fuel __k n ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [without_names_raw_succ, without_names_succ]

theorem without_names_return_tag (__k : Nat) (n : Naming) (ps : (List KorePattern)) (__out : kayo_without_namesOut)
    (__h : runFuel kayo_without_names_step __k (.call_without_names n ps) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_without_names __v ∧ __kayo_fn_without_names_fuel __k n ps = .ok __v := by
  rw [without_names_dispatch] at __h
  cases __r : __kayo_fn_without_names_fuel __k n ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem without_names_request_eval {ε : Type} (__k : Nat) (n : Naming) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_without_names (ε := ε) n ps) (runFuel kayo_without_names_step __k) =
      match __kayo_fn_without_names_fuel __k n ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_without_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, without_names_dispatch]
  cases __kayo_fn_without_names_fuel __k n ps <;> rfl

theorem without_names_request_run (__k : Nat) (n : Naming) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_without_names (ε := Empty) n ps) (runFuel kayo_without_names_step __k) = __kayo_fn_without_names_fuel __k n ps := by
  unfold KayoProg.run
  rw [without_names_request_eval]
  cases __kayo_fn_without_names_fuel __k n ps <;> rfl


end KayoSpec
