module
public import Spec.Families

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem free_path_zero (syms : (KayoMap String SymInfo)) (ctors : (KayoSet String)) (edges : (List (KoreSort × KoreSort))) (k : KorePattern) (p : KorePattern) :
    __kayo_fn_free_path_fuel 0 syms ctors edges k p = .timeout := rfl

theorem free_path_raw_succ (__k : Nat) (syms : (KayoMap String SymInfo)) (ctors : (KayoSet String)) (edges : (List (KoreSort × KoreSort))) (k : KorePattern) (p : KorePattern) :
    runFuel kayo_free_path_step (__k + 1) (.call_free_path syms ctors edges k p) =
      tagOutcome kayo_free_pathOut.ret_free_path (KayoProg.run (__kayo_body_free_path syms ctors edges k p) (runFuel kayo_free_path_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_free_path syms ctors edges k p) (runFuel kayo_free_path_step __k) kayo_free_pathOut.ret_free_path

theorem free_path_succ (__k : Nat) (syms : (KayoMap String SymInfo)) (ctors : (KayoSet String)) (edges : (List (KoreSort × KoreSort))) (k : KorePattern) (p : KorePattern) :
    __kayo_fn_free_path_fuel (__k + 1) syms ctors edges k p = KayoProg.run (__kayo_body_free_path syms ctors edges k p) (runFuel kayo_free_path_step __k) := by
  unfold __kayo_fn_free_path_fuel
  rw [free_path_raw_succ]
  cases KayoProg.run (__kayo_body_free_path syms ctors edges k p) (runFuel kayo_free_path_step __k) <;> rfl

theorem free_path_dispatch (__k : Nat) (syms : (KayoMap String SymInfo)) (ctors : (KayoSet String)) (edges : (List (KoreSort × KoreSort))) (k : KorePattern) (p : KorePattern) :
    runFuel kayo_free_path_step __k (.call_free_path syms ctors edges k p) = tagOutcome kayo_free_pathOut.ret_free_path (__kayo_fn_free_path_fuel __k syms ctors edges k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [free_path_raw_succ, free_path_succ]

theorem free_path_return_tag (__k : Nat) (syms : (KayoMap String SymInfo)) (ctors : (KayoSet String)) (edges : (List (KoreSort × KoreSort))) (k : KorePattern) (p : KorePattern) (__out : kayo_free_pathOut)
    (__h : runFuel kayo_free_path_step __k (.call_free_path syms ctors edges k p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_free_path __v ∧ __kayo_fn_free_path_fuel __k syms ctors edges k p = .ok __v := by
  rw [free_path_dispatch] at __h
  cases __r : __kayo_fn_free_path_fuel __k syms ctors edges k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem free_path_request_eval {ε : Type} (__k : Nat) (syms : (KayoMap String SymInfo)) (ctors : (KayoSet String)) (edges : (List (KoreSort × KoreSort))) (k : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_free_path (ε := ε) syms ctors edges k p) (runFuel kayo_free_path_step __k) =
      match __kayo_fn_free_path_fuel __k syms ctors edges k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_free_path KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, free_path_dispatch]
  cases __kayo_fn_free_path_fuel __k syms ctors edges k p <;> rfl

theorem free_path_request_run (__k : Nat) (syms : (KayoMap String SymInfo)) (ctors : (KayoSet String)) (edges : (List (KoreSort × KoreSort))) (k : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_free_path (ε := Empty) syms ctors edges k p) (runFuel kayo_free_path_step __k) = __kayo_fn_free_path_fuel __k syms ctors edges k p := by
  unfold KayoProg.run
  rw [free_path_request_eval]
  cases __kayo_fn_free_path_fuel __k syms ctors edges k p <;> rfl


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


end KayoSpec
