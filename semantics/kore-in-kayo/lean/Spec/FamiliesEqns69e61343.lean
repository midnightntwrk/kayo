module
public import Spec.Families

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


end KayoSpec
