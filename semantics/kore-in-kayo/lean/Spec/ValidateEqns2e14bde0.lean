module
public import Spec.Validate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem free_vars_zero (p : KorePattern) :
    __kayo_fn_free_vars_fuel 0 p = .timeout := rfl

theorem free_vars_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_free_vars_step (__k + 1) (.call_free_vars p) =
      tagOutcome kayo_free_varsOut.ret_free_vars (KayoProg.run (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k) kayo_free_varsOut.ret_free_vars

theorem free_vars_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_free_vars_fuel (__k + 1) p = KayoProg.run (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k) := by
  unfold __kayo_fn_free_vars_fuel
  rw [free_vars_raw_succ]
  cases KayoProg.run (__kayo_body_free_vars p) (runFuel kayo_free_vars_step __k) <;> rfl

theorem free_vars_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_free_vars_step __k (.call_free_vars p) = tagOutcome kayo_free_varsOut.ret_free_vars (__kayo_fn_free_vars_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [free_vars_raw_succ, free_vars_succ]

theorem free_vars_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_free_varsOut)
    (__h : runFuel kayo_free_vars_step __k (.call_free_vars p) = .ok __out) :
    ∃ __v : (List (String × KoreSort)), __out = .ret_free_vars __v ∧ __kayo_fn_free_vars_fuel __k p = .ok __v := by
  rw [free_vars_dispatch] at __h
  cases __r : __kayo_fn_free_vars_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem free_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_free_vars (ε := ε) p) (runFuel kayo_free_vars_step __k) =
      match __kayo_fn_free_vars_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_free_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, free_vars_dispatch]
  cases __kayo_fn_free_vars_fuel __k p <;> rfl

theorem free_vars_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_free_vars (ε := Empty) p) (runFuel kayo_free_vars_step __k) = __kayo_fn_free_vars_fuel __k p := by
  unfold KayoProg.run
  rw [free_vars_request_eval]
  cases __kayo_fn_free_vars_fuel __k p <;> rfl


theorem zip_fits_zero (args : (List PSort)) (ts : (List KoreSort)) :
    __kayo_fn_zip_fits_fuel 0 args ts = .timeout := rfl

theorem zip_fits_raw_succ (__k : Nat) (args : (List PSort)) (ts : (List KoreSort)) :
    runFuel kayo_zip_fits_step (__k + 1) (.call_zip_fits args ts) =
      tagOutcome kayo_zip_fitsOut.ret_zip_fits (KayoProg.run (__kayo_body_zip_fits args ts) (runFuel kayo_zip_fits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_zip_fits args ts) (runFuel kayo_zip_fits_step __k) kayo_zip_fitsOut.ret_zip_fits

theorem zip_fits_succ (__k : Nat) (args : (List PSort)) (ts : (List KoreSort)) :
    __kayo_fn_zip_fits_fuel (__k + 1) args ts = KayoProg.run (__kayo_body_zip_fits args ts) (runFuel kayo_zip_fits_step __k) := by
  unfold __kayo_fn_zip_fits_fuel
  rw [zip_fits_raw_succ]
  cases KayoProg.run (__kayo_body_zip_fits args ts) (runFuel kayo_zip_fits_step __k) <;> rfl

theorem zip_fits_dispatch (__k : Nat) (args : (List PSort)) (ts : (List KoreSort)) :
    runFuel kayo_zip_fits_step __k (.call_zip_fits args ts) = tagOutcome kayo_zip_fitsOut.ret_zip_fits (__kayo_fn_zip_fits_fuel __k args ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [zip_fits_raw_succ, zip_fits_succ]

theorem zip_fits_return_tag (__k : Nat) (args : (List PSort)) (ts : (List KoreSort)) (__out : kayo_zip_fitsOut)
    (__h : runFuel kayo_zip_fits_step __k (.call_zip_fits args ts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_zip_fits __v ∧ __kayo_fn_zip_fits_fuel __k args ts = .ok __v := by
  rw [zip_fits_dispatch] at __h
  cases __r : __kayo_fn_zip_fits_fuel __k args ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem zip_fits_request_eval {ε : Type} (__k : Nat) (args : (List PSort)) (ts : (List KoreSort)) :
    KayoProg.eval (__kayo_req_zip_fits (ε := ε) args ts) (runFuel kayo_zip_fits_step __k) =
      match __kayo_fn_zip_fits_fuel __k args ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_zip_fits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, zip_fits_dispatch]
  cases __kayo_fn_zip_fits_fuel __k args ts <;> rfl

theorem zip_fits_request_run (__k : Nat) (args : (List PSort)) (ts : (List KoreSort)) :
    KayoProg.run (__kayo_req_zip_fits (ε := Empty) args ts) (runFuel kayo_zip_fits_step __k) = __kayo_fn_zip_fits_fuel __k args ts := by
  unfold KayoProg.run
  rw [zip_fits_request_eval]
  cases __kayo_fn_zip_fits_fuel __k args ts <;> rfl


theorem infer_zero (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) :
    __kayo_fn_infer_fuel 0 sig params p dir = .timeout := rfl

theorem infer_raw_succ (__k : Nat) (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) :
    runFuel kayo_infer_step (__k + 1) (.call_infer sig params p dir) =
      tagOutcome kayo_inferOut.ret_infer (KayoProg.run (__kayo_body_infer sig params p dir) (runFuel kayo_infer_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer sig params p dir) (runFuel kayo_infer_step __k) kayo_inferOut.ret_infer

theorem infer_succ (__k : Nat) (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) :
    __kayo_fn_infer_fuel (__k + 1) sig params p dir = KayoProg.run (__kayo_body_infer sig params p dir) (runFuel kayo_infer_step __k) := by
  unfold __kayo_fn_infer_fuel
  rw [infer_raw_succ]
  cases KayoProg.run (__kayo_body_infer sig params p dir) (runFuel kayo_infer_step __k) <;> rfl

theorem infer_dispatch (__k : Nat) (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) :
    runFuel kayo_infer_step __k (.call_infer sig params p dir) = tagOutcome kayo_inferOut.ret_infer (__kayo_fn_infer_fuel __k sig params p dir) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_raw_succ, infer_succ]

theorem infer_return_tag (__k : Nat) (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) (__out : kayo_inferOut)
    (__h : runFuel kayo_infer_step __k (.call_infer sig params p dir) = .ok __out) :
    ∃ __v : PSort, __out = .ret_infer __v ∧ __kayo_fn_infer_fuel __k sig params p dir = .ok __v := by
  rw [infer_dispatch] at __h
  cases __r : __kayo_fn_infer_fuel __k sig params p dir <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_request_eval {ε : Type} (__k : Nat) (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) :
    KayoProg.eval (__kayo_req_infer (ε := ε) sig params p dir) (runFuel kayo_infer_step __k) =
      match __kayo_fn_infer_fuel __k sig params p dir with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_dispatch]
  cases __kayo_fn_infer_fuel __k sig params p dir <;> rfl

theorem infer_request_run (__k : Nat) (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) :
    KayoProg.run (__kayo_req_infer (ε := Empty) sig params p dir) (runFuel kayo_infer_step __k) = __kayo_fn_infer_fuel __k sig params p dir := by
  unfold KayoProg.run
  rw [infer_request_eval]
  cases __kayo_fn_infer_fuel __k sig params p dir <;> rfl


theorem every_node_ok_zero (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    __kayo_fn_every_node_ok_fuel 0 sorts syms params p = .timeout := rfl

theorem every_node_ok_raw_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    runFuel kayo_every_node_ok_step (__k + 1) (.call_every_node_ok sorts syms params p) =
      tagOutcome kayo_every_node_okOut.ret_every_node_ok (KayoProg.run (__kayo_body_every_node_ok sorts syms params p) (runFuel kayo_every_node_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_every_node_ok sorts syms params p) (runFuel kayo_every_node_ok_step __k) kayo_every_node_okOut.ret_every_node_ok

theorem every_node_ok_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    __kayo_fn_every_node_ok_fuel (__k + 1) sorts syms params p = KayoProg.run (__kayo_body_every_node_ok sorts syms params p) (runFuel kayo_every_node_ok_step __k) := by
  unfold __kayo_fn_every_node_ok_fuel
  rw [every_node_ok_raw_succ]
  cases KayoProg.run (__kayo_body_every_node_ok sorts syms params p) (runFuel kayo_every_node_ok_step __k) <;> rfl

theorem every_node_ok_dispatch (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    runFuel kayo_every_node_ok_step __k (.call_every_node_ok sorts syms params p) = tagOutcome kayo_every_node_okOut.ret_every_node_ok (__kayo_fn_every_node_ok_fuel __k sorts syms params p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [every_node_ok_raw_succ, every_node_ok_succ]

theorem every_node_ok_return_tag (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) (__out : kayo_every_node_okOut)
    (__h : runFuel kayo_every_node_ok_step __k (.call_every_node_ok sorts syms params p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_every_node_ok __v ∧ __kayo_fn_every_node_ok_fuel __k sorts syms params p = .ok __v := by
  rw [every_node_ok_dispatch] at __h
  cases __r : __kayo_fn_every_node_ok_fuel __k sorts syms params p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem every_node_ok_request_eval {ε : Type} (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_every_node_ok (ε := ε) sorts syms params p) (runFuel kayo_every_node_ok_step __k) =
      match __kayo_fn_every_node_ok_fuel __k sorts syms params p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_every_node_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, every_node_ok_dispatch]
  cases __kayo_fn_every_node_ok_fuel __k sorts syms params p <;> rfl

theorem every_node_ok_request_run (__k : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_every_node_ok (ε := Empty) sorts syms params p) (runFuel kayo_every_node_ok_step __k) = __kayo_fn_every_node_ok_fuel __k sorts syms params p := by
  unfold KayoProg.run
  rw [every_node_ok_request_eval]
  cases __kayo_fn_every_node_ok_fuel __k sorts syms params p <;> rfl


end KayoSpec
