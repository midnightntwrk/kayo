module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem cd_undecided_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cd_undecided_fuel 0 th p = .timeout := rfl

theorem cd_undecided_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cd_undecided_step (__k + 1) (.call_cd_undecided th p) =
      tagOutcome kayo_cd_undecidedOut.ret_cd_undecided (KayoProg.run (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k) kayo_cd_undecidedOut.ret_cd_undecided

theorem cd_undecided_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cd_undecided_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k) := by
  unfold __kayo_fn_cd_undecided_fuel
  rw [cd_undecided_raw_succ]
  cases KayoProg.run (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k) <;> rfl

theorem cd_undecided_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cd_undecided_step __k (.call_cd_undecided th p) = tagOutcome kayo_cd_undecidedOut.ret_cd_undecided (__kayo_fn_cd_undecided_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cd_undecided_raw_succ, cd_undecided_succ]

theorem cd_undecided_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cd_undecidedOut)
    (__h : runFuel kayo_cd_undecided_step __k (.call_cd_undecided th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cd_undecided __v ∧ __kayo_fn_cd_undecided_fuel __k th p = .ok __v := by
  rw [cd_undecided_dispatch] at __h
  cases __r : __kayo_fn_cd_undecided_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cd_undecided_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cd_undecided (ε := ε) th p) (runFuel kayo_cd_undecided_step __k) =
      match __kayo_fn_cd_undecided_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cd_undecided KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cd_undecided_dispatch]
  cases __kayo_fn_cd_undecided_fuel __k th p <;> rfl

theorem cd_undecided_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cd_undecided (ε := Empty) th p) (runFuel kayo_cd_undecided_step __k) = __kayo_fn_cd_undecided_fuel __k th p := by
  unfold KayoProg.run
  rw [cd_undecided_request_eval]
  cases __kayo_fn_cd_undecided_fuel __k th p <;> rfl


theorem covers_zero (s : KoreSort) (branches : (List (List KorePattern))) :
    __kayo_fn_covers_fuel 0 s branches = .timeout := rfl

theorem covers_raw_succ (__k : Nat) (s : KoreSort) (branches : (List (List KorePattern))) :
    runFuel kayo_covers_step (__k + 1) (.call_covers s branches) =
      tagOutcome kayo_coversOut.ret_covers (KayoProg.run (__kayo_body_covers s branches) (runFuel kayo_covers_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_covers s branches) (runFuel kayo_covers_step __k) kayo_coversOut.ret_covers

theorem covers_succ (__k : Nat) (s : KoreSort) (branches : (List (List KorePattern))) :
    __kayo_fn_covers_fuel (__k + 1) s branches = KayoProg.run (__kayo_body_covers s branches) (runFuel kayo_covers_step __k) := by
  unfold __kayo_fn_covers_fuel
  rw [covers_raw_succ]
  cases KayoProg.run (__kayo_body_covers s branches) (runFuel kayo_covers_step __k) <;> rfl

theorem covers_dispatch (__k : Nat) (s : KoreSort) (branches : (List (List KorePattern))) :
    runFuel kayo_covers_step __k (.call_covers s branches) = tagOutcome kayo_coversOut.ret_covers (__kayo_fn_covers_fuel __k s branches) := by
  cases __k with
  | zero => rfl
  | succ k => rw [covers_raw_succ, covers_succ]

theorem covers_return_tag (__k : Nat) (s : KoreSort) (branches : (List (List KorePattern))) (__out : kayo_coversOut)
    (__h : runFuel kayo_covers_step __k (.call_covers s branches) = .ok __out) :
    ∃ __v : Bool, __out = .ret_covers __v ∧ __kayo_fn_covers_fuel __k s branches = .ok __v := by
  rw [covers_dispatch] at __h
  cases __r : __kayo_fn_covers_fuel __k s branches <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem covers_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (branches : (List (List KorePattern))) :
    KayoProg.eval (__kayo_req_covers (ε := ε) s branches) (runFuel kayo_covers_step __k) =
      match __kayo_fn_covers_fuel __k s branches with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_covers KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, covers_dispatch]
  cases __kayo_fn_covers_fuel __k s branches <;> rfl

theorem covers_request_run (__k : Nat) (s : KoreSort) (branches : (List (List KorePattern))) :
    KayoProg.run (__kayo_req_covers (ε := Empty) s branches) (runFuel kayo_covers_step __k) = __kayo_fn_covers_fuel __k s branches := by
  unfold KayoProg.run
  rw [covers_request_eval]
  cases __kayo_fn_covers_fuel __k s branches <;> rfl


theorem cn_term_vars_zero (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_cn_term_vars_fuel 0 p acc = .timeout := rfl

theorem cn_term_vars_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_cn_term_vars_step (__k + 1) (.call_cn_term_vars p acc) =
      tagOutcome kayo_cn_term_varsOut.ret_cn_term_vars (KayoProg.run (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k) kayo_cn_term_varsOut.ret_cn_term_vars

theorem cn_term_vars_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_cn_term_vars_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k) := by
  unfold __kayo_fn_cn_term_vars_fuel
  rw [cn_term_vars_raw_succ]
  cases KayoProg.run (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k) <;> rfl

theorem cn_term_vars_dispatch (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_cn_term_vars_step __k (.call_cn_term_vars p acc) = tagOutcome kayo_cn_term_varsOut.ret_cn_term_vars (__kayo_fn_cn_term_vars_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_term_vars_raw_succ, cn_term_vars_succ]

theorem cn_term_vars_return_tag (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) (__out : kayo_cn_term_varsOut)
    (__h : runFuel kayo_cn_term_vars_step __k (.call_cn_term_vars p acc) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_cn_term_vars __v ∧ __kayo_fn_cn_term_vars_fuel __k p acc = .ok __v := by
  rw [cn_term_vars_dispatch] at __h
  cases __r : __kayo_fn_cn_term_vars_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_term_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.eval (__kayo_req_cn_term_vars (ε := ε) p acc) (runFuel kayo_cn_term_vars_step __k) =
      match __kayo_fn_cn_term_vars_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_term_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_term_vars_dispatch]
  cases __kayo_fn_cn_term_vars_fuel __k p acc <;> rfl

theorem cn_term_vars_request_run (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.run (__kayo_req_cn_term_vars (ε := Empty) p acc) (runFuel kayo_cn_term_vars_step __k) = __kayo_fn_cn_term_vars_fuel __k p acc := by
  unfold KayoProg.run
  rw [cn_term_vars_request_eval]
  cases __kayo_fn_cn_term_vars_fuel __k p acc <;> rfl


theorem cn_hooked_in_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_hooked_in_fuel 0 th p = .timeout := rfl

theorem cn_hooked_in_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_hooked_in_step (__k + 1) (.call_cn_hooked_in th p) =
      tagOutcome kayo_cn_hooked_inOut.ret_cn_hooked_in (KayoProg.run (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k) kayo_cn_hooked_inOut.ret_cn_hooked_in

theorem cn_hooked_in_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_hooked_in_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k) := by
  unfold __kayo_fn_cn_hooked_in_fuel
  rw [cn_hooked_in_raw_succ]
  cases KayoProg.run (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k) <;> rfl

theorem cn_hooked_in_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_hooked_in_step __k (.call_cn_hooked_in th p) = tagOutcome kayo_cn_hooked_inOut.ret_cn_hooked_in (__kayo_fn_cn_hooked_in_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_hooked_in_raw_succ, cn_hooked_in_succ]

theorem cn_hooked_in_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cn_hooked_inOut)
    (__h : runFuel kayo_cn_hooked_in_step __k (.call_cn_hooked_in th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cn_hooked_in __v ∧ __kayo_fn_cn_hooked_in_fuel __k th p = .ok __v := by
  rw [cn_hooked_in_dispatch] at __h
  cases __r : __kayo_fn_cn_hooked_in_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_hooked_in_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cn_hooked_in (ε := ε) th p) (runFuel kayo_cn_hooked_in_step __k) =
      match __kayo_fn_cn_hooked_in_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_hooked_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_hooked_in_dispatch]
  cases __kayo_fn_cn_hooked_in_fuel __k th p <;> rfl

theorem cn_hooked_in_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cn_hooked_in (ε := Empty) th p) (runFuel kayo_cn_hooked_in_step __k) = __kayo_fn_cn_hooked_in_fuel __k th p := by
  unfold KayoProg.run
  rw [cn_hooked_in_request_eval]
  cases __kayo_fn_cn_hooked_in_fuel __k th p <;> rfl


theorem cn_starts_zero (th : Theory) (start : KorePattern) (ps : (List KorePattern)) (spare : Int) :
    __kayo_fn_cn_starts_fuel 0 th start ps spare = .timeout := rfl

theorem cn_starts_raw_succ (__k : Nat) (th : Theory) (start : KorePattern) (ps : (List KorePattern)) (spare : Int) :
    runFuel kayo_cn_starts_step (__k + 1) (.call_cn_starts th start ps spare) =
      tagOutcome kayo_cn_startsOut.ret_cn_starts (KayoProg.run (__kayo_body_cn_starts th start ps spare) (runFuel kayo_cn_starts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_starts th start ps spare) (runFuel kayo_cn_starts_step __k) kayo_cn_startsOut.ret_cn_starts

theorem cn_starts_succ (__k : Nat) (th : Theory) (start : KorePattern) (ps : (List KorePattern)) (spare : Int) :
    __kayo_fn_cn_starts_fuel (__k + 1) th start ps spare = KayoProg.run (__kayo_body_cn_starts th start ps spare) (runFuel kayo_cn_starts_step __k) := by
  unfold __kayo_fn_cn_starts_fuel
  rw [cn_starts_raw_succ]
  cases KayoProg.run (__kayo_body_cn_starts th start ps spare) (runFuel kayo_cn_starts_step __k) <;> rfl

theorem cn_starts_dispatch (__k : Nat) (th : Theory) (start : KorePattern) (ps : (List KorePattern)) (spare : Int) :
    runFuel kayo_cn_starts_step __k (.call_cn_starts th start ps spare) = tagOutcome kayo_cn_startsOut.ret_cn_starts (__kayo_fn_cn_starts_fuel __k th start ps spare) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_starts_raw_succ, cn_starts_succ]

theorem cn_starts_return_tag (__k : Nat) (th : Theory) (start : KorePattern) (ps : (List KorePattern)) (spare : Int) (__out : kayo_cn_startsOut)
    (__h : runFuel kayo_cn_starts_step __k (.call_cn_starts th start ps spare) = .ok __out) :
    ∃ __v : (Option (List CnState)), __out = .ret_cn_starts __v ∧ __kayo_fn_cn_starts_fuel __k th start ps spare = .ok __v := by
  rw [cn_starts_dispatch] at __h
  cases __r : __kayo_fn_cn_starts_fuel __k th start ps spare <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_starts_request_eval {ε : Type} (__k : Nat) (th : Theory) (start : KorePattern) (ps : (List KorePattern)) (spare : Int) :
    KayoProg.eval (__kayo_req_cn_starts (ε := ε) th start ps spare) (runFuel kayo_cn_starts_step __k) =
      match __kayo_fn_cn_starts_fuel __k th start ps spare with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_starts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_starts_dispatch]
  cases __kayo_fn_cn_starts_fuel __k th start ps spare <;> rfl

theorem cn_starts_request_run (__k : Nat) (th : Theory) (start : KorePattern) (ps : (List KorePattern)) (spare : Int) :
    KayoProg.run (__kayo_req_cn_starts (ε := Empty) th start ps spare) (runFuel kayo_cn_starts_step __k) = __kayo_fn_cn_starts_fuel __k th start ps spare := by
  unfold KayoProg.run
  rw [cn_starts_request_eval]
  cases __kayo_fn_cn_starts_fuel __k th start ps spare <;> rfl


end KayoSpec
