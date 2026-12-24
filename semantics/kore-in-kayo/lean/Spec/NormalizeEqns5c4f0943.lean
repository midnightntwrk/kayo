module
public import Spec.Normalize

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem chain_junction_zero (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    __kayo_fn_chain_junction_fuel 0 conj s ps = .timeout := rfl

theorem chain_junction_raw_succ (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    runFuel kayo_chain_junction_step (__k + 1) (.call_chain_junction conj s ps) =
      tagOutcome kayo_chain_junctionOut.ret_chain_junction (KayoProg.run (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k) kayo_chain_junctionOut.ret_chain_junction

theorem chain_junction_succ (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    __kayo_fn_chain_junction_fuel (__k + 1) conj s ps = KayoProg.run (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k) := by
  unfold __kayo_fn_chain_junction_fuel
  rw [chain_junction_raw_succ]
  cases KayoProg.run (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k) <;> rfl

theorem chain_junction_dispatch (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    runFuel kayo_chain_junction_step __k (.call_chain_junction conj s ps) = tagOutcome kayo_chain_junctionOut.ret_chain_junction (__kayo_fn_chain_junction_fuel __k conj s ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [chain_junction_raw_succ, chain_junction_succ]

theorem chain_junction_return_tag (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) (__out : kayo_chain_junctionOut)
    (__h : runFuel kayo_chain_junction_step __k (.call_chain_junction conj s ps) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_chain_junction __v ∧ __kayo_fn_chain_junction_fuel __k conj s ps = .ok __v := by
  rw [chain_junction_dispatch] at __h
  cases __r : __kayo_fn_chain_junction_fuel __k conj s ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem chain_junction_request_eval {ε : Type} (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_chain_junction (ε := ε) conj s ps) (runFuel kayo_chain_junction_step __k) =
      match __kayo_fn_chain_junction_fuel __k conj s ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_chain_junction KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, chain_junction_dispatch]
  cases __kayo_fn_chain_junction_fuel __k conj s ps <;> rfl

theorem chain_junction_request_run (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_chain_junction (ε := Empty) conj s ps) (runFuel kayo_chain_junction_step __k) = __kayo_fn_chain_junction_fuel __k conj s ps := by
  unfold KayoProg.run
  rw [chain_junction_request_eval]
  cases __kayo_fn_chain_junction_fuel __k conj s ps <;> rfl


theorem chain_right_zero (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    __kayo_fn_chain_right_fuel 0 f ss ps = .timeout := rfl

theorem chain_right_raw_succ (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    runFuel kayo_chain_right_step (__k + 1) (.call_chain_right f ss ps) =
      tagOutcome kayo_chain_rightOut.ret_chain_right (KayoProg.run (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k) kayo_chain_rightOut.ret_chain_right

theorem chain_right_succ (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    __kayo_fn_chain_right_fuel (__k + 1) f ss ps = KayoProg.run (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k) := by
  unfold __kayo_fn_chain_right_fuel
  rw [chain_right_raw_succ]
  cases KayoProg.run (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k) <;> rfl

theorem chain_right_dispatch (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    runFuel kayo_chain_right_step __k (.call_chain_right f ss ps) = tagOutcome kayo_chain_rightOut.ret_chain_right (__kayo_fn_chain_right_fuel __k f ss ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [chain_right_raw_succ, chain_right_succ]

theorem chain_right_return_tag (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) (__out : kayo_chain_rightOut)
    (__h : runFuel kayo_chain_right_step __k (.call_chain_right f ss ps) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_chain_right __v ∧ __kayo_fn_chain_right_fuel __k f ss ps = .ok __v := by
  rw [chain_right_dispatch] at __h
  cases __r : __kayo_fn_chain_right_fuel __k f ss ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem chain_right_request_eval {ε : Type} (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_chain_right (ε := ε) f ss ps) (runFuel kayo_chain_right_step __k) =
      match __kayo_fn_chain_right_fuel __k f ss ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_chain_right KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, chain_right_dispatch]
  cases __kayo_fn_chain_right_fuel __k f ss ps <;> rfl

theorem chain_right_request_run (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_chain_right (ε := Empty) f ss ps) (runFuel kayo_chain_right_step __k) = __kayo_fn_chain_right_fuel __k f ss ps := by
  unfold KayoProg.run
  rw [chain_right_request_eval]
  cases __kayo_fn_chain_right_fuel __k f ss ps <;> rfl


theorem norm_pat_zero (p : KorePattern) :
    __kayo_fn_norm_pat_fuel 0 p = .timeout := rfl

theorem norm_pat_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_norm_pat_step (__k + 1) (.call_norm_pat p) =
      tagOutcome kayo_norm_patOut.ret_norm_pat (KayoProg.run (__kayo_body_norm_pat p) (runFuel kayo_norm_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_pat p) (runFuel kayo_norm_pat_step __k) kayo_norm_patOut.ret_norm_pat

theorem norm_pat_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_norm_pat_fuel (__k + 1) p = KayoProg.run (__kayo_body_norm_pat p) (runFuel kayo_norm_pat_step __k) := by
  unfold __kayo_fn_norm_pat_fuel
  rw [norm_pat_raw_succ]
  cases KayoProg.run (__kayo_body_norm_pat p) (runFuel kayo_norm_pat_step __k) <;> rfl

theorem norm_pat_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_norm_pat_step __k (.call_norm_pat p) = tagOutcome kayo_norm_patOut.ret_norm_pat (__kayo_fn_norm_pat_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_pat_raw_succ, norm_pat_succ]

theorem norm_pat_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_norm_patOut)
    (__h : runFuel kayo_norm_pat_step __k (.call_norm_pat p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_norm_pat __v ∧ __kayo_fn_norm_pat_fuel __k p = .ok __v := by
  rw [norm_pat_dispatch] at __h
  cases __r : __kayo_fn_norm_pat_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem norm_pat_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_norm_pat (ε := ε) p) (runFuel kayo_norm_pat_step __k) =
      match __kayo_fn_norm_pat_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_pat_dispatch]
  cases __kayo_fn_norm_pat_fuel __k p <;> rfl

theorem norm_pat_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_norm_pat (ε := Empty) p) (runFuel kayo_norm_pat_step __k) = __kayo_fn_norm_pat_fuel __k p := by
  unfold KayoProg.run
  rw [norm_pat_request_eval]
  cases __kayo_fn_norm_pat_fuel __k p <;> rfl


theorem norm_app_zero (a : KoreApp) :
    __kayo_fn_norm_app_fuel 0 a = .timeout := rfl

theorem norm_app_raw_succ (__k : Nat) (a : KoreApp) :
    runFuel kayo_norm_pat_step (__k + 1) (.call_norm_app a) =
      tagOutcome kayo_norm_patOut.ret_norm_app (KayoProg.run (__kayo_body_norm_app a) (runFuel kayo_norm_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_app a) (runFuel kayo_norm_pat_step __k) kayo_norm_patOut.ret_norm_app

theorem norm_app_succ (__k : Nat) (a : KoreApp) :
    __kayo_fn_norm_app_fuel (__k + 1) a = KayoProg.run (__kayo_body_norm_app a) (runFuel kayo_norm_pat_step __k) := by
  unfold __kayo_fn_norm_app_fuel
  rw [norm_app_raw_succ]
  cases KayoProg.run (__kayo_body_norm_app a) (runFuel kayo_norm_pat_step __k) <;> rfl

theorem norm_app_dispatch (__k : Nat) (a : KoreApp) :
    runFuel kayo_norm_pat_step __k (.call_norm_app a) = tagOutcome kayo_norm_patOut.ret_norm_app (__kayo_fn_norm_app_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_app_raw_succ, norm_app_succ]

theorem norm_app_return_tag (__k : Nat) (a : KoreApp) (__out : kayo_norm_patOut)
    (__h : runFuel kayo_norm_pat_step __k (.call_norm_app a) = .ok __out) :
    ∃ __v : KoreApp, __out = .ret_norm_app __v ∧ __kayo_fn_norm_app_fuel __k a = .ok __v := by
  rw [norm_app_dispatch] at __h
  cases __r : __kayo_fn_norm_app_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem norm_app_request_eval {ε : Type} (__k : Nat) (a : KoreApp) :
    KayoProg.eval (__kayo_req_norm_app (ε := ε) a) (runFuel kayo_norm_pat_step __k) =
      match __kayo_fn_norm_app_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_app KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_app_dispatch]
  cases __kayo_fn_norm_app_fuel __k a <;> rfl

theorem norm_app_request_run (__k : Nat) (a : KoreApp) :
    KayoProg.run (__kayo_req_norm_app (ε := Empty) a) (runFuel kayo_norm_pat_step __k) = __kayo_fn_norm_app_fuel __k a := by
  unfold KayoProg.run
  rw [norm_app_request_eval]
  cases __kayo_fn_norm_app_fuel __k a <;> rfl


theorem empty_chain_zero (p : KorePattern) :
    __kayo_fn_empty_chain_fuel 0 p = .timeout := rfl

theorem empty_chain_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_empty_chain_step (__k + 1) (.call_empty_chain p) =
      tagOutcome kayo_empty_chainOut.ret_empty_chain (KayoProg.run (__kayo_body_empty_chain p) (runFuel kayo_empty_chain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_empty_chain p) (runFuel kayo_empty_chain_step __k) kayo_empty_chainOut.ret_empty_chain

theorem empty_chain_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_empty_chain_fuel (__k + 1) p = KayoProg.run (__kayo_body_empty_chain p) (runFuel kayo_empty_chain_step __k) := by
  unfold __kayo_fn_empty_chain_fuel
  rw [empty_chain_raw_succ]
  cases KayoProg.run (__kayo_body_empty_chain p) (runFuel kayo_empty_chain_step __k) <;> rfl

theorem empty_chain_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_empty_chain_step __k (.call_empty_chain p) = tagOutcome kayo_empty_chainOut.ret_empty_chain (__kayo_fn_empty_chain_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [empty_chain_raw_succ, empty_chain_succ]

theorem empty_chain_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_empty_chainOut)
    (__h : runFuel kayo_empty_chain_step __k (.call_empty_chain p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_empty_chain __v ∧ __kayo_fn_empty_chain_fuel __k p = .ok __v := by
  rw [empty_chain_dispatch] at __h
  cases __r : __kayo_fn_empty_chain_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem empty_chain_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_empty_chain (ε := ε) p) (runFuel kayo_empty_chain_step __k) =
      match __kayo_fn_empty_chain_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_empty_chain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, empty_chain_dispatch]
  cases __kayo_fn_empty_chain_fuel __k p <;> rfl

theorem empty_chain_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_empty_chain (ε := Empty) p) (runFuel kayo_empty_chain_step __k) = __kayo_fn_empty_chain_fuel __k p := by
  unfold KayoProg.run
  rw [empty_chain_request_eval]
  cases __kayo_fn_empty_chain_fuel __k p <;> rfl


end KayoSpec
