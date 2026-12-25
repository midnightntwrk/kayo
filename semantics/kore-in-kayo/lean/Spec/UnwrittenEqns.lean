module
public import Spec.Unwritten
public import Spec.BuiltinsBytesEqns
public import Spec.BuiltinsCollEqns
public import Spec.BuiltinsFloatEqns
public import Spec.BuiltinsIntEqns
public import Spec.BuiltinsScalarEqns
public import Spec.BuiltinsTextEqns
public import Spec.DomainEqns
public import Spec.FaultsEqns
public import Spec.HelpersEqns
public import Spec.HookViewsEqns
public import Spec.MintWidthEqns
public import Spec.NormalizeEqns
public import Spec.OverloadEqns
public import Spec.PrettyEqns
public import Spec.SignatureEqns
public import Spec.SymbolicEqns
public import Spec.TheoryEqns
public import Spec.ValidateEqns
public import Spec.ValuesEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem collapsed_zero (th : Theory) (lone : (List Lone)) (p : KorePattern) :
    __kayo_fn_collapsed_fuel 0 th lone p = .timeout := rfl

theorem collapsed_raw_succ (__k : Nat) (th : Theory) (lone : (List Lone)) (p : KorePattern) :
    runFuel kayo_collapsed_step (__k + 1) (.call_collapsed th lone p) =
      tagOutcome kayo_collapsedOut.ret_collapsed (KayoProg.run (__kayo_body_collapsed th lone p) (runFuel kayo_collapsed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collapsed th lone p) (runFuel kayo_collapsed_step __k) kayo_collapsedOut.ret_collapsed

theorem collapsed_succ (__k : Nat) (th : Theory) (lone : (List Lone)) (p : KorePattern) :
    __kayo_fn_collapsed_fuel (__k + 1) th lone p = KayoProg.run (__kayo_body_collapsed th lone p) (runFuel kayo_collapsed_step __k) := by
  unfold __kayo_fn_collapsed_fuel
  rw [collapsed_raw_succ]
  cases KayoProg.run (__kayo_body_collapsed th lone p) (runFuel kayo_collapsed_step __k) <;> rfl

theorem collapsed_dispatch (__k : Nat) (th : Theory) (lone : (List Lone)) (p : KorePattern) :
    runFuel kayo_collapsed_step __k (.call_collapsed th lone p) = tagOutcome kayo_collapsedOut.ret_collapsed (__kayo_fn_collapsed_fuel __k th lone p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collapsed_raw_succ, collapsed_succ]

theorem collapsed_return_tag (__k : Nat) (th : Theory) (lone : (List Lone)) (p : KorePattern) (__out : kayo_collapsedOut)
    (__h : runFuel kayo_collapsed_step __k (.call_collapsed th lone p) = .ok __out) :
    ∃ __v : (KorePattern × (List String)), __out = .ret_collapsed __v ∧ __kayo_fn_collapsed_fuel __k th lone p = .ok __v := by
  rw [collapsed_dispatch] at __h
  cases __r : __kayo_fn_collapsed_fuel __k th lone p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collapsed_request_eval {ε : Type} (__k : Nat) (th : Theory) (lone : (List Lone)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_collapsed (ε := ε) th lone p) (runFuel kayo_collapsed_step __k) =
      match __kayo_fn_collapsed_fuel __k th lone p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collapsed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collapsed_dispatch]
  cases __kayo_fn_collapsed_fuel __k th lone p <;> rfl

theorem collapsed_request_run (__k : Nat) (th : Theory) (lone : (List Lone)) (p : KorePattern) :
    KayoProg.run (__kayo_req_collapsed (ε := Empty) th lone p) (runFuel kayo_collapsed_step __k) = __kayo_fn_collapsed_fuel __k th lone p := by
  unfold KayoProg.run
  rw [collapsed_request_eval]
  cases __kayo_fn_collapsed_fuel __k th lone p <;> rfl


theorem filled_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_filled_fuel 0 th p = .timeout := rfl

theorem filled_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_filled_step (__k + 1) (.call_filled th p) =
      tagOutcome kayo_filledOut.ret_filled (KayoProg.run (__kayo_body_filled th p) (runFuel kayo_filled_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_filled th p) (runFuel kayo_filled_step __k) kayo_filledOut.ret_filled

theorem filled_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_filled_fuel (__k + 1) th p = KayoProg.run (__kayo_body_filled th p) (runFuel kayo_filled_step __k) := by
  unfold __kayo_fn_filled_fuel
  rw [filled_raw_succ]
  cases KayoProg.run (__kayo_body_filled th p) (runFuel kayo_filled_step __k) <;> rfl

theorem filled_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_filled_step __k (.call_filled th p) = tagOutcome kayo_filledOut.ret_filled (__kayo_fn_filled_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [filled_raw_succ, filled_succ]

theorem filled_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_filledOut)
    (__h : runFuel kayo_filled_step __k (.call_filled th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_filled __v ∧ __kayo_fn_filled_fuel __k th p = .ok __v := by
  rw [filled_dispatch] at __h
  cases __r : __kayo_fn_filled_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem filled_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_filled (ε := ε) th p) (runFuel kayo_filled_step __k) =
      match __kayo_fn_filled_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_filled KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, filled_dispatch]
  cases __kayo_fn_filled_fuel __k th p <;> rfl

theorem filled_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_filled (ε := Empty) th p) (runFuel kayo_filled_step __k) = __kayo_fn_filled_fuel __k th p := by
  unfold KayoProg.run
  rw [filled_request_eval]
  cases __kayo_fn_filled_fuel __k th p <;> rfl


theorem uw_mentions_zero (p : KorePattern) (v : KoreElemVar) :
    __kayo_fn_uw_mentions_fuel 0 p v = .timeout := rfl

theorem uw_mentions_raw_succ (__k : Nat) (p : KorePattern) (v : KoreElemVar) :
    runFuel kayo_uw_mentions_step (__k + 1) (.call_uw_mentions p v) =
      tagOutcome kayo_uw_mentionsOut.ret_uw_mentions (KayoProg.run (__kayo_body_uw_mentions p v) (runFuel kayo_uw_mentions_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_uw_mentions p v) (runFuel kayo_uw_mentions_step __k) kayo_uw_mentionsOut.ret_uw_mentions

theorem uw_mentions_succ (__k : Nat) (p : KorePattern) (v : KoreElemVar) :
    __kayo_fn_uw_mentions_fuel (__k + 1) p v = KayoProg.run (__kayo_body_uw_mentions p v) (runFuel kayo_uw_mentions_step __k) := by
  unfold __kayo_fn_uw_mentions_fuel
  rw [uw_mentions_raw_succ]
  cases KayoProg.run (__kayo_body_uw_mentions p v) (runFuel kayo_uw_mentions_step __k) <;> rfl

theorem uw_mentions_dispatch (__k : Nat) (p : KorePattern) (v : KoreElemVar) :
    runFuel kayo_uw_mentions_step __k (.call_uw_mentions p v) = tagOutcome kayo_uw_mentionsOut.ret_uw_mentions (__kayo_fn_uw_mentions_fuel __k p v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [uw_mentions_raw_succ, uw_mentions_succ]

theorem uw_mentions_return_tag (__k : Nat) (p : KorePattern) (v : KoreElemVar) (__out : kayo_uw_mentionsOut)
    (__h : runFuel kayo_uw_mentions_step __k (.call_uw_mentions p v) = .ok __out) :
    ∃ __v : Bool, __out = .ret_uw_mentions __v ∧ __kayo_fn_uw_mentions_fuel __k p v = .ok __v := by
  rw [uw_mentions_dispatch] at __h
  cases __r : __kayo_fn_uw_mentions_fuel __k p v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem uw_mentions_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (v : KoreElemVar) :
    KayoProg.eval (__kayo_req_uw_mentions (ε := ε) p v) (runFuel kayo_uw_mentions_step __k) =
      match __kayo_fn_uw_mentions_fuel __k p v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_uw_mentions KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, uw_mentions_dispatch]
  cases __kayo_fn_uw_mentions_fuel __k p v <;> rfl

theorem uw_mentions_request_run (__k : Nat) (p : KorePattern) (v : KoreElemVar) :
    KayoProg.run (__kayo_req_uw_mentions (ε := Empty) p v) (runFuel kayo_uw_mentions_step __k) = __kayo_fn_uw_mentions_fuel __k p v := by
  unfold KayoProg.run
  rw [uw_mentions_request_eval]
  cases __kayo_fn_uw_mentions_fuel __k p v <;> rfl


theorem uw_spread_zero (th : Theory) (ways : (List String)) (found : (List Lone)) :
    __kayo_fn_uw_spread_fuel 0 th ways found = .timeout := rfl

theorem uw_spread_raw_succ (__k : Nat) (th : Theory) (ways : (List String)) (found : (List Lone)) :
    runFuel kayo_uw_spread_step (__k + 1) (.call_uw_spread th ways found) =
      tagOutcome kayo_uw_spreadOut.ret_uw_spread (KayoProg.run (__kayo_body_uw_spread th ways found) (runFuel kayo_uw_spread_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_uw_spread th ways found) (runFuel kayo_uw_spread_step __k) kayo_uw_spreadOut.ret_uw_spread

theorem uw_spread_succ (__k : Nat) (th : Theory) (ways : (List String)) (found : (List Lone)) :
    __kayo_fn_uw_spread_fuel (__k + 1) th ways found = KayoProg.run (__kayo_body_uw_spread th ways found) (runFuel kayo_uw_spread_step __k) := by
  unfold __kayo_fn_uw_spread_fuel
  rw [uw_spread_raw_succ]
  cases KayoProg.run (__kayo_body_uw_spread th ways found) (runFuel kayo_uw_spread_step __k) <;> rfl

theorem uw_spread_dispatch (__k : Nat) (th : Theory) (ways : (List String)) (found : (List Lone)) :
    runFuel kayo_uw_spread_step __k (.call_uw_spread th ways found) = tagOutcome kayo_uw_spreadOut.ret_uw_spread (__kayo_fn_uw_spread_fuel __k th ways found) := by
  cases __k with
  | zero => rfl
  | succ k => rw [uw_spread_raw_succ, uw_spread_succ]

theorem uw_spread_return_tag (__k : Nat) (th : Theory) (ways : (List String)) (found : (List Lone)) (__out : kayo_uw_spreadOut)
    (__h : runFuel kayo_uw_spread_step __k (.call_uw_spread th ways found) = .ok __out) :
    ∃ __v : (List Lone), __out = .ret_uw_spread __v ∧ __kayo_fn_uw_spread_fuel __k th ways found = .ok __v := by
  rw [uw_spread_dispatch] at __h
  cases __r : __kayo_fn_uw_spread_fuel __k th ways found <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem uw_spread_request_eval {ε : Type} (__k : Nat) (th : Theory) (ways : (List String)) (found : (List Lone)) :
    KayoProg.eval (__kayo_req_uw_spread (ε := ε) th ways found) (runFuel kayo_uw_spread_step __k) =
      match __kayo_fn_uw_spread_fuel __k th ways found with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_uw_spread KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, uw_spread_dispatch]
  cases __kayo_fn_uw_spread_fuel __k th ways found <;> rfl

theorem uw_spread_request_run (__k : Nat) (th : Theory) (ways : (List String)) (found : (List Lone)) :
    KayoProg.run (__kayo_req_uw_spread (ε := Empty) th ways found) (runFuel kayo_uw_spread_step __k) = __kayo_fn_uw_spread_fuel __k th ways found := by
  unfold KayoProg.run
  rw [uw_spread_request_eval]
  cases __kayo_fn_uw_spread_fuel __k th ways found <;> rfl


theorem renamed_zero (names : (KayoMap String KorePattern)) (p : KorePattern) :
    __kayo_fn_renamed_fuel 0 names p = .timeout := rfl

theorem renamed_raw_succ (__k : Nat) (names : (KayoMap String KorePattern)) (p : KorePattern) :
    runFuel kayo_renamed_step (__k + 1) (.call_renamed names p) =
      tagOutcome kayo_renamedOut.ret_renamed (KayoProg.run (__kayo_body_renamed names p) (runFuel kayo_renamed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_renamed names p) (runFuel kayo_renamed_step __k) kayo_renamedOut.ret_renamed

theorem renamed_succ (__k : Nat) (names : (KayoMap String KorePattern)) (p : KorePattern) :
    __kayo_fn_renamed_fuel (__k + 1) names p = KayoProg.run (__kayo_body_renamed names p) (runFuel kayo_renamed_step __k) := by
  unfold __kayo_fn_renamed_fuel
  rw [renamed_raw_succ]
  cases KayoProg.run (__kayo_body_renamed names p) (runFuel kayo_renamed_step __k) <;> rfl

theorem renamed_dispatch (__k : Nat) (names : (KayoMap String KorePattern)) (p : KorePattern) :
    runFuel kayo_renamed_step __k (.call_renamed names p) = tagOutcome kayo_renamedOut.ret_renamed (__kayo_fn_renamed_fuel __k names p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [renamed_raw_succ, renamed_succ]

theorem renamed_return_tag (__k : Nat) (names : (KayoMap String KorePattern)) (p : KorePattern) (__out : kayo_renamedOut)
    (__h : runFuel kayo_renamed_step __k (.call_renamed names p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_renamed __v ∧ __kayo_fn_renamed_fuel __k names p = .ok __v := by
  rw [renamed_dispatch] at __h
  cases __r : __kayo_fn_renamed_fuel __k names p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem renamed_request_eval {ε : Type} (__k : Nat) (names : (KayoMap String KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_renamed (ε := ε) names p) (runFuel kayo_renamed_step __k) =
      match __kayo_fn_renamed_fuel __k names p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_renamed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, renamed_dispatch]
  cases __kayo_fn_renamed_fuel __k names p <;> rfl

theorem renamed_request_run (__k : Nat) (names : (KayoMap String KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_renamed (ε := Empty) names p) (runFuel kayo_renamed_step __k) = __kayo_fn_renamed_fuel __k names p := by
  unfold KayoProg.run
  rw [renamed_request_eval]
  cases __kayo_fn_renamed_fuel __k names p <;> rfl


end KayoSpec
