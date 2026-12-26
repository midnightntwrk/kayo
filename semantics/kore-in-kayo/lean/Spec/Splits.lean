module
public import Spec.Types
public import Spec.Ast
public import Spec.Theory
public import Spec.Matching
public import Spec.Values
public import Spec.Loose
public import Spec.Premises
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_add_told (p : KorePattern) (ps : (List KorePattern)) : Outcome (List KorePattern) :=
  ((if (__kayo_fn_has_pat ps p) then (pure ps) else (KayoBody.lift (__kayo_fn_sort_pats (ps ++ [p])))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_tested (th : Theory) (s : KoreSort) (raw : String) (t : KorePattern) : (Option (KorePattern × String)) :=
  (if (__kayo_fn_sort_hooked th s "BOOL.Bool") then (Option.some (t, raw)) else Option.none)
@[expose] def __kayo_fn_test_side (th : Theory) (q : KorePattern) : (Option (KorePattern × String)) :=
  (match q with | (KorePattern.Equals (KoreSort.App s ss) _ (KorePattern.Dv _ raw) t) => (__kayo_fn_tested th (KoreSort.App s ss) raw t) | (KorePattern.Equals (KoreSort.App s ss) _ t (KorePattern.Dv _ raw)) => (__kayo_fn_tested th (KoreSort.App s ss) raw t) | _ => Option.none)
def __kayo_fn_both_ways (th : Theory) (qs : (List (Int × KorePattern))) : Bool :=
  Id.run ((match qs with | ((n, p) :: [(m, q)]) => (if (n == m) then (let __k_scrut_0 := ((__kayo_fn_test_side th p), (__kayo_fn_test_side th q)); (match __k_scrut_0 with | ((Option.some (t, a)), (Option.some (u, b))) => (if (t == u) then (pure (a != b)) else pure false) | _ => (pure false))) else pure false) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_calledIn where
  | call_called (th : Theory) (p : KorePattern)
inductive kayo_calledOut where
  | ret_called : (Option KorePattern) → kayo_calledOut
abbrev __kayo_req_called {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_calledIn kayo_calledOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_called th p)) fun
    | .ret_called v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_called (th : Theory) (p : KorePattern) : KayoBody kayo_calledIn kayo_calledOut Empty (Option KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_if_0 ← (if (!(KayoMap.contains (th).eqns f)) then pure true else (KayoBody.lift (__kayo_fn_has_vars p))); if __k_if_0 then (pure Option.none) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_norm_list th MAX_FUEL ps)); (match __k_scrut_1 with | ((Evs.Vals vs), _) => (pure (Option.some (KorePattern.App (KoreApp.App f ss vs)))) | _ => (pure Option.none)))) | _ => (pure Option.none))
def kayo_called_body : kayo_calledIn → KayoBody kayo_calledIn kayo_calledOut Empty kayo_calledOut
  | .call_called th p => do let v ← __kayo_body_called th p; pure (.ret_called v)
def kayo_called_step (r : kayo_calledIn → Outcome kayo_calledOut) (s : kayo_calledIn) := (kayo_called_body s).run r
theorem kayo_called_fuel_mono : FuelMono (runFuel kayo_called_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_called_body)
def __kayo_fn_called_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_called_step fuel (.call_called th p) with
  | .ret_called v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_called := @__kayo_fn_called_fuel
def __kayo_fn_called (th : Theory) (p : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_called_fuel defaultFuel th p
end
def __kayo_fn_lesser (a : (Option (Int × KorePattern))) (n : Int) (q : KorePattern) : Outcome (Option (Int × KorePattern)) :=
  ((match a with | Option.none => (pure (Option.some (n, q))) | (Option.some (m, p)) => (do let __k_if_1 ← (if (decide (n < m)) then pure true else (if (n == m) then (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_pat_cmp q p)); pure (decide (__k_cmp_0 < (0 : Int)))) else pure false)); if __k_if_1 then (pure (Option.some (n, q))) else (pure a))) : KayoBody Unit Unit Empty (Option (Int × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_premise_children (p : KorePattern) : (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => ps | (KorePattern.And _ xs) => xs | (KorePattern.Equals _ _ x y) => [x, y] | (KorePattern.In _ _ x y) => [x, y] | (KorePattern.Ceil _ _ x) => [x] | (KorePattern.Not _ x) => [x] | _ => [])
@[expose] section
inductive kayo_equation_premiseIn where
  | call_equation_premise (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn)
  | call_first_stuck (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern))
  | call_stuck_below (th : Theory) (seen : (List KorePattern)) (p : KorePattern)
  | call_written_premise (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn)
inductive kayo_equation_premiseOut where
  | ret_equation_premise : (Option (Int × KorePattern)) → kayo_equation_premiseOut
  | ret_first_stuck : (Option KorePattern) → kayo_equation_premiseOut
  | ret_stuck_below : (Option KorePattern) → kayo_equation_premiseOut
  | ret_written_premise : (Option (Int × KorePattern)) → kayo_equation_premiseOut
abbrev __kayo_req_equation_premise {ε : Type} (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut ε (Option (Int × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_equation_premise th seen app e)) fun
    | .ret_equation_premise v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_first_stuck {ε : Type} (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_first_stuck th seen ps)) fun
    | .ret_first_stuck v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_stuck_below {ε : Type} (th : Theory) (seen : (List KorePattern)) (p : KorePattern) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_stuck_below th seen p)) fun
    | .ret_stuck_below v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_written_premise {ε : Type} (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut ε (Option (Int × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_written_premise th seen app e)) fun
    | .ret_written_premise v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_equation_premise (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut Empty (Option (Int × KorePattern)) :=
  (do let __k_scrut_0 ← ((__kayo_req_written_premise th seen app e)); (match __k_scrut_0 with | (Option.some q) => (pure (Option.some q)) | Option.none => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_loose_premise th app e)); (match __k_scrut_1 with | (Option.some (q, _)) => (do let __k_if_3 ← (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_assumed_truth th q)); pure (__k_cmp_2 == Option.none)); if __k_if_3 then (do let __k_lv_4 ← (pure e); (match __k_lv_4 with | Eqn.Eqn __k_cv_7 __k_cv_8 __k_cv_9 __k_cv_10 __k_cv_11 => (let p := __k_cv_7; (do let __k_arg_6 ← (do let __k_t1_5 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_t1_5, q)); pure (Option.some __k_arg_6))))) else (pure Option.none)) | Option.none => (pure Option.none)))))
def __kayo_body_first_stuck (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut Empty (Option KorePattern) :=
  (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc x => (match acc with | (Option.some _) => (pure acc) | Option.none => ((__kayo_req_stuck_below th seen x)))) __k_fi_1)
def __kayo_body_stuck_below (th : Theory) (seen : (List KorePattern)) (p : KorePattern) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut Empty (Option KorePattern) :=
  (do let __k_scrut_0 ← ((__kayo_req_first_stuck th seen (__kayo_fn_premise_children p))); (match __k_scrut_0 with | (Option.some q) => (pure (Option.some q)) | Option.none => (match p with | (KorePattern.App (KoreApp.App f _ _)) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_called th p)); (match __k_scrut_1 with | Option.none => (pure Option.none) | (Option.some app) => (do let __k_if_2 ← (if (__kayo_fn_has_pat seen app) then pure true else (pure (__kayo_fn_has_pat (th).residuals app))); if __k_if_2 then (pure Option.none) else (do let __k_scrut_6 ← (do let __k_fl_3 ← (pure (KayoMap.getOr (th).eqns f ([] : List Eqn))); let __k_fi_4 ← (pure Option.none); __k_fl_3.foldlM (fun acc e => (do let __k_scrut_5 ← ((__kayo_req_equation_premise th (seen ++ [app]) app e)); (match __k_scrut_5 with | (Option.some (n, q)) => (KayoBody.lift (__kayo_fn_lesser acc n q)) | Option.none => (pure acc)))) __k_fi_4); (match __k_scrut_6 with | (Option.some (_, q)) => (pure (Option.some q)) | Option.none => (pure Option.none)))))) | _ => (pure Option.none))))
def __kayo_body_written_premise (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : KayoBody kayo_equation_premiseIn kayo_equation_premiseOut Empty (Option (Int × KorePattern)) :=
  (do let __k_lv_0 ← (pure e); (match __k_lv_0 with | Eqn.Eqn __k_cv_15 __k_cv_16 __k_cv_17 __k_cv_18 __k_cv_19 => (let p := __k_cv_15; (let lhs := __k_cv_16; (let conds := __k_cv_17; (let rhs := __k_cv_18; (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_match_call th (__kayo_fn_empty_env ) lhs app)); (match __k_scrut_1 with | (Matches.Envs [env]) => (do let __k_if_2 ← (if (env).doubt then pure true else (pure ((env).loose != ([] : List String)))); if __k_if_2 then (pure Option.none) else (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_with_members th env conds)); (let full := __k_lv_3; (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_premise_of th full conds)); (match __k_scrut_4 with | (Option.some q) => (do let __k_if_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_assumed_truth th q)); pure (__k_cmp_5 == Option.none)); if __k_if_6 then (do let __k_arg_8 ← (do let __k_t1_7 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_t1_7, q)); pure (Option.some __k_arg_8)) else (pure Option.none)) | Option.none => (do let __k_scrut_12 ← (do let __k_fl_9 ← (KayoBody.lift (__kayo_fn_flat_conds conds)); let __k_fi_10 ← (pure Option.none); __k_fl_9.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_instantiate full c)); (__kayo_req_stuck_below th seen __k_arg_11)))) __k_fi_10); (match __k_scrut_12 with | (Option.some q) => (do let __k_arg_14 ← (do let __k_t1_13 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_t1_13, q)); pure (Option.some __k_arg_14)) | Option.none => (pure Option.none)))))))) | _ => (pure Option.none)))))))))
def kayo_equation_premise_body : kayo_equation_premiseIn → KayoBody kayo_equation_premiseIn kayo_equation_premiseOut Empty kayo_equation_premiseOut
  | .call_equation_premise th seen app e => do let v ← __kayo_body_equation_premise th seen app e; pure (.ret_equation_premise v)
  | .call_first_stuck th seen ps => do let v ← __kayo_body_first_stuck th seen ps; pure (.ret_first_stuck v)
  | .call_stuck_below th seen p => do let v ← __kayo_body_stuck_below th seen p; pure (.ret_stuck_below v)
  | .call_written_premise th seen app e => do let v ← __kayo_body_written_premise th seen app e; pure (.ret_written_premise v)
def kayo_equation_premise_step (r : kayo_equation_premiseIn → Outcome kayo_equation_premiseOut) (s : kayo_equation_premiseIn) := (kayo_equation_premise_body s).run r
theorem kayo_equation_premise_fuel_mono : FuelMono (runFuel kayo_equation_premise_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_equation_premise_body)
theorem kayo_equation_premise_step_eq (__r : kayo_equation_premiseIn → Outcome kayo_equation_premiseOut) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    kayo_equation_premise_step __r (.call_equation_premise th seen app e) =
      KayoProg.run (do let v ← __kayo_body_equation_premise th seen app e; pure (.ret_equation_premise v)) __r := rfl
abbrev kayo_first_stuckIn := kayo_equation_premiseIn
abbrev kayo_first_stuckOut := kayo_equation_premiseOut
abbrev kayo_first_stuck_step := kayo_equation_premise_step
theorem kayo_first_stuck_fuel_mono : FuelMono (runFuel kayo_first_stuck_step) := kayo_equation_premise_fuel_mono
theorem kayo_first_stuck_step_eq (__r : kayo_equation_premiseIn → Outcome kayo_equation_premiseOut) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) :
    kayo_first_stuck_step __r (.call_first_stuck th seen ps) =
      KayoProg.run (do let v ← __kayo_body_first_stuck th seen ps; pure (.ret_first_stuck v)) __r := rfl
abbrev kayo_stuck_belowIn := kayo_equation_premiseIn
abbrev kayo_stuck_belowOut := kayo_equation_premiseOut
abbrev kayo_stuck_below_step := kayo_equation_premise_step
theorem kayo_stuck_below_fuel_mono : FuelMono (runFuel kayo_stuck_below_step) := kayo_equation_premise_fuel_mono
theorem kayo_stuck_below_step_eq (__r : kayo_equation_premiseIn → Outcome kayo_equation_premiseOut) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) :
    kayo_stuck_below_step __r (.call_stuck_below th seen p) =
      KayoProg.run (do let v ← __kayo_body_stuck_below th seen p; pure (.ret_stuck_below v)) __r := rfl
abbrev kayo_written_premiseIn := kayo_equation_premiseIn
abbrev kayo_written_premiseOut := kayo_equation_premiseOut
abbrev kayo_written_premise_step := kayo_equation_premise_step
theorem kayo_written_premise_fuel_mono : FuelMono (runFuel kayo_written_premise_step) := kayo_equation_premise_fuel_mono
theorem kayo_written_premise_step_eq (__r : kayo_equation_premiseIn → Outcome kayo_equation_premiseOut) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    kayo_written_premise_step __r (.call_written_premise th seen app e) =
      KayoProg.run (do let v ← __kayo_body_written_premise th seen app e; pure (.ret_written_premise v)) __r := rfl
def __kayo_fn_equation_premise_fuel (fuel : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : Outcome (Option (Int × KorePattern)) := do
  match ← runFuel kayo_equation_premise_step fuel (.call_equation_premise th seen app e) with
  | .ret_equation_premise v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_equation_premise := @__kayo_fn_equation_premise_fuel
def __kayo_fn_equation_premise (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : Outcome (Option (Int × KorePattern)) := __kayo_fn_equation_premise_fuel defaultFuel th seen app e
def __kayo_fn_first_stuck_fuel (fuel : Nat) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_equation_premise_step fuel (.call_first_stuck th seen ps) with
  | .ret_first_stuck v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_first_stuck := @__kayo_fn_first_stuck_fuel
def __kayo_fn_first_stuck (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) : Outcome (Option KorePattern) := __kayo_fn_first_stuck_fuel defaultFuel th seen ps
def __kayo_fn_stuck_below_fuel (fuel : Nat) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_equation_premise_step fuel (.call_stuck_below th seen p) with
  | .ret_stuck_below v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_stuck_below := @__kayo_fn_stuck_below_fuel
def __kayo_fn_stuck_below (th : Theory) (seen : (List KorePattern)) (p : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_stuck_below_fuel defaultFuel th seen p
def __kayo_fn_written_premise_fuel (fuel : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : Outcome (Option (Int × KorePattern)) := do
  match ← runFuel kayo_equation_premise_step fuel (.call_written_premise th seen app e) with
  | .ret_written_premise v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_written_premise := @__kayo_fn_written_premise_fuel
def __kayo_fn_written_premise (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) : Outcome (Option (Int × KorePattern)) := __kayo_fn_written_premise_fuel defaultFuel th seen app e
end
@[expose] section
inductive kayo_two_way_callsIn where
  | call_two_way_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern))
inductive kayo_two_way_callsOut where
  | ret_two_way_calls : (List KorePattern) → kayo_two_way_callsOut
abbrev __kayo_req_two_way_calls {ε : Type} (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_two_way_callsIn kayo_two_way_callsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_two_way_calls th p acc)) fun
    | .ret_two_way_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_two_way_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_two_way_callsIn kayo_two_way_callsOut Empty (List KorePattern) :=
  (do let __k_lv_2 ← (do let __k_fl_0 ← (pure (__kayo_fn_premise_children p)); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun done x => ((__kayo_req_two_way_calls th x done))) __k_fi_1); (let inner := __k_lv_2; (do let __k_scrut_4 ← (do let __k_t2_3 ← (KayoBody.lift (__kayo_fn_called th p)); pure (p, __k_t2_3)); (match __k_scrut_4 with | ((KorePattern.App (KoreApp.App f _ _)), (Option.some app)) => (do let __k_if_10 ← (if (!(__kayo_fn_has_pat inner app)) then (do let __k_arg_9 ← (do let __k_fl_5 ← (pure (KayoMap.getOr (th).eqns f ([] : List Eqn))); let __k_fi_6 ← (pure ([] : List (Int × KorePattern))); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_equation_premise th [app] app e)); (match __k_scrut_8 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_6); pure (__kayo_fn_both_ways th __k_arg_9)) else pure false); if __k_if_10 then (pure (inner ++ [app])) else (pure inner)) | _ => (pure inner)))))
def kayo_two_way_calls_body : kayo_two_way_callsIn → KayoBody kayo_two_way_callsIn kayo_two_way_callsOut Empty kayo_two_way_callsOut
  | .call_two_way_calls th p acc => do let v ← __kayo_body_two_way_calls th p acc; pure (.ret_two_way_calls v)
def kayo_two_way_calls_step (r : kayo_two_way_callsIn → Outcome kayo_two_way_callsOut) (s : kayo_two_way_callsIn) := (kayo_two_way_calls_body s).run r
theorem kayo_two_way_calls_fuel_mono : FuelMono (runFuel kayo_two_way_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_two_way_calls_body)
def __kayo_fn_two_way_calls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_two_way_calls_step fuel (.call_two_way_calls th p acc) with
  | .ret_two_way_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_two_way_calls := @__kayo_fn_two_way_calls_fuel
def __kayo_fn_two_way_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_two_way_calls_fuel defaultFuel th p acc
end
@[expose] def __kayo_fn_holding_tests (th : Theory) (p : KorePattern) : Outcome Theory :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_two_way_calls th p ([] : List KorePattern))); (let calls := __k_lv_0; (if (decide ((UInt64.ofNat (calls).length) < (2 : UInt64))) then (pure th) else (pure ({ th with residuals := ((th).residuals ++ calls) } : Theory))))) : KayoBody Unit Unit Empty Theory).run (fun _ => .timeout)
@[expose] def __kayo_fn_parted (ps : (List KorePattern)) (s : KoreSort) (q : KorePattern) : Outcome ((List KorePattern) × (List KorePattern)) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_placed s q)); (let here := __k_lv_0; (do let __k_t1_1 ← (KayoBody.lift (__kayo_fn_add_told (KorePattern.Not s here) ps)); let __k_t2_4 ← (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_flatten_and here)); let __k_fi_3 ← (pure ps); __k_fl_2.foldlM (fun acc x => (KayoBody.lift (__kayo_fn_add_told x acc))) __k_fi_3); pure (__k_t1_1, __k_t2_4)))) : KayoBody Unit Unit Empty ((List KorePattern) × (List KorePattern))).run (fun _ => .timeout)
@[expose] def __kayo_fn_stuck_premise (th : Theory) (p : KorePattern) : Outcome (Option KorePattern) :=
  ((KayoBody.lift (__kayo_fn_stuck_below th ([] : List KorePattern) p)) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)

end KayoSpec
