module
public import Spec.Types
public import Spec.Ast
public import Spec.Theory
public import Spec.Matching
public import Spec.Signature
public import Spec.Values
public import Spec.Premises

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_plain_args (ps : (List KorePattern)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc p => (if acc then (match p with | (KorePattern.ElemVar _) => (pure true) | _ => (pure false)) else pure false)) __k_fi_1) : Id Bool)
def __kayo_fn_within (p : KorePattern) (whole : KorePattern) : Bool :=
  Id.run ((if (p == whole) then pure true else (let __k_scrut_0 := (p, whole); (match __k_scrut_0 with | (_, (KorePattern.Top _)) => (pure true) | (_, (KorePattern.ElemVar _)) => (pure true) | ((KorePattern.App (KoreApp.App f fs _)), (KorePattern.App (KoreApp.App g gs ys))) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_1 then (pure (ys != ([] : List KorePattern))) else pure false); if __k_sc_2 then (pure (__kayo_fn_plain_args ys)) else pure false) | _ => (pure false)))) : Id Bool)
def __kayo_fn_covered (covers : (List (List KorePattern))) (live : (List KorePattern)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure covers); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc c => (if acc then pure true else (do let __k_fl_2 ← (pure c); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun all g => (if all then (do let __k_fl_4 ← (pure live); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b r => (if b then pure true else (pure (__kayo_fn_within g r)))) __k_fi_5) else pure false)) __k_fi_3))) __k_fi_1) : Id Bool)
def __kayo_fn_free_term (syms : (KayoMap String SymInfo)) (f : String) : (Option KorePattern) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] args _)) => (do let __k_arg_6 ← (do let __k_ca_5 ← (do let __k_ca_4 ← (do let __k_fl_1 ← (pure args); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (pure (__fold_acc_0 ++ [(KorePattern.ElemVar (KoreElemVar.ElemVar "X" a))])))) __k_fi_2); pure (KoreApp.App f ([] : List KoreSort) __k_ca_4)); pure (KorePattern.App __k_ca_5)); pure (Option.some __k_arg_6)) | _ => (pure Option.none))) : Id (Option KorePattern))
def __kayo_fn_marked_cover (th : Theory) (s : KoreSort) : KayoRes (List (List KorePattern)) :=
  (do let __k_if_6 ← (do let __k_fl_0 ← (pure (th).subsorts); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let up := __k_p2_5; (if acc then pure true else (pure (up == s)))))))) __k_fi_1); if __k_if_6 then (pure ([] : List (List KorePattern))) else (do let __k_lv_17 ← (do let __k_fl_7 ← (do let __k_fl_9 ← (pure ((th).syms).entries); let __k_fi_10 ← (pure ([] : List String)); __k_fl_9.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_11 ← (pure __fold_el_1); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let k := __k_p1_12; (pure (__fold_acc_0 ++ [k])))))) __k_fi_10); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun __fold_acc_2 __fold_el_3 => (let f := __fold_el_3; (do let __k_if_16 ← (if (KayoSet.contains (th).ctors f) then (let __k_scrut_15 := (KayoMap.get (th).syms f); (match __k_scrut_15 with | (Option.some (SymInfo.Sym _ _ r)) => (pure (r == s)) | Option.none => (pure false))) else pure false); if __k_if_16 then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2)))) __k_fi_8); (let made := __k_lv_17; (if (made == ([] : List String)) then (pure ([] : List (List KorePattern))) else (do let __k_el_22 ← (do let __k_fl_18 ← (pure made); let __k_fi_19 ← (pure ([] : List KorePattern)); __k_fl_18.foldlM (fun __fold_acc_4 __fold_el_5 => (let f := __fold_el_5; (let __k_scrut_21 := (__kayo_fn_free_term (th).syms f); (match __k_scrut_21 with | (Option.some __fm_val_6) => (pure (__fold_acc_4 ++ [__fm_val_6])) | Option.none => (pure __fold_acc_4))))) __k_fi_19); pure [__k_el_22])))))
def __kayo_fn_gives_none (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.Bottom _) => (pure true) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KorePattern.Bottom _) => (pure true) | _ => (pure false)))) __k_fi_1) | _ => (pure false)) : Id Bool)
def __kayo_fn_region (e : Eqn) : Outcome (Option (Int × KorePattern)) :=
  ((match e with | (Eqn.Eqn p (KorePattern.App (KoreApp.App _ _ [l])) conds rhs []) => (if (!(__kayo_fn_gives_none rhs)) then (pure Option.none) else (do let __k_scrut_1 ← (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_flat_conds conds)); pure (l, __k_t2_0)); (match __k_scrut_1 with | (_, []) => (do let __k_arg_3 ← (do let __k_t1_2 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_t1_2, l)); pure (Option.some __k_arg_3)) | ((KorePattern.ElemVar _), [c]) => (let __k_scrut_4 := (__kayo_fn_member_term l c); (match __k_scrut_4 with | (Option.some t) => (do let __k_arg_6 ← (do let __k_t1_5 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_t1_5, t)); pure (Option.some __k_arg_6)) | Option.none => (pure Option.none))) | _ => (pure Option.none)))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (Int × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_meets (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (Option Bool) :=
  ((do let __k_if_0 ← (if (__kayo_fn_within a b) then pure true else (pure (__kayo_fn_within b a))); if __k_if_0 then (pure (Option.some true)) else (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_apart th a b)); if __k_if_1 then (pure (Option.some false)) else (pure Option.none))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_standing_regions (th : Theory) (rs : (List (Int × KorePattern))) : Outcome (Option (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_22 := (__k_lv_3).1; let __k_p2_23 := (__k_lv_3).2; (let n := __k_p1_22; (let r := __k_p2_23; (match acc with | Option.none => (pure acc) | (Option.some done) => (do let __k_lv_15 ← (do let __k_fl_4 ← (do let __k_fl_6 ← (pure rs); let __k_fi_7 ← (pure ([] : List (Int × KorePattern))); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_8 ← (pure __fold_el_1); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let m := __k_p1_9; (if (decide (m < n)) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))))) __k_fi_7); let __k_fi_5 ← (pure ([] : List (Option Bool))); __k_fl_4.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_11 ← (pure __fold_el_3); (let __k_p1_13 := (__k_lv_11).1; let __k_p2_14 := (__k_lv_11).2; (let q := __k_p2_14; (do let __k_e_12 ← (KayoBody.lift (__kayo_fn_meets th q r)); pure (__fold_acc_2 ++ [__k_e_12])))))) __k_fi_5); (let above := __k_lv_15; (do let __k_if_18 ← (do let __k_fl_16 ← (pure above); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun b m => (if b then pure true else (pure (m == (Option.some true))))) __k_fi_17); if __k_if_18 then (pure acc) else (do let __k_if_21 ← (do let __k_fl_19 ← (pure above); let __k_fi_20 ← (pure false); __k_fl_19.foldlM (fun b m => (if b then pure true else (pure (m == Option.none)))) __k_fi_20); if __k_if_21 then (pure Option.none) else (pure (Option.some (done ++ [r])))))))))))))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_disjuncts_m8carriersIn where
  | call_disjuncts_m8carriers (p : KorePattern)
inductive kayo_disjuncts_m8carriersOut where
  | ret_disjuncts_m8carriers : (List KorePattern) → kayo_disjuncts_m8carriersOut
abbrev __kayo_req_disjuncts_m8carriers {ε : Type} (p : KorePattern) : KayoBody kayo_disjuncts_m8carriersIn kayo_disjuncts_m8carriersOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_disjuncts_m8carriers p)) fun
    | .ret_disjuncts_m8carriers v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_disjuncts_m8carriers (p : KorePattern) : KayoBody kayo_disjuncts_m8carriersIn kayo_disjuncts_m8carriersOut Empty (List KorePattern) :=
  (match p with | (KorePattern.Or _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_disjuncts_m8carriers x)); pure (acc ++ __k_b_2))) __k_fi_1) | (KorePattern.Exists _ _ x) => ((__kayo_req_disjuncts_m8carriers x)) | (KorePattern.Bottom _) => (pure ([] : List KorePattern)) | _ => (pure [p]))
def kayo_disjuncts_m8carriers_body : kayo_disjuncts_m8carriersIn → KayoBody kayo_disjuncts_m8carriersIn kayo_disjuncts_m8carriersOut Empty kayo_disjuncts_m8carriersOut
  | .call_disjuncts_m8carriers p => do let v ← __kayo_body_disjuncts_m8carriers p; pure (.ret_disjuncts_m8carriers v)
def kayo_disjuncts_m8carriers_step (r : kayo_disjuncts_m8carriersIn → Outcome kayo_disjuncts_m8carriersOut) (s : kayo_disjuncts_m8carriersIn) := (kayo_disjuncts_m8carriers_body s).run r
theorem kayo_disjuncts_m8carriers_fuel_mono : FuelMono (runFuel kayo_disjuncts_m8carriers_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_disjuncts_m8carriers_body)
def __kayo_fn_disjuncts_m8carriers_fuel (fuel : Nat) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_disjuncts_m8carriers_step fuel (.call_disjuncts_m8carriers p) with
  | .ret_disjuncts_m8carriers v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_disjuncts_m8carriers := @__kayo_fn_disjuncts_m8carriers_fuel
def __kayo_fn_disjuncts_m8carriers (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_disjuncts_m8carriers_fuel defaultFuel p
end
def __kayo_fn_written_covers (th : Theory) (s : KoreSort) : Outcome (List (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure ([] : List (List KorePattern))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_scrut_6 ← (match x with | (KoreSentence.Axiom _ (KorePattern.Or t xs) attrs) => (do let __k_if_4 ← (if (t == s) then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_3)) else pure false); if __k_if_4 then (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_disjuncts_m8carriers (KorePattern.Or t xs))); pure (Option.some __k_arg_5)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_6 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List (List KorePattern))).run (fun _ => .timeout)
@[expose] def __kayo_fn_emptied_call (th : Theory) (eqs : (List Eqn)) (app : KorePattern) : Outcome (Option KorePattern) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure eqs); let __k_fi_1 ← (pure ([] : List (Int × KorePattern))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_region e)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let rs := __k_lv_4; (match app with | (KorePattern.App (KoreApp.App f _ [x])) => (do let __k_if_9 ← (do let __k_sc_8 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (KayoSet.contains (th).total f) then pure true else (pure (KayoMap.contains (th).hooks f))); if __k_sc_5 then pure true else (KayoBody.lift (__kayo_fn_has_vars x))); if __k_sc_6 then pure true else (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_one_value th x)); pure (!__k_nb_7))); if __k_sc_8 then pure true else (pure ((UInt64.ofNat (rs).length) != (UInt64.ofNat (eqs).length)))); if __k_if_9 then (pure Option.none) else (do let __k_scrut_14 ← (do let __k_t1_10 ← (KayoBody.lift (__kayo_fn_standing_regions th rs)); let __k_t2_13 ← (do let __k_t1_11 ← (KayoBody.lift (__kayo_fn_result_in (th).syms x)); let __k_t2_12 ← (KayoBody.lift (__kayo_fn_result_in (th).syms app)); pure (__k_t1_11, __k_t2_12)); pure (__k_t1_10, __k_t2_13)); (match __k_scrut_14 with | ((Option.some live), ((Option.some d), (Option.some s))) => (do let __k_if_16 ← (do let __k_arg_15 ← (KayoBody.lift (__kayo_fn_written_covers th d)); pure (__kayo_fn_covered __k_arg_15 live)); if __k_if_16 then (pure (Option.some (KorePattern.Bottom s))) else (do let __k_if_19 ← (do let __k_nb_18 ← (do let __k_arg_17 ← (KayoLift.kLift (__kayo_fn_marked_cover th d)); pure (__kayo_fn_covered __k_arg_17 live)); pure (!__k_nb_18)); if __k_if_19 then (pure (Option.some app)) else (let __k_scrut_20 := (__kayo_fn_reading th "constructor-attribute-meaning"); (match __k_scrut_20 with | Option.none => (pure Option.none) | (Option.some v) => (if (v == "constructors-unless-equated") then (pure (Option.some (KorePattern.Bottom s))) else (pure (Option.some app))))))) | _ => (pure Option.none)))) | _ => (pure Option.none)))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_elem_varsIn where
  | call_elem_vars (p : KorePattern)
inductive kayo_elem_varsOut where
  | ret_elem_vars : (List KoreElemVar) → kayo_elem_varsOut
abbrev __kayo_req_elem_vars {ε : Type} (p : KorePattern) : KayoBody kayo_elem_varsIn kayo_elem_varsOut ε (List KoreElemVar) :=
  KayoBody.bind (KayoBody.request (.call_elem_vars p)) fun
    | .ret_elem_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elem_vars (p : KorePattern) : KayoBody kayo_elem_varsIn kayo_elem_varsOut Empty (List KoreElemVar) :=
  (match p with | (KorePattern.ElemVar v) => (pure [v]) | (KorePattern.Exists _ v x) => (do let __k_fl_0 ← ((__kayo_req_elem_vars x)); let __k_fi_1 ← (pure ([] : List KoreElemVar)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let w := __fold_el_1; (if (w != v) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) | _ => (do let __k_fl_3 ← (pure (__kayo_fn_direct_children p)); let __k_fi_4 ← (pure ([] : List KoreElemVar)); __k_fl_3.foldlM (fun acc x => (do let __k_b_5 ← ((__kayo_req_elem_vars x)); pure (acc ++ __k_b_5))) __k_fi_4))
def kayo_elem_vars_body : kayo_elem_varsIn → KayoBody kayo_elem_varsIn kayo_elem_varsOut Empty kayo_elem_varsOut
  | .call_elem_vars p => do let v ← __kayo_body_elem_vars p; pure (.ret_elem_vars v)
def kayo_elem_vars_step (r : kayo_elem_varsIn → Outcome kayo_elem_varsOut) (s : kayo_elem_varsIn) := (kayo_elem_vars_body s).run r
theorem kayo_elem_vars_fuel_mono : FuelMono (runFuel kayo_elem_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elem_vars_body)
def __kayo_fn_elem_vars_fuel (fuel : Nat) (p : KorePattern) : Outcome (List KoreElemVar) := do
  match ← runFuel kayo_elem_vars_step fuel (.call_elem_vars p) with
  | .ret_elem_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elem_vars := @__kayo_fn_elem_vars_fuel
def __kayo_fn_elem_vars (p : KorePattern) : Outcome (List KoreElemVar) := __kayo_fn_elem_vars_fuel defaultFuel p
end
@[expose] section
inductive kayo_bare_bodyIn where
  | call_bare_body (p : KorePattern)
inductive kayo_bare_bodyOut where
  | ret_bare_body : KorePattern → kayo_bare_bodyOut
abbrev __kayo_req_bare_body {ε : Type} (p : KorePattern) : KayoBody kayo_bare_bodyIn kayo_bare_bodyOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_bare_body p)) fun
    | .ret_bare_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bare_body (p : KorePattern) : KayoBody kayo_bare_bodyIn kayo_bare_bodyOut Empty KorePattern :=
  (match p with | (KorePattern.Exists _ v x) => (do let __k_if_2 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_elem_vars x)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc w => (if acc then pure true else (pure (w == v)))) __k_fi_1); if __k_if_2 then (pure p) else ((__kayo_req_bare_body x))) | _ => (pure p))
def kayo_bare_body_body : kayo_bare_bodyIn → KayoBody kayo_bare_bodyIn kayo_bare_bodyOut Empty kayo_bare_bodyOut
  | .call_bare_body p => do let v ← __kayo_body_bare_body p; pure (.ret_bare_body v)
def kayo_bare_body_step (r : kayo_bare_bodyIn → Outcome kayo_bare_bodyOut) (s : kayo_bare_bodyIn) := (kayo_bare_body_body s).run r
theorem kayo_bare_body_fuel_mono : FuelMono (runFuel kayo_bare_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bare_body_body)
def __kayo_fn_bare_body_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_bare_body_step fuel (.call_bare_body p) with
  | .ret_bare_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bare_body := @__kayo_fn_bare_body_fuel
def __kayo_fn_bare_body (p : KorePattern) : Outcome KorePattern := __kayo_fn_bare_body_fuel defaultFuel p
end
def __kayo_fn_carrier (th : Theory) (s : KoreSort) : Outcome (Option (List KorePattern)) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_written_covers th s)); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc c => (do let __k_if_8 ← (do let __k_nb_7 ← (do let __k_fl_2 ← (pure c); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun all g => (do let __k_sc_6 ← (do let __k_sc_5 ← (if all then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars g)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_one_value th g)) else pure false); if __k_sc_6 then (pure ((__kayo_fn_direct_children g) == ([] : List KorePattern))) else pure false)) __k_fi_3); pure (!__k_nb_7)); if __k_if_8 then (pure acc) else (match acc with | (Option.some best) => (if (decide ((UInt64.ofNat (best).length) <= (UInt64.ofNat (c).length))) then (pure acc) else (pure (Option.some c))) | Option.none => (pure (Option.some c))))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_each_valueIn where
  | call_each_value (th : Theory) (r : Rule)
inductive kayo_each_valueOut where
  | ret_each_value : (List Rule) → kayo_each_valueOut
abbrev __kayo_req_each_value {ε : Type} (th : Theory) (r : Rule) : KayoBody kayo_each_valueIn kayo_each_valueOut ε (List Rule) :=
  KayoBody.bind (KayoBody.request (.call_each_value th r)) fun
    | .ret_each_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_each_value (th : Theory) (r : Rule) : KayoBody kayo_each_valueIn kayo_each_valueOut Empty (List Rule) :=
  (do let __k_lv_0 ← (pure r); (match __k_lv_0 with | Rule.Rule __k_cv_23 __k_cv_24 __k_cv_25 __k_cv_26 __k_cv_27 __k_cv_28 => (let p := __k_cv_23; (let l := __k_cv_24; (let cs := __k_cv_25; (let x := __k_cv_26; (let ps := __k_cv_27; (let w := __k_cv_28; (do let __k_lv_4 ← (do let __k_fl_1 ← (pure ((cs ++ ps) ++ [l])); let __k_fi_2 ← (pure ([] : List KoreElemVar)); __k_fl_1.foldlM (fun acc q => (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_elem_vars q)); pure (acc ++ __k_b_3))) __k_fi_2); (let read := __k_lv_4; (do let __k_lv_12 ← (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_elem_vars x)); let __k_fi_6 ← (pure ([] : List KoreElemVar)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (do let __k_if_11 ← (do let __k_nb_10 ← (do let __k_fl_8 ← (pure read); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc u => (if acc then pure true else (pure (u == v)))) __k_fi_9); pure (!__k_nb_10)); if __k_if_11 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_6); (let free := __k_lv_12; (match free with | ((KoreElemVar.ElemVar n s) :: _) => (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_carrier th s)); (match __k_scrut_13 with | (Option.some vs) => (do let __k_fl_14 ← (pure vs); let __k_fi_15 ← (pure ([] : List Rule)); __k_fl_14.foldlM (fun acc v => (do let __k_b_22 ← (do let __k_arg_21 ← (do let __k_ca_20 ← (do let __k_arg_19 ← (do let __k_arg_18 ← (do let __k_sf_17 ← (do let __k_k_16 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_16 v)); pure ({ (__kayo_fn_empty_env ) with terms := __k_sf_17 } : Env)); KayoBody.lift (__kayo_fn_subst_env __k_arg_18 x)); KayoBody.lift (__kayo_fn_bare_body __k_arg_19)); pure (Rule.Rule p l cs __k_ca_20 ps w)); (__kayo_req_each_value th __k_arg_21)); pure (acc ++ __k_b_22))) __k_fi_15) | Option.none => (pure [r]))) | [] => (pure [r]))))))))))))))
def kayo_each_value_body : kayo_each_valueIn → KayoBody kayo_each_valueIn kayo_each_valueOut Empty kayo_each_valueOut
  | .call_each_value th r => do let v ← __kayo_body_each_value th r; pure (.ret_each_value v)
def kayo_each_value_step (r : kayo_each_valueIn → Outcome kayo_each_valueOut) (s : kayo_each_valueIn) := (kayo_each_value_body s).run r
theorem kayo_each_value_fuel_mono : FuelMono (runFuel kayo_each_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_each_value_body)
def __kayo_fn_each_value_fuel (fuel : Nat) (th : Theory) (r : Rule) : Outcome (List Rule) := do
  match ← runFuel kayo_each_value_step fuel (.call_each_value th r) with
  | .ret_each_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_each_value := @__kayo_fn_each_value_fuel
def __kayo_fn_each_value (th : Theory) (r : Rule) : Outcome (List Rule) := __kayo_fn_each_value_fuel defaultFuel th r
end
def __kayo_fn_counts_read (th : Theory) : Bool :=
  Id.run ((if ((__kayo_fn_reading th "functional-attribute-meaning") == (Option.some "functional-axiom")) then (pure ((__kayo_fn_reading th "constructor-term-value-count") == (Option.some "one-value"))) else pure false) : Id Bool)
def __kayo_fn_written_equal (th : Theory) (f : String) (v : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App g _ _)) r) attrs) => (do let __k_sc_2 ← (if (g == f) then (pure (r == v)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_3)) else pure false) | (KoreSentence.Axiom _ (KorePattern.Equals _ _ l (KorePattern.App (KoreApp.App g _ _))) attrs) => (do let __k_sc_4 ← (if (g == f) then (pure (l == v)) else pure false); if __k_sc_4 then (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_5)) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_whole_value (th : Theory) (l : KorePattern) : Outcome KorePattern :=
  ((match l with | (KorePattern.App (KoreApp.App f fs xs)) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then pure true else (pure (xs == ([] : List KorePattern)))); if __k_sc_0 then pure true else (pure (!(__kayo_fn_plain_args xs)))); if __k_if_1 then (pure l) else (do let __k_fl_2 ← (pure (KayoMap.getOr (th).eqns f ([] : List Eqn))); let __k_fi_3 ← (pure l); __k_fl_2.foldlM (fun acc e => (match e with | (Eqn.Eqn _ (KorePattern.App (KoreApp.App _ gs ys)) [] v []) => (do let __k_if_9 ← (do let __k_sc_8 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if (acc == l) then (pure (gs == fs)) else pure false); if __k_sc_4 then (pure (__kayo_fn_plain_args ys)) else pure false); if __k_sc_5 then (pure ((UInt64.ofNat ((__kayo_fn_unique_pats ys)).length) == (UInt64.ofNat (ys).length))) else pure false); if __k_sc_6 then (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_has_vars v)); pure (!__k_nb_7)) else pure false); if __k_sc_8 then (if (__kayo_fn_counts_read th) then pure true else (KayoBody.lift (__kayo_fn_written_equal th f v))) else pure false); if __k_if_9 then (pure v) else (pure acc)) | _ => (pure acc))) __k_fi_3)) | _ => (pure l)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_whole_left (th : Theory) (r : Rule) : Outcome Rule :=
  ((match r with | (Rule.Rule p l [] x [] w) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_has_vars x)); if __k_if_0 then (pure r) else (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_whole_value th l)); pure (Rule.Rule p __k_ca_1 ([] : List KorePattern) x ([] : List KorePattern) w))) | _ => (pure r)) : KayoBody Unit Unit Empty Rule).run (fun _ => .timeout)
@[expose] def __kayo_fn_valued_rules (th : Theory) : Outcome Theory :=
  ((do let __k_sf_4 ← (do let __k_fl_0 ← (pure (th).rules); let __k_fi_1 ← (pure ([] : List Rule)); __k_fl_0.foldlM (fun acc r => (do let __k_b_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_whole_left th r)); KayoBody.lift (__kayo_fn_each_value th __k_arg_2)); pure (acc ++ __k_b_3))) __k_fi_1); pure ({ th with rules := __k_sf_4 } : Theory)) : KayoBody Unit Unit Empty Theory).run (fun _ => .timeout)

end KayoSpec
