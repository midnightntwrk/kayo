module
public import Spec.LooseCmp
public import Spec.LooseCanon
public import Spec.Matching
public import Spec.Premises
public import Spec.Endform

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_coll_unit_simpIn where
  | call_coll_unit_simp (th : Theory) (p : KorePattern)
inductive kayo_coll_unit_simpOut where
  | ret_coll_unit_simp : KorePattern → kayo_coll_unit_simpOut
abbrev __kayo_req_coll_unit_simp {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_coll_unit_simpIn kayo_coll_unit_simpOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_coll_unit_simp th p)) fun
    | .ret_coll_unit_simp v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_coll_unit_simp (th : Theory) (p : KorePattern) : KayoBody kayo_coll_unit_simpIn kayo_coll_unit_simpOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_lv_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_coll_unit_simp th x)); pure (Option.some __k_item_3))))); (let xs := __k_lv_4; (let __k_scrut_5 := ((KayoMap.get (th).coll_syms f), xs); (match __k_scrut_5 with | ((Option.some (Coll.Coll _ u _ k)), (a :: [b])) => (if (f == k) then (if (a == (KorePattern.App (KoreApp.App u ([] : List KoreSort) ([] : List KorePattern)))) then (pure b) else (if (b == (KorePattern.App (KoreApp.App u ([] : List KoreSort) ([] : List KorePattern)))) then (pure a) else (pure (KorePattern.App (KoreApp.App f fs xs))))) else (pure (KorePattern.App (KoreApp.App f fs xs)))) | _ => (pure (KorePattern.App (KoreApp.App f fs xs))))))) | _ => (pure p))
def kayo_coll_unit_simp_body : kayo_coll_unit_simpIn → KayoBody kayo_coll_unit_simpIn kayo_coll_unit_simpOut Empty kayo_coll_unit_simpOut
  | .call_coll_unit_simp th p => do let v ← __kayo_body_coll_unit_simp th p; pure (.ret_coll_unit_simp v)
def kayo_coll_unit_simp_step (r : kayo_coll_unit_simpIn → Outcome kayo_coll_unit_simpOut) (s : kayo_coll_unit_simpIn) := (kayo_coll_unit_simp_body s).run r
theorem kayo_coll_unit_simp_fuel_mono : FuelMono (runFuel kayo_coll_unit_simp_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_coll_unit_simp_body)
def __kayo_fn_coll_unit_simp_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_coll_unit_simp_step fuel (.call_coll_unit_simp th p) with
  | .ret_coll_unit_simp v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_unit_simp := @__kayo_fn_coll_unit_simp_fuel
def __kayo_fn_coll_unit_simp (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_coll_unit_simp_fuel defaultFuel th p
end
def __kayo_fn_both (s : KoreSort) (p : KorePattern) (q : KorePattern) : Outcome KorePattern :=
  ((do let __k_ca_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_sort_pats [p, q])); pure (KorePattern.And s __k_ca_0)); pure (KorePattern.Ceil s (KoreSort.Var PLACE) __k_ca_1)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_met_m5loose (th : Theory) (s : KoreSort) (l : KorePattern) (t : KorePattern) : Outcome (Option (List KorePattern)) :=
  ((do let __k_if_1 ← (if (l == t) then pure true else (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_same_value th l t)); pure (__k_cmp_0 == (Option.some true)))); if __k_if_1 then (pure (Option.some ([] : List KorePattern))) else (do let __k_if_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_names_one th l)); if __k_sc_2 then (KayoBody.lift (__kayo_fn_names_one th t)) else pure false); if __k_sc_3 then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_same_value th l t)); pure (__k_cmp_4 != (Option.some false))) else pure false); if __k_if_5 then (do let __k_arg_7 ← (do let __k_el_6 ← (KayoBody.lift (__kayo_fn_both s l t)); pure [__k_el_6]); pure (Option.some __k_arg_7)) else (pure Option.none))) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_open_vars_m5looseIn where
  | call_open_vars_m5loose (p : KorePattern) (acc : (List KoreElemVar))
inductive kayo_open_vars_m5looseOut where
  | ret_open_vars_m5loose : (List KoreElemVar) → kayo_open_vars_m5looseOut
abbrev __kayo_req_open_vars_m5loose {ε : Type} (p : KorePattern) (acc : (List KoreElemVar)) : KayoBody kayo_open_vars_m5looseIn kayo_open_vars_m5looseOut ε (List KoreElemVar) :=
  KayoBody.bind (KayoBody.request (.call_open_vars_m5loose p acc)) fun
    | .ret_open_vars_m5loose v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_open_vars_m5loose (p : KorePattern) (acc : (List KoreElemVar)) : KayoBody kayo_open_vars_m5looseIn kayo_open_vars_m5looseOut Empty (List KoreElemVar) :=
  (match p with | (KorePattern.ElemVar v) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure acc); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun b u => (if b then pure true else (pure (u == v)))) __k_fi_1); if __k_if_2 then (pure acc) else (pure (acc ++ [v]))) | _ => (do let __k_fl_3 ← (pure (__kayo_fn_direct_children p)); let __k_fi_4 ← (pure acc); __k_fl_3.foldlM (fun done x => ((__kayo_req_open_vars_m5loose x done))) __k_fi_4))
def kayo_open_vars_m5loose_body : kayo_open_vars_m5looseIn → KayoBody kayo_open_vars_m5looseIn kayo_open_vars_m5looseOut Empty kayo_open_vars_m5looseOut
  | .call_open_vars_m5loose p acc => do let v ← __kayo_body_open_vars_m5loose p acc; pure (.ret_open_vars_m5loose v)
def kayo_open_vars_m5loose_step (r : kayo_open_vars_m5looseIn → Outcome kayo_open_vars_m5looseOut) (s : kayo_open_vars_m5looseIn) := (kayo_open_vars_m5loose_body s).run r
theorem kayo_open_vars_m5loose_fuel_mono : FuelMono (runFuel kayo_open_vars_m5loose_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_open_vars_m5loose_body)
def __kayo_fn_open_vars_m5loose_fuel (fuel : Nat) (p : KorePattern) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := do
  match ← runFuel kayo_open_vars_m5loose_step fuel (.call_open_vars_m5loose p acc) with
  | .ret_open_vars_m5loose v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_open_vars_m5loose := @__kayo_fn_open_vars_m5loose_fuel
def __kayo_fn_open_vars_m5loose (p : KorePattern) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := __kayo_fn_open_vars_m5loose_fuel defaultFuel p acc
end
def __kayo_fn_plain_term (p : KorePattern) : Outcome Bool :=
  ((do let __k_sc_2 ← (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (match x with | (KorePattern.ElemVar _) => (pure true) | _ => (pure false)) else pure false)) __k_fi_1); if __k_sc_2 then (do let __k_cmp_4 ← (do let __k_l_3 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose p ([] : List KoreElemVar))); pure (UInt64.ofNat (__k_l_3).length)); pure (__k_cmp_4 == (UInt64.ofNat ((__kayo_fn_direct_children p)).length))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_at_sort (s : KoreSort) (c : KorePattern) : KorePattern :=
  (match c with | (KorePattern.Equals a _ x y) => (KorePattern.Equals a s x y) | (KorePattern.In a _ x y) => (KorePattern.In a s x y) | _ => c)
def __kayo_fn_some_instance (s : KoreSort) (l : KorePattern) (t : KorePattern) (cs : (List KorePattern)) : Outcome KorePattern :=
  ((do let __k_lv_6 ← (do let __k_arg_5 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_sort_pats [l, t])); let __k_b_4 ← (do let __k_fl_1 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let c := __fold_el_1; (pure (Option.some (__kayo_fn_at_sort s c)))))); pure (__k_a_0 ++ __k_b_4)); KayoBody.lift (__kayo_fn_right_chain s __k_arg_5)); (let body := __k_lv_6; (do let __k_ca_9 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose l ([] : List KoreElemVar))); KayoBody.lift (__kayo_fn_bound_over s __k_arg_7 body)); KayoBody.lift (__kayo_fn_alpha_form __k_arg_8)); pure (KorePattern.Ceil s (KoreSort.Var PLACE) __k_ca_9)))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_pair_atoms (th : Theory) (w : Walk) (firsts : (List (KorePattern × KorePattern))) (l : KorePattern) (t : KorePattern) : Outcome (Option (List KorePattern)) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_result_in (th).syms t)); (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some s) => (do let __k_if_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_vars l)); pure (!__k_nb_1)); if __k_if_2 then (KayoBody.lift (__kayo_fn_met_m5loose th s l t)) else (do let __k_if_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_plain_term l)); pure (!__k_nb_3)); if __k_if_4 then (do let __k_if_9 ← (if ((w).conds == ([] : List KorePattern)) then pure true else (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose (KorePattern.And s (w).conds) ([] : List KoreElemVar))); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc v => (if acc then (do let __k_fl_7 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose l ([] : List KoreElemVar))); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun b u => (if b then pure true else (pure (u == v)))) __k_fi_8) else pure false)) __k_fi_6)); if __k_if_9 then (do let __k_arg_11 ← (do let __k_el_10 ← (KayoBody.lift (__kayo_fn_some_instance s l t (w).conds)); pure [__k_el_10]); pure (Option.some __k_arg_11)) else (pure Option.none)) else (do let __k_scrut_17 ← (do let __k_fl_12 ← (pure firsts); kayoFilterMapGather (β := (KorePattern × KorePattern)) __k_fl_12 (fun __fold_el_1 => (do let __k_lv_14 ← (pure __fold_el_1); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let m := __k_p1_15; (pure (if (m == l) then Option.some __fold_el_1 else Option.none))))))); (match __k_scrut_17 with | ((_, u) :: _) => (KayoBody.lift (__kayo_fn_met_m5loose th s u t)) | [] => (if ((w).conds == ([] : List KorePattern)) then (pure (Option.some ([] : List KorePattern))) else (do let __k_if_22 ← (do let __k_fl_18 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose (KorePattern.And s (w).conds) ([] : List KoreElemVar))); let __k_fi_19 ← (pure true); __k_fl_18.foldlM (fun acc v => (if acc then (do let __k_fl_20 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose l ([] : List KoreElemVar))); let __k_fi_21 ← (pure false); __k_fl_20.foldlM (fun b u => (if b then pure true else (pure (u == v)))) __k_fi_21) else pure false)) __k_fi_19); if __k_if_22 then (do let __k_arg_24 ← (do let __k_el_23 ← (KayoBody.lift (__kayo_fn_some_instance s l t (w).conds)); pure [__k_el_23]); pure (Option.some __k_arg_24)) else (pure Option.none))))))))) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_atoms_of (th : Theory) (w : Walk) : Outcome (Option (List KorePattern)) :=
  ((do let __k_lv_9 ← (do let __k_fl_0 ← (pure (w).pairs); kayoFilterMapGather (β := (KorePattern × KorePattern)) __k_fl_0 (fun __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let l := __k_p1_7; (let t := __k_p2_8; (do let __k_item_6 ← (do let __k_t1_5 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_subst_env (w).env l)); KayoBody.lift (__kayo_fn_subst_env (w).env __k_arg_3)); KayoBody.lift (__kayo_fn_coll_unit_simp th __k_arg_4)); pure (__k_t1_5, t)); pure (Option.some __k_item_6)))))))); (let pairs := __k_lv_9; (do let __k_lv_16 ← (do let __k_fl_10 ← (pure pairs); kayoFilterMapGather (β := (KorePattern × KorePattern)) __k_fl_10 (fun __fold_el_3 => (do let __k_lv_12 ← (pure __fold_el_3); (let __k_p1_14 := (__k_lv_12).1; let __k_p2_15 := (__k_lv_12).2; (let l := __k_p1_14; (do let __k_keep_13 ← (KayoBody.lift (__kayo_fn_has_vars l)); pure (if __k_keep_13 then Option.some __fold_el_3 else Option.none))))))); (let «open» := __k_lv_16; (do let __k_if_17 ← (if ((w).conds != ([] : List KorePattern)) then (pure ((UInt64.ofNat («open»).length) != (1 : UInt64))) else pure false); if __k_if_17 then (pure Option.none) else (do let __k_lv_29 ← (do let __k_fl_18 ← (pure pairs); let __k_fi_19 ← (pure (([] : List (KorePattern × KorePattern)), (Option.some ([] : List KorePattern)))); __k_fl_18.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_20 ← (pure __fold_acc); (let __k_p1_27 := (__k_lv_20).1; let __k_p2_28 := (__k_lv_20).2; (let seen := __k_p1_27; (let acc := __k_p2_28; (do let __k_lv_21 ← (pure __fold_elem); (let __k_p1_25 := (__k_lv_21).1; let __k_p2_26 := (__k_lv_21).2; (let l := __k_p1_25; (let t := __k_p2_26; (do let __k_t2_24 ← (do let __k_scrut_23 ← (do let __k_t2_22 ← (KayoBody.lift (__kayo_fn_pair_atoms th w seen l t)); pure (acc, __k_t2_22)); (match __k_scrut_23 with | ((Option.some done), (Option.some more)) => (pure (Option.some (done ++ more))) | _ => (pure Option.none))); pure ((seen ++ [(l, t)]), __k_t2_24))))))))))) __k_fi_19); (let __k_p1_30 := (__k_lv_29).1; let __k_p2_31 := (__k_lv_29).2; (let made := __k_p2_31; (pure made))))))))) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_loneIn where
  | call_lone («given» : (List KoreElemVar)) (c : KorePattern)
inductive kayo_loneOut where
  | ret_lone : (List KorePattern) → kayo_loneOut
abbrev __kayo_req_lone {ε : Type} («given» : (List KoreElemVar)) (c : KorePattern) : KayoBody kayo_loneIn kayo_loneOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_lone «given» c)) fun
    | .ret_lone v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lone («given» : (List KoreElemVar)) (c : KorePattern) : KayoBody kayo_loneIn kayo_loneOut Empty (List KorePattern) :=
  (match c with | (KorePattern.Top _) => (pure ([] : List KorePattern)) | (KorePattern.Or _ (x :: [(KorePattern.Bottom _)])) => (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and x)); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc y => (do let __k_b_2 ← ((__kayo_req_lone «given» y)); pure (acc ++ __k_b_2))) __k_fi_1) | (KorePattern.Exists _ v x) => (do let __k_if_5 ← (do let __k_fl_3 ← (pure «given»); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc u => (if acc then pure true else (pure (u == v)))) __k_fi_4); if __k_if_5 then (pure [c]) else (do let __k_fl_6 ← (KayoBody.lift (__kayo_fn_flatten_and x)); let __k_fi_7 ← (pure ([] : List KorePattern)); __k_fl_6.foldlM (fun acc y => (do let __k_b_8 ← ((__kayo_req_lone «given» y)); pure (acc ++ __k_b_8))) __k_fi_7)) | _ => (pure [c]))
def kayo_lone_body : kayo_loneIn → KayoBody kayo_loneIn kayo_loneOut Empty kayo_loneOut
  | .call_lone «given» c => do let v ← __kayo_body_lone «given» c; pure (.ret_lone v)
def kayo_lone_step (r : kayo_loneIn → Outcome kayo_loneOut) (s : kayo_loneIn) := (kayo_lone_body s).run r
theorem kayo_lone_fuel_mono : FuelMono (runFuel kayo_lone_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lone_body)
def __kayo_fn_lone_fuel (fuel : Nat) («given» : (List KoreElemVar)) (c : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_lone_step fuel (.call_lone «given» c) with
  | .ret_lone v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lone := @__kayo_fn_lone_fuel
def __kayo_fn_lone («given» : (List KoreElemVar)) (c : KorePattern) : Outcome (List KorePattern) := __kayo_fn_lone_fuel defaultFuel «given» c
end
@[expose] section
inductive kayo_callsIn where
  | call_calls (th : Theory) (p : KorePattern)
inductive kayo_callsOut where
  | ret_calls : Bool → kayo_callsOut
abbrev __kayo_req_calls {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_callsIn kayo_callsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_calls th p)) fun
    | .ret_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls (th : Theory) (p : KorePattern) : KayoBody kayo_callsIn kayo_callsOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (!(__kayo_fn_is_coll_ctor (KayoMap.getOr (th).hooks f "")))) else pure false); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls th x)))) __k_fi_2)) | _ => (pure false))
def kayo_calls_body : kayo_callsIn → KayoBody kayo_callsIn kayo_callsOut Empty kayo_callsOut
  | .call_calls th p => do let v ← __kayo_body_calls th p; pure (.ret_calls v)
def kayo_calls_step (r : kayo_callsIn → Outcome kayo_callsOut) (s : kayo_callsIn) := (kayo_calls_body s).run r
theorem kayo_calls_fuel_mono : FuelMono (runFuel kayo_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_body)
def __kayo_fn_calls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_calls_step fuel (.call_calls th p) with
  | .ret_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls := @__kayo_fn_calls_fuel
def __kayo_fn_calls (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_calls_fuel defaultFuel th p
end
@[expose] section
inductive kayo_walkedIn where
  | call_walked (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern)
  | call_walked_all (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern))
inductive kayo_walkedOut where
  | ret_walked : (Option Walk) → kayo_walkedOut
  | ret_walked_all : (Option Walk) → kayo_walkedOut
abbrev __kayo_req_walked {ε : Type} (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) : KayoBody kayo_walkedIn kayo_walkedOut ε (Option Walk) :=
  KayoBody.bind (KayoBody.request (.call_walked th w l0 t)) fun
    | .ret_walked v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_walked_all {ε : Type} (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) : KayoBody kayo_walkedIn kayo_walkedOut ε (Option Walk) :=
  KayoBody.bind (KayoBody.request (.call_walked_all th w ls ts)) fun
    | .ret_walked_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_walked (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) : KayoBody kayo_walkedIn kayo_walkedOut Empty (Option Walk) :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_subst_env (w).env l0)); (let l := __k_lv_0; (let __k_scrut_1 := (l, t); (match __k_scrut_1 with | ((KorePattern.ElemVar (KoreElemVar.ElemVar n s)), _) => (do let __k_arg_5 ← (do let __k_sf_4 ← (do let __k_sf_3 ← (do let __k_k_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert ((w).env).terms __k_k_2 t)); pure ({ (w).env with terms := __k_sf_3 } : Env)); pure ({ w with env := __k_sf_4 } : Walk)); pure (Option.some __k_arg_5)) | ((KorePattern.App (KoreApp.App f fs ls)), (KorePattern.App (KoreApp.App g gs ts))) => (if (l == t) then (pure (Option.some w)) else (do let __k_if_7 ← (do let __k_sc_6 ← (if (f != g) then pure true else (pure (fs != gs))); if __k_sc_6 then pure true else (pure ((UInt64.ofNat (ls).length) != (UInt64.ofNat (ts).length)))); if __k_if_7 then (pure Option.none) else (do let __k_if_8 ← (if (KayoMap.contains (th).hooks f) then pure true else (pure (KayoSet.contains ((th).ovl).lawful f))); if __k_if_8 then (pure Option.none) else (do let __k_if_9 ← (KayoBody.lift (__kayo_fn_one_way_head th f fs)); if __k_if_9 then ((__kayo_req_walked_all th w ls ts)) else (pure (Option.some ({ w with pairs := ((w).pairs ++ [(l, t)]) } : Walk))))))) | _ => (do let __k_if_13 ← (do let __k_sc_11 ← (do let __k_nb_10 ← (KayoBody.lift (__kayo_fn_has_vars l)); pure (!__k_nb_10)); if __k_sc_11 then (do let __k_cmp_12 ← (KayoBody.lift (__kayo_fn_same_value th l t)); pure (__k_cmp_12 == (Option.some true))) else pure false); if __k_if_13 then (pure (Option.some w)) else (pure Option.none))))))
def __kayo_body_walked_all (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) : KayoBody kayo_walkedIn kayo_walkedOut Empty (Option Walk) :=
  (let __k_scrut_0 := (ls, ts); (match __k_scrut_0 with | ([], []) => (pure (Option.some w)) | ((l :: lrest), (t :: trest)) => (do let __k_scrut_1 ← ((__kayo_req_walked th w l t)); (match __k_scrut_1 with | (Option.some v) => ((__kayo_req_walked_all th v lrest trest)) | Option.none => (pure Option.none))) | _ => (pure Option.none)))
def kayo_walked_body : kayo_walkedIn → KayoBody kayo_walkedIn kayo_walkedOut Empty kayo_walkedOut
  | .call_walked th w l0 t => do let v ← __kayo_body_walked th w l0 t; pure (.ret_walked v)
  | .call_walked_all th w ls ts => do let v ← __kayo_body_walked_all th w ls ts; pure (.ret_walked_all v)
def kayo_walked_step (r : kayo_walkedIn → Outcome kayo_walkedOut) (s : kayo_walkedIn) := (kayo_walked_body s).run r
theorem kayo_walked_fuel_mono : FuelMono (runFuel kayo_walked_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_walked_body)
theorem kayo_walked_step_eq (__r : kayo_walkedIn → Outcome kayo_walkedOut) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) :
    kayo_walked_step __r (.call_walked th w l0 t) =
      KayoProg.run (do let v ← __kayo_body_walked th w l0 t; pure (.ret_walked v)) __r := rfl
abbrev kayo_walked_allIn := kayo_walkedIn
abbrev kayo_walked_allOut := kayo_walkedOut
abbrev kayo_walked_all_step := kayo_walked_step
theorem kayo_walked_all_fuel_mono : FuelMono (runFuel kayo_walked_all_step) := kayo_walked_fuel_mono
theorem kayo_walked_all_step_eq (__r : kayo_walkedIn → Outcome kayo_walkedOut) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    kayo_walked_all_step __r (.call_walked_all th w ls ts) =
      KayoProg.run (do let v ← __kayo_body_walked_all th w ls ts; pure (.ret_walked_all v)) __r := rfl
def __kayo_fn_walked_fuel (fuel : Nat) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) : Outcome (Option Walk) := do
  match ← runFuel kayo_walked_step fuel (.call_walked th w l0 t) with
  | .ret_walked v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_walked := @__kayo_fn_walked_fuel
def __kayo_fn_walked (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) : Outcome (Option Walk) := __kayo_fn_walked_fuel defaultFuel th w l0 t
def __kayo_fn_walked_all_fuel (fuel : Nat) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) : Outcome (Option Walk) := do
  match ← runFuel kayo_walked_step fuel (.call_walked_all th w ls ts) with
  | .ret_walked_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_walked_all := @__kayo_fn_walked_all_fuel
def __kayo_fn_walked_all (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) : Outcome (Option Walk) := __kayo_fn_walked_all_fuel defaultFuel th w ls ts
end
def __kayo_fn_faced (th : Theory) (w : Walk) (x : KorePattern) (y : KorePattern) (c : KorePattern) : Outcome (Option Walk) :=
  ((do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars y)); pure (!__k_nb_0)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_names_one th y)) else pure false); if __k_if_2 then (KayoBody.lift (__kayo_fn_walked th w x y)) else (do let __k_if_5 ← (do let __k_sc_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_has_vars x)); pure (!__k_nb_3)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_names_one th x)) else pure false); if __k_if_5 then (KayoBody.lift (__kayo_fn_walked th w y x)) else (let __k_scrut_6 := (x, y); (match __k_scrut_6 with | ((KorePattern.ElemVar (KoreElemVar.ElemVar n s)), _) => (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_coll_unit_simp th y)); (let simp := __k_lv_7; (do let __k_if_13 ← (do let __k_sc_9 ← (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_calls th simp)); pure (!__k_nb_8)); if __k_sc_9 then (do let __k_nb_12 ← (do let __k_fl_10 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose simp ([] : List KoreElemVar))); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun acc u => (if acc then pure true else (pure (u == (KoreElemVar.ElemVar n s))))) __k_fi_11); pure (!__k_nb_12)) else pure false); if __k_if_13 then (do let __k_arg_17 ← (do let __k_sf_16 ← (do let __k_sf_15 ← (do let __k_k_14 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert ((w).env).terms __k_k_14 simp)); pure ({ (w).env with terms := __k_sf_15 } : Env)); pure ({ w with env := __k_sf_16 } : Walk)); pure (Option.some __k_arg_17)) else (pure (Option.some ({ w with conds := ((w).conds ++ [c]) } : Walk)))))) | (_, (KorePattern.ElemVar (KoreElemVar.ElemVar n s))) => (do let __k_lv_18 ← (KayoBody.lift (__kayo_fn_coll_unit_simp th x)); (let simp := __k_lv_18; (do let __k_if_24 ← (do let __k_sc_20 ← (do let __k_nb_19 ← (KayoBody.lift (__kayo_fn_calls th simp)); pure (!__k_nb_19)); if __k_sc_20 then (do let __k_nb_23 ← (do let __k_fl_21 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose simp ([] : List KoreElemVar))); let __k_fi_22 ← (pure false); __k_fl_21.foldlM (fun acc u => (if acc then pure true else (pure (u == (KoreElemVar.ElemVar n s))))) __k_fi_22); pure (!__k_nb_23)) else pure false); if __k_if_24 then (do let __k_arg_28 ← (do let __k_sf_27 ← (do let __k_sf_26 ← (do let __k_k_25 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert ((w).env).terms __k_k_25 simp)); pure ({ (w).env with terms := __k_sf_26 } : Env)); pure ({ w with env := __k_sf_27 } : Walk)); pure (Option.some __k_arg_28)) else (pure (Option.some ({ w with conds := ((w).conds ++ [c]) } : Walk)))))) | _ => (pure (Option.some ({ w with conds := ((w).conds ++ [c]) } : Walk))))))) : KayoBody Unit Unit Empty (Option Walk)).run (fun _ => .timeout)
def __kayo_fn_told_cond (th : Theory) (w : Walk) (c0 : KorePattern) : Outcome (Option Walk) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_subst_env (w).env c0)); (let c := __k_lv_0; (match c with | (KorePattern.In _ _ x y) => (KayoBody.lift (__kayo_fn_faced th w x y c)) | (KorePattern.Equals _ _ x y) => (do let __k_if_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_calls th x)); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_calls th y))); if __k_if_2 then (pure (Option.some ({ w with conds := ((w).conds ++ [c]) } : Walk))) else (KayoBody.lift (__kayo_fn_faced th w x y c))) | _ => (pure Option.none)))) : KayoBody Unit Unit Empty (Option Walk)).run (fun _ => .timeout)
@[expose] section
inductive kayo_solvedIn where
  | call_solved (th : Theory) (w : Walk)
inductive kayo_solvedOut where
  | ret_solved : (Option Walk) → kayo_solvedOut
abbrev __kayo_req_solved {ε : Type} (th : Theory) (w : Walk) : KayoBody kayo_solvedIn kayo_solvedOut ε (Option Walk) :=
  KayoBody.bind (KayoBody.request (.call_solved th w)) fun
    | .ret_solved v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_solved (th : Theory) (w : Walk) : KayoBody kayo_solvedIn kayo_solvedOut Empty (Option Walk) :=
  (do let __k_lv_2 ← (do let __k_fl_0 ← (pure (w).conds); let __k_fi_1 ← (pure (Option.some ({ w with conds := ([] : List KorePattern) } : Walk))); __k_fl_0.foldlM (fun acc c => (match acc with | (Option.some v) => (KayoBody.lift (__kayo_fn_told_cond th v c)) | Option.none => (pure Option.none))) __k_fi_1); (let next := __k_lv_2; (match next with | (Option.some v) => (if (decide ((UInt64.ofNat ((v).conds).length) < (UInt64.ofNat ((w).conds).length))) then ((__kayo_req_solved th v)) else (pure (Option.some v))) | Option.none => (pure Option.none))))
def kayo_solved_body : kayo_solvedIn → KayoBody kayo_solvedIn kayo_solvedOut Empty kayo_solvedOut
  | .call_solved th w => do let v ← __kayo_body_solved th w; pure (.ret_solved v)
def kayo_solved_step (r : kayo_solvedIn → Outcome kayo_solvedOut) (s : kayo_solvedIn) := (kayo_solved_body s).run r
theorem kayo_solved_fuel_mono : FuelMono (runFuel kayo_solved_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_solved_body)
def __kayo_fn_solved_fuel (fuel : Nat) (th : Theory) (w : Walk) : Outcome (Option Walk) := do
  match ← runFuel kayo_solved_step fuel (.call_solved th w) with
  | .ret_solved v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_solved := @__kayo_fn_solved_fuel
def __kayo_fn_solved (th : Theory) (w : Walk) : Outcome (Option Walk) := __kayo_fn_solved_fuel defaultFuel th w
end
@[expose] def __kayo_fn_loose_premise (th : Theory) (app : KorePattern) (e : Eqn) : Outcome (Option (KorePattern × Env)) :=
  ((do let __k_lv_0 ← (pure e); (match __k_lv_0 with | Eqn.Eqn __k_cv_19 __k_cv_20 __k_cv_21 __k_cv_22 __k_cv_23 => (let lhs := __k_cv_20; (let conds := __k_cv_21; (let posts := __k_cv_23; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_open_vars_m5loose lhs ([] : List KoreElemVar))); (let «given» := __k_lv_1; (do let __k_lv_5 ← (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_flat_conds conds)); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun acc c => (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_lone «given» c)); pure (acc ++ __k_b_4))) __k_fi_3); (let asked := __k_lv_5; (do let __k_lv_12 ← (let __k_scrut_6 := (lhs, app); (match __k_scrut_6 with | ((KorePattern.App (KoreApp.App f fs ls)), (KorePattern.App (KoreApp.App g gs ts))) => (do let __k_if_11 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_7 then (pure (posts == ([] : List KorePattern))) else pure false); if __k_sc_8 then (do let __k_fl_9 ← (pure ts); let __k_fi_10 ← (pure true); __k_fl_9.foldlM (fun acc t => (if acc then (KayoBody.lift (__kayo_fn_names_one th t)) else pure false)) __k_fi_10) else pure false); if __k_if_11 then (KayoBody.lift (__kayo_fn_walked_all th ({ env := (__kayo_fn_empty_env ), pairs := ([] : List (KorePattern × KorePattern)), conds := ([] : List KorePattern) } : Walk) ls ts)) else (pure Option.none)) | _ => (pure Option.none))); (let begun := __k_lv_12; (match begun with | Option.none => (pure Option.none) | (Option.some w) => (do let __k_if_13 ← (if ((w).pairs == ([] : List (KorePattern × KorePattern))) then (pure (asked == ([] : List KorePattern))) else pure false); if __k_if_13 then (pure Option.none) else (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_solved th ({ w with conds := asked } : Walk))); (match __k_scrut_14 with | Option.none => (pure Option.none) | (Option.some v) => (if ((v).pairs == ([] : List (KorePattern × KorePattern))) then (pure Option.none) else (do let __k_scrut_15 ← (KayoBody.lift (__kayo_fn_atoms_of th v)); (match __k_scrut_15 with | (Option.some []) => (pure Option.none) | (Option.some atoms) => (do let __k_arg_18 ← (do let __k_t1_17 ← (do let __k_arg_16 ← (KayoBody.lift (__kayo_fn_sort_pats atoms)); KayoBody.lift (__kayo_fn_right_chain (KoreSort.Var PLACE) __k_arg_16)); pure (__k_t1_17, (v).env)); pure (Option.some __k_arg_18)) | Option.none => (pure Option.none))))))))))))))))))) : KayoBody Unit Unit Empty (Option (KorePattern × Env))).run (fun _ => .timeout)
@[expose] section
inductive kayo_unbound_bodyIn where
  | call_unbound_body (p : KorePattern)
inductive kayo_unbound_bodyOut where
  | ret_unbound_body : KorePattern → kayo_unbound_bodyOut
abbrev __kayo_req_unbound_body {ε : Type} (p : KorePattern) : KayoBody kayo_unbound_bodyIn kayo_unbound_bodyOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_unbound_body p)) fun
    | .ret_unbound_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unbound_body (p : KorePattern) : KayoBody kayo_unbound_bodyIn kayo_unbound_bodyOut Empty KorePattern :=
  (match p with | (KorePattern.Exists _ _ x) => ((__kayo_req_unbound_body x)) | _ => (pure p))
def kayo_unbound_body_body : kayo_unbound_bodyIn → KayoBody kayo_unbound_bodyIn kayo_unbound_bodyOut Empty kayo_unbound_bodyOut
  | .call_unbound_body p => do let v ← __kayo_body_unbound_body p; pure (.ret_unbound_body v)
def kayo_unbound_body_step (r : kayo_unbound_bodyIn → Outcome kayo_unbound_bodyOut) (s : kayo_unbound_bodyIn) := (kayo_unbound_body_body s).run r
theorem kayo_unbound_body_fuel_mono : FuelMono (runFuel kayo_unbound_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unbound_body_body)
def __kayo_fn_unbound_body_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_unbound_body_step fuel (.call_unbound_body p) with
  | .ret_unbound_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unbound_body := @__kayo_fn_unbound_body_fuel
def __kayo_fn_unbound_body (p : KorePattern) : Outcome KorePattern := __kayo_fn_unbound_body_fuel defaultFuel p
end
@[expose] def __kayo_fn_loose_witness (th : Theory) (p : KorePattern) : Outcome (Option KorePattern) :=
  ((let none := (KorePattern.App (KoreApp.App "" ([] : List KoreSort) ([] : List KorePattern))); (do let __k_scrut_4 ← (do let __k_arg_3 ← (do let __k_ca_2 ← (do let __k_el_1 ← (KayoBody.lift (__kayo_fn_unbound_body p)); pure [__k_el_1]); pure (Eqn.Eqn (Prio.Known (0 : Int)) none __k_ca_2 none ([] : List KorePattern))); KayoBody.lift (__kayo_fn_loose_premise th none __k_arg_3)); (match __k_scrut_4 with | (Option.some (q, _)) => (pure (Option.some q)) | Option.none => (pure Option.none)))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)

end KayoSpec
